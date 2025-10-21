#include <iostream>
#include <cstdlib>
#include <sstream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <map>
#include <unordered_set>
#include <string>
#include <iterator> // for ostream_iterator
#include <algorithm> // for std::copy

#include "cache.h"

namespace PACIPV_Policy
{
    enum class cache_type
    {
        UNDEFINED,
        L1I,
        L1D,
        L2C,
        LLC
    };

    class PACIPV
    {
        private:
            uint32_t num_ways;                              // Number of ways in this set
            const std::vector<uint32_t> demand_vector;      // Demand IPV
            const std::vector<uint32_t> prefetch_vector;    // Prefetch IPV
            std::vector<uint32_t> rrpvs;                    // Current RRPV of all the ways

        public:
            PACIPV(uint32_t ways, decltype(demand_vector)& dv, decltype(prefetch_vector)& pv)
                : num_ways(ways), demand_vector(dv), prefetch_vector(pv)
            {
                // Initialize the RRPVs of all the ways
                uint32_t max_valid_rrpv = demand_vector.size() - 1;
                rrpvs.resize(num_ways, max_valid_rrpv);
            }

            void demand_insert(uint32_t way)
            {
                assert(way < num_ways);
                rrpvs.at(way) = demand_vector.at(demand_vector.size() - 1);
            }

            void demand_promote(uint32_t way)
            {
                assert(way < num_ways);
                uint32_t old_rrpv = rrpvs.at(way);
                if (old_rrpv == 0) {
                    rrpvs.at(way) = 0;
                } else {
                    uint32_t new_rrpv = demand_vector.at(old_rrpv - 1);
                    rrpvs.at(way) = new_rrpv;
                }
            }

            void prefetch_insert(uint32_t way)
            {
                assert(way < num_ways);
                rrpvs.at(way) = prefetch_vector.at(prefetch_vector.size() - 1);
            }

            void prefetch_promote(uint32_t way)
            {
                assert(way < num_ways);
                uint32_t old_rrpv = rrpvs.at(way);
                if (old_rrpv == 0) {
                    rrpvs.at(way) = 0;
                } else {
                    uint32_t new_rrpv = prefetch_vector.at(old_rrpv - 1);
                    rrpvs.at(way) = new_rrpv;
                }
            }

            uint32_t find_victim()
            {
                uint32_t max_valid_rrpv = demand_vector.size() - 1;
                uint32_t max_rrpv = *std::max_element(rrpvs.cbegin(), rrpvs.cend());
                while (max_valid_rrpv != max_rrpv)
                {
                    std::transform(rrpvs.cbegin(), rrpvs.cend(), rrpvs.begin(),
                                   [](uint32_t rrpv){ return rrpv + 1; });
                    max_rrpv = *std::max_element(rrpvs.cbegin(), rrpvs.cend());
                }

                std::unordered_set<std::size_t> victims;
                for (decltype(rrpvs)::const_iterator it = rrpvs.cbegin(); it != rrpvs.cend(); it++)
                {
                    if (*it == max_rrpv)
                        victims.insert(std::distance(rrpvs.cbegin(), it));
                }

                assert(victims.size() > 0 && victims.size() <= num_ways);

                std::size_t idx = rand() % victims.size();
                decltype(victims)::const_iterator it = victims.cbegin();
                std::advance(it, idx);
                return static_cast<uint32_t>(*it);
            }
    };

    // Per-set container holding both candidate policies and leader metadata
    struct SetPolicy {
        PACIPV policyA;
        PACIPV policyB;
        bool is_leader = false;    // whether this set is a leader
        int leader_assign = 0;     // 0 => A, 1 => B

        SetPolicy(uint32_t ways,
                  const std::vector<uint32_t>& dvA,
                  const std::vector<uint32_t>& pvA,
                  const std::vector<uint32_t>& dvB,
                  const std::vector<uint32_t>& pvB)
            : policyA(ways, const_cast<std::vector<uint32_t>&>(dvA),
                      const_cast<std::vector<uint32_t>&>(pvA)),
              policyB(ways, const_cast<std::vector<uint32_t>&>(dvB),
                      const_cast<std::vector<uint32_t>&>(pvB))
        {}
    };

    // Selector state per cache
    struct SelectorState {
        unsigned selector_bits = 8;
        unsigned selector_max = (1u << 8) - 1;
        unsigned selector_mid = (1u << (8 - 1));
        unsigned selector = 0; // will be set to mid during init
    };

    // Maps from CACHE* -> per-set policies and selector state
    std::map<CACHE*, std::vector<SetPolicy>> policies;
    std::map<CACHE*, SelectorState> selector_state;
}

// Helper: parse an IPV string "d0 d1 ...#p0 p1 ..." into two vectors
static bool parse_ipv_string(const char* s, std::vector<uint32_t>& demand_vector, std::vector<uint32_t>& prefetch_vector, std::string &err)
{
    if (!s) { err = "NULL IPV string"; return false; }
    std::string ipv_vals(s);
    std::size_t split_point = ipv_vals.find('#');
    if (split_point == std::string::npos) {
        err = "Missing '#' separator in IPV string";
        return false;
    }
    std::string demand = ipv_vals.substr(0, split_point);
    std::string prefetch = ipv_vals.substr(split_point + 1);

    std::istringstream ds(demand), ps(prefetch);
    uint32_t v;
    while (ds >> v) {
        demand_vector.push_back(v);
        if (ds.peek() == ',') ds.ignore();
    }
    while (ps >> v) {
        prefetch_vector.push_back(v);
        if (ps.peek() == ',') ps.ignore();
    }
    if (demand_vector.empty() || prefetch_vector.empty()) {
        err = "Empty demand or prefetch vector";
        return false;
    }
    return true;
}

void CACHE::initialize_replacement()
{
    // prepare per-cache policy vector
    PACIPV_Policy::policies[this] = std::vector<PACIPV_Policy::SetPolicy>();

    // Determine cache type
    PACIPV_Policy::cache_type cache;
    if(this->NAME.find("L1I") != std::string::npos)
        cache = PACIPV_Policy::cache_type::L1I;
    else if(this->NAME.find("L1D") != std::string::npos)
        cache = PACIPV_Policy::cache_type::L1D;
    else if(this->NAME.find("L2C") != std::string::npos)
        cache = PACIPV_Policy::cache_type::L2C;
    else if(this->NAME.find("LLC") != std::string::npos)
        cache = PACIPV_Policy::cache_type::LLC;
    else
        cache = PACIPV_Policy::cache_type::UNDEFINED;

    if(cache == PACIPV_Policy::cache_type::UNDEFINED)
    {
        std::cerr << "[ERROR (" << this->NAME << ")] Could not infer cache type from name." << std::endl;
        std::exit(-1);
    }

    // Read two IPV specifications (A and B) from environment variables
    const char* ipvA_string = nullptr;
    const char* ipvB_string = nullptr;
    switch(cache)
    {
        case PACIPV_Policy::cache_type::L1I:
            ipvA_string = std::getenv("L1I_IPV_A");
            ipvB_string = std::getenv("L1I_IPV_B");
            break;
        case PACIPV_Policy::cache_type::L1D:
            ipvA_string = std::getenv("L1D_IPV_A");
            ipvB_string = std::getenv("L1D_IPV_B");
            break;
        case PACIPV_Policy::cache_type::L2C:
            ipvA_string = std::getenv("L2C_IPV_A");
            ipvB_string = std::getenv("L2C_IPV_B");
            break;
        case PACIPV_Policy::cache_type::LLC:
            ipvA_string = std::getenv("LLC_IPV_A");
            ipvB_string = std::getenv("LLC_IPV_B");
            break;
        default:
            std::cerr << "[ERROR (" << this->NAME << ")] Unknown cache type" << std::endl;
            std::exit(-1);
    }

    if (ipvA_string == nullptr || ipvB_string == nullptr) {
        // If only single pair provided via old var (LLC_IPV), fall back to using same for A and B
        const char* ipv_single = nullptr;
        switch(cache) {
            case PACIPV_Policy::cache_type::L1I: ipv_single = std::getenv("L1I_IPV"); break;
            case PACIPV_Policy::cache_type::L1D: ipv_single = std::getenv("L1D_IPV"); break;
            case PACIPV_Policy::cache_type::L2C: ipv_single = std::getenv("L2C_IPV"); break;
            case PACIPV_Policy::cache_type::LLC: ipv_single = std::getenv("LLC_IPV"); break;
            default: break;
        }
        if (ipv_single == nullptr) {
            std::cerr << "[ERROR (" << this->NAME << ")] IPV_A/IPV_B (or single IPV) not specified." << std::endl;
            std::exit(-1);
        } else {
            ipvA_string = ipv_single;
            ipvB_string = ipv_single; // both policies identical
        }
    }

    // Parse IPVs
    std::vector<uint32_t> demandA, prefetchA, demandB, prefetchB;
    std::string err;
    if (!parse_ipv_string(ipvA_string, demandA, prefetchA, err)) {
        std::cerr << "[ERROR (" << this->NAME << ")] IPV_A parse error: " << err << std::endl;
        std::exit(-1);
    }
    if (!parse_ipv_string(ipvB_string, demandB, prefetchB, err)) {
        std::cerr << "[ERROR (" << this->NAME << ")] IPV_B parse error: " << err << std::endl;
        std::exit(-1);
    }

    // Validate sizes
    if (demandA.size() != prefetchA.size() || demandB.size() != prefetchB.size() || demandA.size() != demandB.size()) {
        std::cerr << "[ERROR (" << this->NAME << ")] IPV vector sizes mismatch across A/B." << std::endl;
        std::exit(-1);
    }

    // Validate ranges (same checks as original)
    const uint32_t min_demandA = *std::min_element(demandA.cbegin(), demandA.cend());
    const uint32_t max_demandA = *std::max_element(demandA.cbegin(), demandA.cend());
    const uint32_t min_prefetchA = *std::min_element(prefetchA.cbegin(), prefetchA.cend());
    const uint32_t max_prefetchA = *std::max_element(prefetchA.cbegin(), prefetchA.cend());

    const uint32_t min_demandB = *std::min_element(demandB.cbegin(), demandB.cend());
    const uint32_t max_demandB = *std::max_element(demandB.cbegin(), demandB.cend());
    const uint32_t min_prefetchB = *std::min_element(prefetchB.cbegin(), prefetchB.cend());
    const uint32_t max_prefetchB = *std::max_element(prefetchB.cbegin(), prefetchB.cend());

    if (max_demandA >= demandA.size() || min_demandA < 1 || max_prefetchA >= prefetchA.size() || min_prefetchA < 1 ||
        max_demandB >= demandB.size() || min_demandB < 1 || max_prefetchB >= prefetchB.size() || min_prefetchB < 1)
    {
        std::cerr << "demandA: ";
        std::copy(demandA.begin(), demandA.end(), std::ostream_iterator<uint32_t>(std::cerr, " "));
        std::cerr << "\nprefetchA: ";
        std::copy(prefetchA.begin(), prefetchA.end(), std::ostream_iterator<uint32_t>(std::cerr, " "));
        std::cerr << "\ndemandB: ";
        std::copy(demandB.begin(), demandB.end(), std::ostream_iterator<uint32_t>(std::cerr, " "));
        std::cerr << "\nprefetchB: ";
        std::copy(prefetchB.begin(), prefetchB.end(), std::ostream_iterator<uint32_t>(std::cerr, " "));
        std::cerr << "[ERROR (" << this->NAME << ")] Illegal IPV specified. Illegal RRPV value(s) found in IPVs. demandA:"<< min_demandA <<" prefetchA:"<< min_prefetchA <<" demandB:"<<min_demandB << " prefetchB"<<min_prefetchB<< std::endl;
        std::exit(-1);
    }

    // Print parsed IPVs
    std::cout << "[" << this->NAME << "] Demand IPV A:";
    for (const uint32_t v: demandA) std::cout << " " << v;
    std::cout << " Prefetch IPV A:";
    for (const uint32_t v: prefetchA) std::cout << " " << v;
    std::cout << std::endl;

    std::cout << "[" << this->NAME << "] Demand IPV B:";
    for (const uint32_t v: demandB) std::cout << " " << v;
    std::cout << " Prefetch IPV B:";
    for (const uint32_t v: prefetchB) std::cout << " " << v;
    std::cout << std::endl;

    // Read leader percent and selector bits (optional)
    unsigned leader_percent = 2; // default 2%
    {
        const char* envp = std::getenv((this->NAME + std::string("_LEADER_PERCENT")).c_str());
        if (!envp) envp = std::getenv("LLC_LEADER_PERCENT");
        if (envp) leader_percent = static_cast<unsigned>(std::stoi(envp));
    }

    unsigned selector_bits = 8; // default 8 bits (0..255)
    {
        const char* envp = std::getenv((this->NAME + std::string("_SELECTOR_BITS")).c_str());
        if (!envp) envp = std::getenv("LLC_SELECTOR_BITS");
        if (envp) selector_bits = static_cast<unsigned>(std::stoi(envp));
        if (selector_bits < 2) selector_bits = 2;
        if (selector_bits > 16) selector_bits = 16;
    }

    // Initialize selector state for this cache
    PACIPV_Policy::SelectorState st;
    st.selector_bits = selector_bits;
    st.selector_max = (1u << selector_bits) - 1;
    st.selector_mid = (1u << (selector_bits - 1));
    st.selector = st.selector_mid; // start at midpoint
    PACIPV_Policy::selector_state[this] = st;

    // Determine leader sets deterministically (evenly spaced)
    size_t num_leaders = std::max<size_t>(1, (NUM_SET * leader_percent) / 100);
    size_t step = NUM_SET / num_leaders;
    if (step == 0) step = 1;

    // Allocate per-set policies (policyA + policyB)
    PACIPV_Policy::policies[this].reserve(NUM_SET);
    for (size_t idx = 0; idx < NUM_SET; idx++) {
        PACIPV_Policy::policies[this].emplace_back(NUM_WAY, demandA, prefetchA, demandB, prefetchB);
    }

    // Mark leader sets: alternate assignment A/B across selected leader positions
    size_t leader_count = 0;
    size_t assignedA = 0, assignedB = 0;
    for (size_t idx = 0; idx < NUM_SET; idx++) {
        if ((idx % step) == 0) {
            PACIPV_Policy::policies[this][idx].is_leader = true;
            if ((leader_count % 2) == 0) {
                PACIPV_Policy::policies[this][idx].leader_assign = 0; // A
                assignedA++;
            } else {
                PACIPV_Policy::policies[this][idx].leader_assign = 1; // B
                assignedB++;
            }
            leader_count++;
        }
    }

    std::cout << "[" << this->NAME << "] Set dueling init: leader_percent=" << leader_percent
              << "% num_leaders=" << leader_count
              << " selector_bits=" << selector_bits
              << " assignedA=" << assignedA << " assignedB=" << assignedB
              << " selector_start=" << PACIPV_Policy::selector_state[this].selector
              << std::endl;
}

uint32_t CACHE::find_victim(
    [[maybe_unused]] uint32_t triggering_cpu,
    [[maybe_unused]] uint64_t instr_id,
    uint32_t set,
    [[maybe_unused]] const BLOCK* current_set,
    [[maybe_unused]] uint64_t ip,
    [[maybe_unused]] uint64_t full_addr,
    [[maybe_unused]] uint32_t type
)
{
    assert(set < PACIPV_Policy::policies[this].size());

    auto &setpolicy = PACIPV_Policy::policies[this][set];
    auto &s = PACIPV_Policy::selector_state[this];

    // If leader set: use assigned policy
    if (setpolicy.is_leader) {
        if (setpolicy.leader_assign == 0)
            return setpolicy.policyA.find_victim();
        else
            return setpolicy.policyB.find_victim();
    }

    // Follower sets: use policy based on selector (>= mid => A, else B)
    if (s.selector >= s.selector_mid)
        return setpolicy.policyA.find_victim();
    else
        return setpolicy.policyB.find_victim();
}

void CACHE::update_replacement_state(
    [[maybe_unused]] uint32_t triggering_cpu,
    uint32_t set,
    uint32_t way,
    [[maybe_unused]] uint64_t full_addr,
    [[maybe_unused]] uint64_t ip,
    [[maybe_unused]] uint64_t victim_addr,
    uint32_t type,
    uint8_t hit
)
{
    assert(way < NUM_WAY);
    assert(set < PACIPV_Policy::policies[this].size());

    bool was_prefetch = access_type{type} == access_type::PREFETCH;

    auto &setpolicy = PACIPV_Policy::policies[this][set];
    auto &s = PACIPV_Policy::selector_state[this];

    // Determine active policy for this set:
    // - If leader: active is leader_assign
    // - Else follower: active determined by selector
    int active = 0;
    if (setpolicy.is_leader) {
        active = setpolicy.leader_assign;
    } else {
        active = (s.selector >= s.selector_mid) ? 0 : 1;
    }

    // Update the chosen policy
    if (active == 0) {
        if (was_prefetch) {
            if (hit) setpolicy.policyA.prefetch_promote(way);
            else     setpolicy.policyA.prefetch_insert(way);
        } else {
            if (hit) setpolicy.policyA.demand_promote(way);
            else     setpolicy.policyA.demand_insert(way);
        }
    } else {
        if (was_prefetch) {
            if (hit) setpolicy.policyB.prefetch_promote(way);
            else     setpolicy.policyB.prefetch_insert(way);
        } else {
            if (hit) setpolicy.policyB.demand_promote(way);
            else     setpolicy.policyB.demand_insert(way);
        }
    }

    // Update selector ONLY on misses and ONLY for leader sets
    bool miss = (hit == 0);
    if (miss && setpolicy.is_leader) {
        unsigned maxv = s.selector_max;
        if (setpolicy.leader_assign == 0) {
            // leader assigned to A: miss -> decrement toward B
            if (s.selector > 0) --s.selector;
        } else {
            // leader assigned to B: miss -> increment toward A
            if (s.selector < maxv) ++s.selector;
        }
    }
}

void CACHE::replacement_final_stats()
{
    auto it = PACIPV_Policy::selector_state.find(this);
    if (it != PACIPV_Policy::selector_state.end()) {
        std::cout << "[" << this->NAME << "] Final selector = " << it->second.selector << std::endl;
    }
    return;
}
