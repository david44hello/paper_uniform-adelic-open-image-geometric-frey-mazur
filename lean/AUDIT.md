# Kernel axiom audit

Lean reported dependencies for 50 distinct declarations in 36 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `OpenImage.sec1_ratio_bound` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec2_2_cayley` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec2_2_det_cayley` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec3_1_degree_count` | 8 | `Quot.sound`, `propext` |
| `OpenImage.sec3_2_gaussian` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec3_3_entry_order` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec3_3_half_rows` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec3_3_rank_one_forms` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec3_3_weighted_count` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_1_cauchy_schwarz` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_1_few_wide` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_1_odd_distance` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_1_quadratic_lower` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_1_short_vector` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_1_sum_bound` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_2_contradiction` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_2_exponent` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec4_2_weight_half` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec5_1_contradiction` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec5_1_tensor_root` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec5_1_two_roots` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec5_1_width_pigeonhole` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec5_2_cube_zero` | 28 | `propext` |
| `OpenImage.sec5_2_eight` | 28 | `propext` |
| `OpenImage.sec5_2_unit_multiples` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec6_1_commutator` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec6_1_line_scalar` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec6_1_square_ne_one` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec6_1_sylow_exponent` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec6_1_transvection_moves` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec6_2_commuting_normal` | 35 | `Quot.sound`, `propext` |
| `OpenImage.sec7_1_depth` | 37 | `Quot.sound`, `propext` |
| `OpenImage.sec7_1_product` | 37 | `propext` |
| `OpenImage.sec7_binomial` | 36 | `propext` |
| `OpenImage.sec7_interpolation` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec7_lie_symmetric` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec7_quadratic_form` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec7_symplectic_derivative` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec8_1_bracket` | 41 | `Quot.sound`, `propext` |
| `OpenImage.sec8_2_ad_square` | 42 | `propext` |
| `OpenImage.sec8_3_growth` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec8_3_prime_bound` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec9_commuting_eigen` | 47 | `Quot.sound`, `propext` |
| `OpenImage.sec9_kill` | 48 | `Quot.sound`, `propext` |
| `OpenImage.sec9_lattice_contains` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec9_level` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec9_scalar` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec9_supported_scalar` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec9_supported_zero` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `OpenImage.sec9_unit_span` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
