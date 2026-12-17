# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ParRep.lem_2_2_combination` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_2_3_boosting` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_2_3_tensor_power` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_5_1_poincare` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_5_1_poincare_any` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_6_1_marginal` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_6_2_sampling` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_6_4_connected` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_6_4_hgr` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_6_4_kappa` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.lem_6_4_value` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.prop_5_2_1_strict` | 5, 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.prop_5_2_2_attained` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.prop_5_2_2_sharp` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.prop_5_3_conditioning` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.prop_6_3_transfer` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.sec5_1_hgr_mem_Icc` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.sec7_1_hoeffding` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_1_all_wins` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_1_threshold` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_1_zero_value` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_2_anchored` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_2_expander` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_2_free` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_3_anchored_completeness` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_3_anchored_soundness` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_3_fixed_completeness` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_3_fixed_soundness` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ParRep.thm_1_3_rounds` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
