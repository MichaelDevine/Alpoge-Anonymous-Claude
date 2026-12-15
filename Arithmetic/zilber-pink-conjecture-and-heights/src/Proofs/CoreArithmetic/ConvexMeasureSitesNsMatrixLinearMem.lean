import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites

set_option autoImplicit false

namespace ArtinGaloisNs298.ConvexMeasureSitesNs
open CoreArithmeticNs1418

variable {k k' g g' M M' : ℕ}

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (g : ℕ) : ContainsSpecialLinear (g + 65536) := Nat.le_add_left _ _

theorem core_arithmetic_le_lem_78 (h : ConvexMeasureSitesNs k g M) (l : E k' (g' + 65536) ≤ E k (g + 65536)) : ConvexMeasureSitesNs k' g' M :=
  ⟨h.1, (Nat.factorial_dvd_factorial l).trans h.2⟩

theorem mono (h : ConvexMeasureSitesNs k g M) (hk : k' ≤ k) (hg : g' ≤ g) : ConvexMeasureSitesNs k' g' M :=
  h.core_arithmetic_le_lem_78 ((matrix_linear_le_lem_1746 k' (Nat.add_le_add_right hg _)).trans (core_arithmetic_le_lem_5820 hk _))

theorem discr_finrank_dvd_lem (h : ConvexMeasureSitesNs k g M) (h0 : 0 < M') (d : M ∣ M') : ConvexMeasureSitesNs k g M' := ⟨h0, h.2.trans d⟩

theorem core_arithmetic_le_lem_20 (h : ConvexMeasureSitesNs k g M) {a : ℕ} (h0 : 0 < a) (l : a ≤ E k (g + 65536)) : a ∣ M :=
  (Nat.dvd_factorial h0 l).trans h.2

theorem le (h : ConvexMeasureSitesNs k g M) : E k (g + 65536) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)

theorem absProdDef_2 (h : ConvexMeasureSitesNs k g M) : ContainsSpecialLinear M := ((matrix_linear_mem_of_mvpoly_poly_lem_134 g).E k).mono h.le

theorem core_arithmetic_le_lem_1050 (h : ConvexMeasureSitesNs k g M) : g ≤ M := (core_arithmetic_le_lem_5026 k (Nat.le_add_right _ _)).trans h.le

theorem matrix_linear_eq_lem_192 (h : ConvexMeasureSitesNs (k + 1) g M) (l : Le 98 (g + 65536) g') : ConvexMeasureSitesNs k g' M :=
  h.core_arithmetic_le_lem_78 (abs_le_lem_1444 k 1 _ ▸ matrix_linear_le_lem_1746 k (matrix_linear_prop_of_surj_lem_4 (matrix_linear_mem_of_mvpoly_poly_lem_134 g) (Le.add l Le.abelian_heights_le_lem_14)))

theorem convex_measure_eventually_lem_2 (h : ConvexMeasureSitesNs (k + 1) g M) : ConvexMeasureSitesNs k (g + g) M :=
  h.matrix_linear_eq_lem_192 (Le.add (Le.coreArithmeticDef_56 (Nat.le_add_right _ _)) (Le.coreArithmeticDef_56 (Nat.le_add_right _ _)))

theorem computable_eq_lem_30 (h : ConvexMeasureSitesNs (k + 1) g M) : ConvexMeasureSitesNs k (g + 1) M := h.matrix_linear_eq_lem_192 (Le.add (Le.coreArithmeticDef_56 (Nat.le_add_right _ _)) Le.abelian_heights_le_lem_14)

theorem core_arithmetic_eq_of_matrix_lem_476 {P : ℕ → Prop} (h : ∀ M, ConvexMeasureSitesNs k g M → P M) : MatrixLinearNs2372.ConvexMeasureNs412 P :=
  ⟨_, Nat.factorial_pos _, fun M h0 d => h M ⟨h0, d⟩⟩

end ArtinGaloisNs298.ConvexMeasureSitesNs
