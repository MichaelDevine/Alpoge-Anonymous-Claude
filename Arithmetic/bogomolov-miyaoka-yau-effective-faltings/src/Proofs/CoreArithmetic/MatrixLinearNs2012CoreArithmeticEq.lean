import Proofs.CoreArithmetic.CoreArithmeticNs836ConvexMeasure20

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V WithZero
open scoped LaurentSeries

namespace CoreArithmeticNs1834

theorem core_arithmetic_eq_lem_13650 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

section
variable {E K : Type} [Field E] [Field K] (σ : E →+* K)

theorem convex_measure_eq_lem_2872 : ∃ ρ : E⸨X⸩ →+* K⸨X⸩, ∀ f n, (ρ f).coeff n = σ (f.coeff n) :=
  ⟨{ toFun f := f.map σ
     map_one' := HahnSeries.map_one σ.toMonoidWithZeroHom
     map_mul' _ _ := HahnSeries.map_mul σ.toNonUnitalRingHom
     map_zero' := HahnSeries.map_zero σ.toZeroHom
     map_add' _ _ := HahnSeries.map_add σ.toAddMonoidHom }, fun _ _ => rfl⟩

theorem core_arithmetic_eq_zero_of_coeff_lem {f : E⸨X⸩} {g : K⸨X⸩} (h : ∀ n, g.coeff n = σ (f.coeff n)) : f.order = g.order := by
  by_cases linear_recurrence_eq_lem_96 : f = 0
  · have : g = 0 := by ext n; simp [h, linear_recurrence_eq_lem_96]
    simp [linear_recurrence_eq_lem_96, this]
  have p : g.coeff f.order ≠ 0 := by rw [h, map_ne_zero]; exact mt HahnSeries.coeff_order_eq_zero.1 linear_recurrence_eq_lem_96
  have matrixLinearDef_936 : g ≠ 0 := fun e => p (by simp [e])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (HahnSeries.order_le_of_coeff_ne_zero p)
  rw [← map_ne_zero σ, ← h]
  exact mt HahnSeries.coeff_order_eq_zero.1 matrixLinearDef_936

theorem supp_coeff_ne_zero_lem_2 {g : K⸨X⸩} (h : ∀ n, g.coeff n ∈ σ.fieldRange) : ∃ f : E⸨X⸩, ∀ n, σ (f.coeff n) = g.coeff n := by
  choose c hc using h
  refine ⟨⟨c, g.isPWO_support.mono fun n m e => m (σ.injective ?_)⟩, hc⟩
  exact (hc n).trans (e.trans (map_zero σ).symm)

end

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]

theorem core_arithmetic_ne_zero_lem_754 (P : CoreArithmeticNs226 K L) {w : L} (h : P.1 w = 1) (n : ℤ) : P.ev w ≠ 0 ∧ P.ev (w ^ n) = P.ev w ^ n := by
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun e => by simp [e] at h
  have e0 : P.ev w ≠ 0 := fun e => ((P.artin_galois_iff_lem_356 h.le).1 e).ne h
  have s : ∀ n : ℤ, P.ev (w ^ (n + 1)) = P.ev (w ^ n) * P.ev w := fun n => by
    rw [zpow_add_one₀ polynomial_rings_lt_lem_158, P.matrix_linear_prop_lem_644 (by simp [h]) h.le]
  refine ⟨e0, ?_⟩
  induction n using Int.induction_on with
  | zero => exact P.mvpoly_poly_eq_lem_994 (by simp)
  | succ n ih => rw [s, ih, zpow_add_one₀ e0]
  | pred n ih =>
    refine mul_right_cancel₀ e0 ?_
    rw [← s, ← zpow_add_one₀ e0, sub_add_cancel, ih]

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem exp_le_lem_420 (P : CoreArithmeticNs226 K L) (w : L) : P.1 w ≤ exp (-P.nat_deg_exists_lem w) := by
  by_cases e : P.1 w = 0
  · simp [e]
  · rw [CoreArithmeticNs226.nat_deg_exists_lem, neg_neg, exp_log e]

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem core_arithmetic_ne_zero_lem_772 (P : CoreArithmeticNs226 K L) {w : L} (h : P.nat_deg_exists_lem w = 1) : P.1 w = exp (-1 : ℤ) := by
  have e : P.1 w ≠ 0 := fun e => by simp [CoreArithmeticNs226.nat_deg_exists_lem, e] at h
  rw [← h, CoreArithmeticNs226.nat_deg_exists_lem, neg_neg, exp_log e]

theorem coeff_eq_of_witt_matrix_lem_4 (P : CoreArithmeticNs226 K L) {τ t : L} (hτ : P.nat_deg_exists_lem τ = 1) (ht : P.nat_deg_exists_lem t = 1) (w : L) : P.ev (τ / t) ≠ 0 ∧
    P.ev (w * t ^ (-P.nat_deg_exists_lem w)) = P.ev (τ / t) ^ P.nat_deg_exists_lem w * P.ev (w / τ ^ P.nat_deg_exists_lem w) := by
  have u : P.1 (τ / t) = 1 := by rw [map_div₀, core_arithmetic_ne_zero_lem_772 P hτ, core_arithmetic_ne_zero_lem_772 P ht, div_self exp_ne_zero]
  have h_lt_hyp_930 : τ ≠ 0 := fun e => by simp [e] at u
  refine ⟨(core_arithmetic_ne_zero_lem_754 P u 0).1, ?_⟩
  rw [← (core_arithmetic_ne_zero_lem_754 P u _).2, ← P.matrix_linear_prop_lem_644 (by rw [map_zpow₀, u, one_zpow])]
  · congr 1
    have := zpow_ne_zero (P.nat_deg_exists_lem w) h_lt_hyp_930
    rw [div_zpow, zpow_neg]
    field_simp
  · rw [map_div₀, map_zpow₀, core_arithmetic_ne_zero_lem_772 P hτ, ← exp_zsmul]
    exact div_le_one_of_le₀ (by simpa using exp_le_lem_420 P w) zero_le

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem witt_subspace_lt_of_poly_coeff_lem {A : Type} (J : L →ₐ[K] K⸨X⸩) (w : A → L) (c : A → K) (s : Finset A) (n : ℤ) :
    (J (∑ a ∈ s, c a • w a)).coeff n = ∑ a ∈ s, c a * (J (w a)).coeff n := by
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, map_mul, J.commutes, core_arithmetic_eq_lem_13650, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rfl

end CoreArithmeticNs1834
open CoreArithmeticNs1834 CoreArithmeticNs836

theorem core_arithmetic_ne_lem_156 (h : WittSubspaceStruct188) : MatrixLinearNs2012.IsWittSubspaceExistsPred66 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ A ψ g m x y τ t z R ap ht
  classical
  have ne : ∀ j, y j ≠ x := fun j e => ap.1 ⟨j, e⟩
  obtain ⟨s, hs⟩ := R.finite.out
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (h.val_fld_4066 K L x t).1.1 ht
  have X := (h.val_fld_4066 K L x t).2 J matrix_eq_zero_lem_168
  choose S hS using h.val_fld_6712 K L x t J matrix_eq_zero_lem_168
  have H : ∀ k : ℕ, ∃ c : A →₀ K, z k ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 x) → (c.sum fun a e => e • ψ a) = z k := fun k => by
    by_cases p : z k ∈ matrixDef_200 (k • IsConvexMeasureExistsPred2 x)
    · exact (Finsupp.mem_span_range_iff_exists_finsupp.1 (R.span k p)).imp fun _ e _ => e
    · exact ⟨0, fun q => (p q).elim⟩
  choose c hc using H
  refine ⟨(s.biUnion fun a => S (ψ a)) ∪ (Finset.Icc (2 * g) (4 * g)).biUnion fun k => (c k).support.image (c k),
    fun E _ _ σ χ v μ b hσ hχ hμ hb U => ?_⟩
  obtain ⟨ρ, hρ⟩ := convex_measure_eq_lem_2872 (σ : E →+* K)
  obtain ⟨ι, hι⟩ := convex_measure_prop_lem_20 (F := F) ((J : L →+* K⸨X⸩).comp ψ) ρ ρ.injective (fun a => by
      change J (ψ _) = _
      ext n
      rw [R.const, J.commutes, hρ, core_arithmetic_eq_lem_13650, core_arithmetic_eq_lem_13650]
      by_cases e : n = 0 <;> simp [e]) hs fun a p => by
    obtain ⟨f, e⟩ := supp_coeff_ne_zero_lem_2 (σ : E →+* K) (g := J (ψ a)) fun n => Subfield.closure_le.2
      (fun r q => hσ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, p, q⟩)))) (hS (ψ a) n)
    exact ⟨f, by ext n; exact (hρ f n).trans (e n)⟩
  replace hι : ∀ a n, (J (ψ a)).coeff n = σ ((ι a).coeff n) := fun a n => by
    refine Eq.trans ?_ (hρ _ n); rw [hι]; rfl
  refine ⟨ι, fun e => (coeff_eq_of_witt_matrix_lem_4 x R.param ht 0).1 (by rw [← hμ, e, map_zero]), fun a => ?_, fun k mk => ?_⟩
  · have o : (ι a).order = x.nat_deg_exists_lem (ψ a) := (core_arithmetic_eq_zero_of_coeff_lem (σ : E →+* K) (hι a)).trans (matrix_eq_zero_lem_168.2 _)
    refine ⟨o.trans (R.lead a).1, σ.injective ?_⟩
    have := (X (ψ a)).2.1 _ (exp_le_lem_420 x (ψ a))
    rw [neg_neg, (coeff_eq_of_witt_matrix_lem_4 x R.param ht _).2, hι, ← hμ] at this
    change σ _ = σ _
    rw [HahnSeries.leadingCoeff_eq, o, this, map_mul, map_zpow₀, σ.commutes, ← (R.lead a).2, (R.lead a).1]
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := U J matrix_eq_zero_lem_168 k mk
  have H : ∀ a, ∃ e, σ e = c k a := fun a => by
    by_cases p : a ∈ (c k).support
    · exact hσ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_Icc.2 mk, Finset.mem_image_of_mem _ p⟩)))
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.1 p]⟩
  choose e he using H
  have q : ∀ n, (J (z k)).coeff n = σ ((∑ a ∈ (c k).support, e a • ι a).coeff n) := fun n => by
    rw [← hc k matrix_linear_mem_lem_1776, Finsupp.sum, CoreArithmeticNs1834.witt_subspace_lt_of_poly_coeff_lem, HahnSeries.coeff_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, map_mul, he, hι]
  have o : (∑ a ∈ (c k).support, e a • ι a).order = -(k : ℤ) := by
    rw [core_arithmetic_eq_zero_of_coeff_lem (σ : E →+* K) q]
    have z0 : J (z k) ≠ 0 := fun r => by simp [r] at matrix_linear_ne_zero_lem_38
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (matrix_linear_ne_zero_lem_38.trans_ne one_ne_zero)) (not_lt.1 fun l => ?_)
    exact z0 (HahnSeries.coeff_order_eq_zero.1 (((X (z k)).1 k).1 (by simpa using artin_galois_iff_lem_392.1 matrix_linear_mem_lem_1776 x) _ l))
  refine ⟨⟨(c k).support, e, fun a => by rw [Finsupp.mem_support_iff, ← he, map_ne_zero]⟩, _, rfl, o,
    σ.injective ?_, fun n => hb _ ?_, fun i => hb _ ?_⟩
  · change σ (∑ a ∈ (c k).support, e a • ι a).leadingCoeff = σ 1
    rw [HahnSeries.leadingCoeff_eq, o, ← q, matrix_linear_ne_zero_lem_38, map_one]
  · exact Set.mem_of_eq_of_mem (q n).symm (matrix_linear_mem_lem_616 n)
  · refine Set.mem_of_eq_of_mem ?_ (polynomialRingsDef_754 i)
    change σ (∑ a ∈ (c k).support, e a * χ i a) = _
    rw [← hc k matrix_linear_mem_lem_1776, Finsupp.sum, (sum_eq_lem_2100 (y i) ψ (fun a => R.reg a _ (ne i)) _ _).2, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, he, hχ]

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
