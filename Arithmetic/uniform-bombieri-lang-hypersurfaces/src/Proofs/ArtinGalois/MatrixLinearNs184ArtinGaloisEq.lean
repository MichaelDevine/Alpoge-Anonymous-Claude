import Mathlib
import Proofs.WittSubspace.MatrixLinearNs184SetupAlgebraicNumbers
import Proofs.ArtinGalois.MatrixLinearNs184FinPlaceLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open NumberField Module

variable {L : Type} [Field L] [NumberField L]

namespace P

theorem artin_galois_eq_of_fin_place_lem_12 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) :
    logFinPlaceDef D w p u u' = logFinPlaceDef D w p u' u := by
  unfold logFinPlaceDef; rw [artin_galois_eq_of_fin_place_lem_16]

theorem artin_galois_eq_zero_of_fin_place_lem (D : ℕ) (hD : 1 ≤ D) (w : FinitePlace L) (p : ℕ) (x : L) :
    logFinPlaceDef D w p ![x, 1] ![x, 1] = 0 := by
  unfold logFinPlaceDef
  rw [artin_galois_eq_of_fin_place_lem_26, sub_self, map_zero, zero_div, zero_pow (by omega), zero_div,
    max_eq_left zero_le_one, Real.log_one]

omit [NumberField L] in
theorem convex_measure_ne_zero_lem_80 (x : L) : (![x, 1] : Fin 2 → L) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

theorem fin_place_abs_ne_zero_lem_4 {a : ℝ} (ha : 0 < a) : max 1 a⁻¹ = max 1 a / a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right ((one_le_inv₀ ha).mpr h), max_eq_left h, one_div]
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), max_eq_right h, div_self ha.ne']

theorem artin_galois_eq_of_fin_place_lem_22 (w : FinitePlace L) {x x' : L} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    complex_analytic_eq_lem_4 w ![x⁻¹, 1] ![x'⁻¹, 1] = complex_analytic_eq_lem_4 w ![x, 1] ![x', 1] := by
  have ha : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hb : 0 < w x' := FinitePlace.pos_iff.mpr hx'
  have matrix_linear_mem_lem_2736 : 0 < max 1 (w x) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmb : 0 < max 1 (w x') := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsub : x⁻¹ - x'⁻¹ = (x' - x) / (x * x') := by field_simp
  rw [artin_galois_eq_of_fin_place_lem_26, artin_galois_eq_of_fin_place_lem_26, hsub, map_div₀, map_mul, ← neg_sub x x', map_neg_eq_map, map_inv₀, map_inv₀,
    fin_place_abs_ne_zero_lem_4 ha, fin_place_abs_ne_zero_lem_4 hb]
  field_simp

variable {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ}

theorem artin_galois_ne_zero_of_fin_place_lem (Λ : CoreArithmeticNs2200 s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) : 0 < Λ.core_arithmetic_mem_lem_6 w := by
  unfold CoreArithmeticNs2200.core_arithmetic_mem_lem_6
  have hp0 : ((Λ.p w : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Λ.prime w hw).ne_zero
  have h1 := (FinitePlace.pos_iff (w := w)).mpr hp0
  have h2 := Real.log_neg h1 (Λ.small w hw)
  linarith

theorem artin_galois_lt_of_fin_place_lem_2 (Λ : CoreArithmeticNs2200 s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) (a : K)
    (ha : w (s' a) ≤ 1) : w (s a - s' a) < 1 := by
  by_cases h : w (s a) ≤ 1
  · rw [← neg_sub, map_neg_eq_map]; exact Λ.law w hw a h
  · exfalso
    push Not at h
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at h
    have h1 : w (s a⁻¹) < 1 := by rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have h2 := Λ.law w hw a⁻¹ h1.le
    have h3 : w (s' a⁻¹) < 1 := by
      have h4 := w.add_le (s a⁻¹) (s' a⁻¹ - s a⁻¹)
      have e : s a⁻¹ + (s' a⁻¹ - s a⁻¹) = s' a⁻¹ := by ring
      rw [e] at h4
      exact lt_of_le_of_lt h4 (max_lt h1 h2)
    rw [map_inv₀, map_inv₀] at h3
    have h_mvpoly_poly_ne_zero_hyp_22 : 0 < w (s' a) := FinitePlace.pos_iff.mpr ((map_ne_zero s').mpr ha0)
    have h5 := (inv_lt_one₀ h_mvpoly_poly_ne_zero_hyp_22).mp h3
    linarith

theorem finrank_eq_lem_244 [NumberField K] (f : K →+* L) :
    finrank ℚ f.toRatAlgHom.fieldRange = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq.symm

theorem artin_galois_le_of_fin_place_finrank_lem_2 [NumberField K] (Λ : CoreArithmeticNs2200 s s' p₀) {D : ℕ} (hD : finrank ℚ K ^ 2 ≤ D)
    {w : FinitePlace L} (hw : w ∈ Λ.S) (t : K) :
    complex_analytic_eq_lem_4 w ![s t, 1] ![s' t, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
  set E : IntermediateField ℚ L := s.toRatAlgHom.fieldRange ⊔ s'.toRatAlgHom.fieldRange with hE
  have hEfin : finrank ℚ E ≤ D := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [finrank_eq_lem_244, finrank_eq_lem_244, ← sq]
    exact hD
  have hmem : ∀ y : K, s' y - s y ∈ E := by
    intro y
    have h1 : s y ∈ E := (le_sup_left : s.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    have h2 : s' y ∈ E := (le_sup_right : s'.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    exact sub_mem h2 h1
  have key : ∀ y : K, w (s y) ≤ 1 → complex_analytic_eq_lem_4 w ![s y, 1] ![s' y, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
    intro y hy
    have h1 := Λ.law w hw y hy
    have h2 : w (s' y) ≤ 1 := by
      have h3 := w.add_le (s y) (s' y - s y)
      have e : s y + (s' y - s y) = s' y := by ring
      rw [e] at h3
      exact h3.trans (max_le hy h1.le)
    rw [artin_galois_eq_of_fin_place_lem_26, max_eq_left hy, max_eq_left h2, mul_one, div_one, ← neg_sub, map_neg_eq_map]
    exact artin_galois_le_of_fin_place_finrank_lem w (Λ.prime w hw) (Λ.small w hw) E hEfin (hmem y) h1
  by_cases ht : w (s t) ≤ 1
  · exact key t ht
  · push Not at ht
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; norm_num at ht
    have h := key t⁻¹ (by rw [map_inv₀, map_inv₀]; exact (inv_lt_one_of_one_lt₀ ht).le)
    rwa [map_inv₀, map_inv₀, artin_galois_eq_of_fin_place_lem_22 w ((map_ne_zero s).mpr matrix_linear_exists_lem_1318) ((map_ne_zero s').mpr matrix_linear_exists_lem_1318)] at h

end P

theorem FinPlaceSumStruct4 {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (D : ℕ) (Λ : CoreArithmeticNs2200 s s' p₀)
    (a b c : FinitePlace L → L) :
    (∀ w ∈ Λ.S, 0 < Λ.core_arithmetic_mem_lem_6 w) ∧ Λ.convex_measure_eq_zero_lem_24 D a b = Λ.convex_measure_eq_zero_lem_24 D b a ∧
      Λ.convex_measure_eq_zero_lem_24 D a c ≤ Λ.convex_measure_eq_zero_lem_24 D a b + Λ.convex_measure_eq_zero_lem_24 D b c ∧ (1 ≤ D → Λ.convex_measure_eq_zero_lem_24 D a a = 0) ∧
      ∑ w ∈ Λ.S.filter (fun w => ¬ complex_analytic_eq_lem_4 w ![a w, 1] ![b w, 1] < 1), Λ.core_arithmetic_mem_lem_6 w ≤ Λ.convex_measure_eq_zero_lem_24 D a b := by
  refine ⟨fun w hw => P.artin_galois_ne_zero_of_fin_place_lem Λ hw, ?_, ?_, ?_, ?_⟩
  · unfold CoreArithmeticNs2200.convex_measure_eq_zero_lem_24; exact Finset.sum_congr rfl fun w _ => P.artin_galois_eq_of_fin_place_lem_12 _ _ _ _ _
  · unfold CoreArithmeticNs2200.convex_measure_eq_zero_lem_24
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => P.artin_galois_le_of_fin_place_lem_6 _ _ _ _ _ _ (P.convex_measure_ne_zero_lem_80 _)
  · intro hD; unfold CoreArithmeticNs2200.convex_measure_eq_zero_lem_24; exact Finset.sum_eq_zero fun w _ => P.artin_galois_eq_zero_of_fin_place_lem D hD w _ _
  · unfold CoreArithmeticNs2200.convex_measure_eq_zero_lem_24
    calc ∑ w ∈ Λ.S.filter (fun w => ¬ complex_analytic_eq_lem_4 w ![a w, 1] ![b w, 1] < 1), Λ.core_arithmetic_mem_lem_6 w
        = ∑ w ∈ Λ.S.filter (fun w => ¬ complex_analytic_eq_lem_4 w ![a w, 1] ![b w, 1] < 1),
            logFinPlaceDef D w (Λ.p w) ![a w, 1] ![b w, 1] := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [Finset.mem_filter] at hw
          have h1 : complex_analytic_eq_lem_4 w ![a w, 1] ![b w, 1] = 1 := le_antisymm (P.fin_place_le_lem_4 _ _ _) (not_lt.mp hw.2)
          unfold CoreArithmeticNs2200.core_arithmetic_mem_lem_6
          rw [P.log_eq_of_fin_place_lem_2 _ _ _ _ _ h1]
      _ ≤ ∑ w ∈ Λ.S, logFinPlaceDef D w (Λ.p w) ![a w, 1] ![b w, 1] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => P.artin_galois_le_of_fin_place_lem_2 _ _ _ _ _

theorem WittSubspaceStruct134 {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (Λ : CoreArithmeticNs2200 s s' p₀) :
    ∃ Λ' : CoreArithmeticNs2200 s' s p₀, Λ'.wt = Λ.wt :=
  ⟨{ S := Λ.S, p := Λ.p, prime := Λ.prime, matrix_linear_mem_of_mvpoly_poly_lem_134 := Λ.matrix_linear_mem_of_mvpoly_poly_lem_134, small := Λ.small,
     law := fun _ hw a ha => P.artin_galois_lt_of_fin_place_lem_2 Λ hw a ha }, rfl⟩

theorem WittSubspaceStruct214 {K : Type} [Field K] [NumberField K] (S : ConvexMeasureNs30 K L) (τ : WittSubspaceSetupNs K L) (x : K) :
    S.artinGaloisDef_44 τ (S.matrix_linear_le_lem_12 x) = 0 := by
  unfold ConvexMeasureNs30.artinGaloisDef_44 CoreArithmeticNs2200.convex_measure_eq_zero_lem_24
  refine Finset.sum_eq_zero fun w hw => ?_
  have hst : τ.u S.s (S.matrix_linear_le_lem_12 x).1 w = S.s ((x - τ.a w) / τ.c w) := by
    simp [WittSubspaceSetupNs.u, ConvexMeasureNs30.matrix_linear_le_lem_12, map_div₀, map_sub]
  have h_step_hyp_57536 : τ.u S.s' (S.matrix_linear_le_lem_12 x).2 w = S.s' ((x - τ.a w) / τ.c w) := by
    simp [WittSubspaceSetupNs.u, ConvexMeasureNs30.matrix_linear_le_lem_12, map_div₀, map_sub]
  rw [hst, h_step_hyp_57536]
  have h := P.artin_galois_le_of_fin_place_finrank_lem_2 S.Λ S.hD hw ((x - τ.a w) / τ.c w)
  have hp0 : 0 < w ((S.Λ.p w : ℕ) : L) :=
    FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (S.Λ.prime w hw).ne_zero)
  unfold logFinPlaceDef
  rw [max_eq_left ((div_le_one hp0).mpr h), Real.log_one]

end MatrixLinearNs184
