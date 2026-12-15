import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter Module CoreArithmeticNs3662 IntermediateField DynamicalSetting
open scoped Classical Pointwise

namespace CoreArithmeticNs1828

theorem sum_eq_lem_20 {m n : ℕ} {ε x y h c : ℝ} (hε : 0 < ε) (hm : 1 < ε * m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (core_arithmetic_prop_lem_2620 : ((m * n + 1 : ℕ) : ℝ) * x ≤ ((m * n : ℕ) : ℝ) * y + n * h + c) :
    x - y ≤ ε * h + |c| := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have h_matrix_eq_hyp_6 := mul_nonneg hε.le hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at core_arithmetic_prop_lem_2620
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        linarith
      · exact_mod_cast h0
    push_cast at core_arithmetic_prop_lem_2620
    have hN : (1 : ℝ) ≤ m * n := by nlinarith
    have h1 : 0 ≤ n * h * (ε * m - 1) := mul_nonneg (mul_nonneg (by linarith) hh) (by linarith)
    have h2 : 0 ≤ (m * n - 1) * |c| := mul_nonneg (by linarith) hc0
    have h3 : (m * n : ℝ) * (x - y) ≤ (m * n) * (ε * h + |c|) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

variable {I : Type} {U : Filter I} {K : Type} [Field K] {φ : I → K → ArtinGaloisStruct462}

theorem artin_galois_eventually_lem_24 (hH : ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
      (∀ᶠ i in U, 0 ≤ mvpoly_poly_lin_indep_le_lem (φ i) S ∧ mvpoly_poly_lin_indep_le_lem (φ i) (S * T) = mvpoly_poly_lin_indep_le_lem (φ i) S + mvpoly_poly_lin_indep_le_lem (φ i) T) ∧
      (CombinatoricsGraphNs12 S T → ∃ C, ∀ᶠ i in U, mvpoly_poly_lin_indep_le_lem (φ i) S ≤ mvpoly_poly_lin_indep_le_lem (φ i) T + C))
    (h1 : ∀ f i, mvpoly_poly_lin_indep_le_lem (φ i) {f} = 0) (R : Finset K) {r : K} (hr : r ∈ R) (hr0 : r ≠ 0) :
    ∀ k : ℕ, ∀ᶠ i in U, mvpoly_poly_lin_indep_le_lem (φ i) (R ^ k) = k * mvpoly_poly_lin_indep_le_lem (φ i) R := by
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h1]; simp
  | succ k ih =>
    filter_upwards [ih, (hH (R ^ k) R ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩ ⟨r, hr, hr0⟩).1]
      with i hi hi'
    rw [pow_succ, hi'.2, hi]
    push_cast
    ring

end CoreArithmeticNs1828

open CoreArithmeticNs1828 in
theorem polynomial_rings_eq_lem_4544 : IsCoreArithmeticEqPred906 := by
  intro hA hH hM h_step_hyp_7826 h_step_hyp_47116 I U K _ _ _ φ κ _ a hφ halg A f hf h_eq_hyp_8354 ε hε
  obtain ⟨S, T, hSA, h_mem_hyp_672, ⟨s0, h_le_hyp_270, hs0⟩, ⟨t0, h_step_hyp_4138, matrix_linear_exists_lem_1318⟩, hfe⟩ := hf
  have hSn : ∃ s ∈ S, s ≠ 0 := ⟨s0, h_le_hyp_270, hs0⟩
  have h_eq_hyp_5220 : ∃ s ∈ T, s ≠ 0 := ⟨t0, h_step_hyp_4138, matrix_linear_exists_lem_1318⟩
  have h_step_hyp_61526 : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
      ∀ i : K →+* Ω, integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ T)) ≤
        integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) := by
    intro L Ω _ _ _ t ht i
    have h0 := h_eq_hyp_8354 L Ω t ht i
    have heq : (fun b : ArtinGaloisDefsNs6 L t => f ⟨Ω, i, IsIntegralExistsPred b.1⟩) = fun b =>
        Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) - Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ T) :=
      funext fun b => matrix_linear_eq_lem_4724 i hfe (IsIntegralExistsPred b.1)
    rw [heq] at h0
    have h_mem_hyp_4196 := ((hM K L Ω t ht i).2 S s0 h_le_hyp_270 hs0).1
    have hTs := ((hM K L Ω t ht i).2 T t0 h_step_hyp_4138 matrix_linear_exists_lem_1318).1
    have artin_galois_le_lem_818 := hA.mean L Ω t ht
    have hsub := artin_galois_le_lem_818.map₂ (fun x y => x - y) _ _ (by simp) h_mem_hyp_4196 hTs
    have matrix_linear_le_lem_250 := artin_galois_le_lem_818.val_fld_2324.add _ _ hsub hTs
    have e2 : ((fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) -
        Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ T)) + fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ T)) =
        fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) := by
      funext b
      simp
    rw [e2] at matrix_linear_le_lem_250
    linarith
  have : Fintype κ := Fintype.ofFinite κ
  set H : Finset K := insert 1 (Finset.univ.image a) with h_step_hyp_47006
  have h_mem_hyp_1742 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hadj : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rw [h_step_hyp_47006, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact one_mem _
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact subset_adjoin _ _ hx
    · rw [adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact subset_adjoin _ _ (by simp [h_step_hyp_47006])
  have h_step_hyp_41978 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := by
    rw [hadj]
    exact halg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h_step_hyp_37180 : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨g, n, hg, hdom⟩ := h_step_hyp_7826 K S T H m h_mem_hyp_1742 hSn h_eq_hyp_5220 h_step_hyp_41978 h_step_hyp_61526
  obtain ⟨h_le_hyp_1782, h_step_hyp_49376, h_le_hyp_768⟩ := hH I U K φ κ a hφ halg
  have h_le_hyp_13642 : ∃ s ∈ {g} * T ^ (m * n + 1), s ≠ 0 :=
    ⟨g * t0 ^ (m * n + 1), Finset.mul_mem_mul (Finset.mem_singleton_self g) (Finset.pow_mem_pow h_step_hyp_4138),
      mul_ne_zero hg (pow_ne_zero _ matrix_linear_exists_lem_1318)⟩
  have h_step_hyp_32994 : ∃ s ∈ S ^ (m * n) * H ^ n, s ≠ 0 :=
    ⟨s0 ^ (m * n) * 1 ^ n, Finset.mul_mem_mul (Finset.pow_mem_pow h_le_hyp_270) (Finset.pow_mem_pow h_mem_hyp_1742),
      by simp [hs0]⟩
  have h_le_hyp_10888 : ∃ s ∈ H, s ≠ 0 := ⟨1, h_mem_hyp_1742, one_ne_zero⟩
  have hgn : ∃ s ∈ ({g} : Finset K), s ≠ 0 := ⟨g, Finset.mem_singleton_self g, hg⟩
  have h_mem_hyp_3346 : ∀ (R : Finset K) (r : K), r ∈ R → r ≠ 0 → ∀ k : ℕ, ∃ s ∈ R ^ k, s ≠ 0 :=
    fun R r hr hr0 k => ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩
  obtain ⟨C', hC'⟩ := (h_le_hyp_1782 _ _ h_le_hyp_13642 h_step_hyp_32994).2 hdom
  have zmodDef_180 := (h_le_hyp_1782 {g} (T ^ (m * n + 1)) hgn (h_mem_hyp_3346 T t0 h_step_hyp_4138 matrix_linear_exists_lem_1318 _)).1
  have zmodDef_270 := (h_le_hyp_1782 (S ^ (m * n)) (H ^ n) (h_mem_hyp_3346 S s0 h_le_hyp_270 hs0 _) (h_mem_hyp_3346 H 1 h_mem_hyp_1742 one_ne_zero _)).1
  have mvpolyPolyIdealDef_116 := artin_galois_eventually_lem_24 h_le_hyp_1782 h_step_hyp_49376 T h_step_hyp_4138 matrix_linear_exists_lem_1318 (m * n + 1)
  have pS := artin_galois_eventually_lem_24 h_le_hyp_1782 h_step_hyp_49376 S h_le_hyp_270 hs0 (m * n)
  have h_step_hyp_51980 := artin_galois_eventually_lem_24 h_le_hyp_1782 h_step_hyp_49376 H h_mem_hyp_1742 one_ne_zero n
  have convexMeasureDef_254 := (h_le_hyp_1782 S T hSn h_eq_hyp_5220).1
  have matrix_linear_mem_lem_2576 := (h_le_hyp_1782 T S h_eq_hyp_5220 hSn).1
  have coreArithmeticDef_438 := (h_le_hyp_1782 H S h_le_hyp_10888 hSn).1
  have coreArithmeticDef_776 := h_le_hyp_768 κ a
  have tot := h_step_hyp_47116 I U K φ κ a hφ halg S T hSn h_eq_hyp_5220 f hfe
  refine ⟨|C'|, S ∪ T, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hSA h_mem_hyp_672
  filter_upwards [hC', zmodDef_180, zmodDef_270, mvpolyPolyIdealDef_116, pS, h_step_hyp_51980, convexMeasureDef_254, matrix_linear_mem_lem_2576, coreArithmeticDef_438, coreArithmeticDef_776, tot] with
    i hC h_step_hyp_17816 h_step_hyp_25582 h_step_hyp_1338 h_step_hyp_13596 h_step_hyp_35972 h_step_hyp_15008 h_step_hyp_28992 h_step_hyp_26698 h_step_hyp_54664 h_step_hyp_52080
  intro E _ _ _ T' core_arithmetic_prop_lem_2620
  obtain ⟨hsupp, h_le_hyp_7034⟩ := h_step_hyp_52080 E T' core_arithmetic_prop_lem_2620
  refine ⟨hsupp, ?_⟩
  rw [h_le_hyp_7034]
  have h_le_hyp_178 : ((m * n + 1 : ℕ) : ℝ) * mvpoly_poly_lin_indep_le_lem (φ i) T ≤ ((m * n : ℕ) : ℝ) * mvpoly_poly_lin_indep_le_lem (φ i) S +
      n * mvpoly_poly_lin_indep_le_lem (φ i) H + C' := by
    rw [h_step_hyp_17816.2, h_step_hyp_25582.2, h_step_hyp_1338, h_step_hyp_13596, h_step_hyp_35972, h_step_hyp_49376] at hC
    linarith
  have hk := sum_eq_lem_20 hε h_step_hyp_37180 h_step_hyp_28992.1 h_step_hyp_15008.1 h_step_hyp_26698.1 h_le_hyp_178
  have h_step_hyp_26008 : mvpoly_poly_lin_indep_le_lem (φ i) H = ht fun j => φ i (a j) := h_step_hyp_54664
  rw [h_step_hyp_26008] at hk
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

end Arithmetic2.Parshin.LinearRecurrenceNs8
