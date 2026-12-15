import Proofs.MatrixLinear.CoreArithmeticNs2568AbsExists316
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
theorem matrix_linear_eq_lem_13548 [PureShimuraBounds.T.Sc] (hG : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) (hE : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) (hU : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred586) : PureShimura.CoreArithmeticNs2568.T.CoreArithmeticNs1604 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := hE c
  obtain ⟨MatrixLinearFramesNs, h_step_hyp_49010⟩ := hU c
  refine ⟨2 * MatrixLinearFramesNs + 2 * IsLogSumLePred8 + 2, ?_⟩
  intro n L K _ _ v b h_step_hyp_7150 V h r Q I hz hh hV h_le_hyp_3440 h0 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_10042 hQ
  have hb := matrix_linear_le_lem_2060 L v h_step_hyp_7150
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hle : ∀ k ≤ 2 * MatrixLinearFramesNs + 2 * IsLogSumLePred8 + 2, b ^ k * r < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_30096 := h_step_hyp_55322 n L K v b h_step_hyp_7150 h hz hh
  obtain ⟨h_det_hyp_70, -, -⟩ := hCE n L K v b h_step_hyp_7150
  have h_mem_hyp_2458 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_le_hyp_3440 x hx
  obtain ⟨h_eq_hyp_8246, h_step_hyp_35274, h_step_hyp_16164, h_step_hyp_19398⟩ := h_step_hyp_30096 (Set.Iic 0)
  obtain ⟨h_step_hyp_37890, -, h_step_hyp_45794, h_step_hyp_10896⟩ := hQ 0 h_step_hyp_10042
  let f : Q 0 →ₗ[K] (V ⊓ lo L h 0 : Submodule K (IsPolynomialRingsEqPred490 n K)) :=
    { toFun := fun x => ⟨h_eq_hyp_8246 *ᵥ x.1, matrix_linear_mem_of_submodule_lem_180 h_mem_hyp_2458 h_step_hyp_35274 (h_step_hyp_37890 x.2), matrix_linear_mem_lem_1464 L h_step_hyp_19398 hz _⟩
      map_add' := fun x y => by ext1; simp [mulVec_add]
      map_smul' := fun a x => by ext1; simp [mulVec_smul] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : h_eq_hyp_8246 *ᵥ x.1 = 0 := congrArg Subtype.val hx
    have : x.1 = 0 := matrix_linear_eq_zero_lem_266 L v h_step_hyp_19398 h_step_hyp_16164 (hp IsLogSumLePred8) hx' h0 (hle IsLogSumLePred8 (by omega))
      (fun s s0 hs => by obtain ⟨y, hy, -, hy2⟩ := h_step_hyp_45794 x.1 x.2 s s0 hs; exact ⟨y, hy, hy2⟩)
    exact Subtype.ext this
  have h_eq_hyp_4328 : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective finj) h_step_hyp_10896)).1 finj
  have infPlaceFinPlaceDiscrDef : h ∈ V ⊓ lo L h 0 := ⟨h_le_hyp_3440, matrix_linear_le_lem_878 L h 0 ((matrix_linear_iff_lem_706 L).2 (by rw [PureShimura.L.matrix_linear_eq_zero_lem_986]; simp))⟩
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := h_eq_hyp_4328 ⟨h, infPlaceFinPlaceDiscrDef⟩
  have h_step_hyp_23164 : h_eq_hyp_8246 *ᵥ q0.1 = h := congrArg Subtype.val polynomial_rings_eq_lem_1442
  set m := q0.1 - h with hm
  have h_supp_subset_hyp_12 : m ∈ V := V.sub_mem (h_step_hyp_37890 q0.2) h_le_hyp_3440
  have h_lt_hyp_344 : m ∈ lo L (-h) (-1) := by
    have := matrix_linear_mem_lem_1594 L h_step_hyp_19398 hz q0.1; rw [h_step_hyp_23164] at this; simpa using this
  have hmb : ConvexMeasureSitesNs v (b ^ (IsLogSumLePred8 + 1) * r) m := by
    obtain ⟨s, s0, hs, artin_galois_exists_of_submodule_matrix_lem⟩ := abs_exists_lem_316 v q0.1
    obtain ⟨y, hy, -, hy2⟩ := h_step_hyp_45794 q0.1 q0.2 s s0 hs
    have h_step_hyp_32508 : m = (1 - h_eq_hyp_8246) *ᵥ (q0.1 - y) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, h_step_hyp_23164, matrix_linear_eq_lem_5130 L h_step_hyp_19398 hy, hm]; abel
    have hm1 : ConvexMeasureSitesNs v (b ^ IsLogSumLePred8 * (r * s)) m := by
      rw [h_step_hyp_32508]; exact (matrix_linear_eq_zero_lem_936 v h_step_hyp_16164 (hp IsLogSumLePred8)).suppCoeffDef hy2 (hp0 _) (mul_nonneg h0 s0)
    have finrank_le_lem_260 : s ≤ b := by
      have hq : ConvexMeasureSitesNs v (max b (b ^ IsLogSumLePred8 * (r * s))) q0.1 := by
        have : q0.1 = h + m := by rw [hm]; abel
        rw [this]
        exact ConvexMeasureSitesNs.add (matrix_linear_le_lem_1488 v hh (le_max_left _ _)) (matrix_linear_le_lem_1488 v hm1 (le_max_right _ _))
      have := artin_galois_exists_of_submodule_matrix_lem _ (le_trans (by linarith) (le_max_left _ _)) hq
      rcases le_total b (b ^ IsLogSumLePred8 * (r * s)) with hc | hc
      · rw [max_eq_right hc] at this
        have hlt := hle IsLogSumLePred8 (by omega)
        nlinarith
      · rw [max_eq_left hc] at this; exact this
    refine matrix_linear_le_lem_1488 v hm1 ?_
    calc b ^ IsLogSumLePred8 * (r * s) ≤ b ^ IsLogSumLePred8 * (r * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left finrank_le_lem_260 h0) (hp0 IsLogSumLePred8)
      _ = b ^ (IsLogSumLePred8 + 1) * r := by ring
  set core_arithmetic_eq_lem_13686 := b ^ (IsLogSumLePred8 + 1) * r with hrm
  have h_le_hyp_2286 : 0 ≤ core_arithmetic_eq_lem_13686 := mul_nonneg (hp0 _) h0
  have h_le_hyp_8194 : ∀ k ≤ 2 * MatrixLinearFramesNs + IsLogSumLePred8 + 1, b ^ k * core_arithmetic_eq_lem_13686 ≤ b := by
    intro k hk
    have : b ^ k * core_arithmetic_eq_lem_13686 = b ^ (k + IsLogSumLePred8 + 1) * r := by rw [hrm]; ring
    rw [this]; linarith [hle (k + IsLogSumLePred8 + 1) (by omega)]
  obtain ⟨hA, -⟩ := h_step_hyp_49010 n L K v b h_step_hyp_7150 V h core_arithmetic_eq_lem_13686 hz hh hV h_le_hyp_3440 h_le_hyp_2286 (by simpa using h_le_hyp_8194 0 (by omega))
  obtain ⟨u, hu1, hu2⟩ := hA m ⟨h_supp_subset_hyp_12, h_lt_hyp_344⟩ hmb
  have hB := (h_step_hyp_49010 n L K v b h_step_hyp_7150 V h (b ^ MatrixLinearFramesNs * core_arithmetic_eq_lem_13686) hz hh hV h_le_hyp_3440 (mul_nonneg (hp0 _) h_le_hyp_2286) (h_le_hyp_8194 MatrixLinearFramesNs (by omega))).2
  obtain ⟨huG, combinatoricsGraphDef_132, h_step_hyp_29152, -, -, -⟩ := hB u hu1
  obtain ⟨-, h_eventually_hyp_30, -, h_step_hyp_31034, -, -⟩ := hB u⁻¹ h_step_hyp_29152
  set δ := b ^ MatrixLinearFramesNs * (b ^ MatrixLinearFramesNs * core_arithmetic_eq_lem_13686) with hδ
  have h_exp_hyp_160 : δ = b ^ (2 * MatrixLinearFramesNs + IsLogSumLePred8 + 1) * r := by rw [hδ, hrm]; ring
  have prop_fld_1244 : 0 ≤ δ := by rw [h_exp_hyp_160]; exact mul_nonneg (hp0 _) h0
  have hδ1 : δ ≤ 1 := by rw [h_exp_hyp_160]; linarith [hle (2 * MatrixLinearFramesNs + IsLogSumLePred8 + 1) (by omega)]
  have h_eq_hyp_1956 : r ≤ δ := by rw [h_exp_hyp_160]; nlinarith [hp (2 * MatrixLinearFramesNs + IsLogSumLePred8 + 1)]
  have h_le_hyp_576 : b ^ IsLogSumLePred8 * δ < 1 := by
    rw [h_exp_hyp_160, ← mul_assoc, ← pow_add]; exact hle _ (by omega)
  have h_step_hyp_21694 : MatrixLinearNs2280 v 1 u.1 := matrix_linear_eq_lem_466 v combinatoricsGraphDef_132 hδ1
  have h_step_hyp_33568 : MatrixLinearNs2280 v 1 (u⁻¹).1 := matrix_linear_eq_lem_466 v h_eventually_hyp_30 hδ1
  have h_eq_hyp_9392 : PureShimura.L.MatrixLinearNs2814 L (u⁻¹).1 := ((Submonoid.mem_units_iff _ _).1 (h_det_hyp_70 ((IsSubmoduleAbsExistsPred80 L K).inv_mem huG)).1).1
  refine ⟨u, matrix_linear_prop_of_submodule_lem_102 L v hu1 ?_, fun i hi => ?_⟩
  · have : b ^ MatrixLinearFramesNs * core_arithmetic_eq_lem_13686 = b ^ (MatrixLinearFramesNs + IsLogSumLePred8 + 1) * r := by rw [hrm]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀        hb (by omega)) h0
  obtain ⟨h_le_hyp_10380, h_step_hyp_54670, h_nat_deg_hyp_20, h_step_hyp_19510⟩ := hQ i hi
  obtain ⟨πi, h_step_hyp_31888, h_step_hyp_17212, h_step_hyp_54134⟩ := h_step_hyp_30096 (Set.Iic i)
  set W := (Q i).map (u⁻¹).1.mulVecLin with hW
  have h_step_hyp_818 : ∀ x, x ∈ W ↔ u.1 *ᵥ x ∈ Q i := by
    intro x; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [mulVec_mulVec] using hq
    · intro hx; exact ⟨u.1 *ᵥ x, hx, by simp [mulVec_mulVec]⟩
  have hWV : W ≤ V := by
    intro x hx
    rw [h_step_hyp_818] at hx
    have : x = (u⁻¹).1 *ᵥ (u.1 *ᵥ x) := by simp [mulVec_mulVec]
    rw [this, ← h_step_hyp_31034]
    exact Submodule.mem_map_of_mem (h_le_hyp_10380 hx)
  have h_step_hyp_40394 : (u⁻¹).1 *ᵥ q0.1 = h := by
    have : q0.1 = u.1 *ᵥ h := by rw [hu2, hm]; abel
    rw [this, mulVec_mulVec]; simp
  have h_mem_hyp_2188 : ∀ x ∈ W, ad L K h *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨ad L K q0.1 *ᵥ q, h_step_hyp_54670 q0.1 q0.2 q hq, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← h_step_hyp_40394, mulVec_mulVec, h_eq_hyp_9392 q0.1, ← mulVec_mulVec]
  have h_le_hyp_3238 : W ≤ lo L h i := by
    intro x hx
    have hpx : πi *ᵥ x ∈ W := matrix_linear_mem_of_submodule_lem_180 h_mem_hyp_2188 h_step_hyp_31888 hx
    have h_le_hyp_14420 : x - πi *ᵥ x ∈ W := W.sub_mem hx hpx
    have h_step_hyp_21172 : πi *ᵥ (x - πi *ᵥ x) = 0 := by rw [mulVec_sub, matrix_linear_eq_lem_12608 L h_step_hyp_54134 hz, sub_self]
    have h_eq_hyp_7932 : x - πi *ᵥ x = 0 := by
      refine matrix_linear_eq_zero_lem_266 L v h_step_hyp_54134 h_step_hyp_17212 (hp IsLogSumLePred8) h_step_hyp_21172 prop_fld_1244 h_le_hyp_576 (fun s s0 hs => ?_)
      have hq := (h_step_hyp_818 _).1 h_le_hyp_14420
      have hsq : ConvexMeasureSitesNs v s (u.1 *ᵥ (x - πi *ᵥ x)) := by simpa using h_step_hyp_21694.suppCoeffDef hs zero_le_one s0
      obtain ⟨y, hy, core_arithmetic_eq_lem_9086, hy2⟩ := h_nat_deg_hyp_20 _ hq s s0 hsq
      refine ⟨y, hy, ?_⟩
      have e : x - πi *ᵥ x - y = (u⁻¹).1 *ᵥ (u.1 *ᵥ (x - πi *ᵥ x) - y) + ((u⁻¹).1 - 1) *ᵥ y := by
        rw [mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
        simp only [Units.inv_mul, one_mulVec]; abel
      rw [e]
      refine ConvexMeasureSitesNs.add (matrix_linear_le_lem_1488 v (h_step_hyp_33568.suppCoeffDef hy2 zero_le_one (mul_nonneg h0 s0)) ?_) (h_eventually_hyp_30.suppCoeffDef core_arithmetic_eq_lem_9086 prop_fld_1244 s0)
      nlinarith
    have : x = πi *ᵥ x := by rw [← sub_eq_zero]; exact h_eq_hyp_7932
    rw [this]; exact matrix_linear_mem_lem_1464 L h_step_hyp_54134 hz _
  have hinj : Function.Injective (u⁻¹).1.mulVecLin := fun a b hab => by
    have := congrArg (u.1 *ᵥ ·) hab
    simpa [mulVec_mulVec] using this
  have hfin : Module.finrank K W = Module.finrank K (Q i) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Q i))).symm
  have h_step_hyp_38784 : W = V ⊓ lo L h i := Submodule.eq_of_le_of_finrank_le (le_inf hWV h_le_hyp_3238) (h_step_hyp_19510.trans hfin.ge)
  rw [← h_step_hyp_38784, hW, ← Submodule.map_comp]
  have : u.1.mulVecLin ∘ₗ (u⁻¹).1.mulVecLin = LinearMap.id := LinearMap.ext fun x => by simp [mulVec_mulVec]
  rw [this, Submodule.map_id]
end PureShimura.CoreArithmeticNs2568
