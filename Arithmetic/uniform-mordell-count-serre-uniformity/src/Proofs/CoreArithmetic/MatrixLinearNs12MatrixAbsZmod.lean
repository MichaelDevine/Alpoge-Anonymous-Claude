module
public import Proofs.CoreArithmetic.MatrixLinearNs12PolySumZmod
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open UpperHalfPlane Matrix CongruenceSubgroup EisensteinSeries ModularForm Filter Complex
open scoped MatrixGroups Manifold

namespace CoreArithmeticNs2998

variable {N : ℕ}

def matrixAbsZmodDef (N : ℕ) (a : Fin 2 → ZMod N) : Set (Fin 2 → ℤ) :=
  {v | (↑) ∘ v = a}

def matrixZmodMatrixDef_4 (a : Fin 2 → ZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → ZMod N :=
  a ᵥ* M.map (Int.castRingHom (ZMod N))

lemma core_arithmetic_mem_of_matrix_zmod_lem_2 {a : Fin 2 → ZMod N} {v : Fin 2 → ℤ} (core_arithmetic_eq_lem_15176 : v ∈ matrixAbsZmodDef N a)
    (M : Matrix (Fin 2) (Fin 2) ℤ) : v ᵥ* M ∈ matrixAbsZmodDef N (matrixZmodMatrixDef_4 a M) := by
  change (↑) ∘ (v ᵥ* M) = a ᵥ* M.map (Int.castRingHom (ZMod N))
  ext i
  have hv' : (fun j => ((v j : ℤ) : ZMod N)) = a := core_arithmetic_eq_lem_15176
  have := (Int.castRingHom (ZMod N)).map_vecMul M v i
  rw [← hv']
  simpa [Function.comp_def] using this

lemma core_arithmetic_eq_of_matrix_zmod_lem_10 (a : Fin 2 → ZMod N) (M M' : Matrix (Fin 2) (Fin 2) ℤ) :
    matrixZmodMatrixDef_4 (matrixZmodMatrixDef_4 a M) M' = matrixZmodMatrixDef_4 a (M * M') := by
  simp only [matrixZmodMatrixDef_4, vecMul_vecMul, Matrix.map_mul]

lemma zmod_mem_lem_26 (a : Fin 2 → ZMod N) : matrixZmodMatrixDef_4 a 1 = a := by
  simp [matrixZmodMatrixDef_4]

lemma core_arithmetic_eq_of_zmod_lem_206 (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    matrixZmodMatrixDef_4 a γ = a := by
  rw [Gamma_mem] at hγ
  obtain ⟨h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094⟩ := hγ
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094]
  rw [matrixZmodMatrixDef_4, h, vecMul_one]

lemma matrix_eq_lem_2354 (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.mul_adjugate]

lemma matrix_eq_lem_164 (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.adjugate_mul]

def zmodDef_22 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    matrixAbsZmodDef N a ≃ matrixAbsZmodDef N (matrixZmodMatrixDef_4 a γ) where
  toFun v := ⟨v.1 ᵥ* γ, core_arithmetic_mem_of_matrix_zmod_lem_2 v.2 γ⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
      have := core_arithmetic_mem_of_matrix_zmod_lem_2 v.2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      rwa [core_arithmetic_eq_of_matrix_zmod_lem_10, matrix_eq_lem_2354, zmod_mem_lem_26] at this⟩
  left_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, matrix_eq_lem_2354, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, matrix_eq_lem_164, vecMul_one]

lemma core_arithmetic_eq_of_zmod_lem_116 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (v : matrixAbsZmodDef N a) :
    (zmodDef_22 a γ v : Fin 2 → ℤ) = v.1 ᵥ* γ := rfl

noncomputable def sumZmodZmodDef_2 (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' x : matrixAbsZmodDef N a, eisSummand k x z

lemma core_arithmetic_dvd_of_zmod_lem_2 (a : Fin 2 → ZMod N) (k : ℤ) (γ : SL(2, ℤ)) :
    sumZmodZmodDef_2 a k ∣[k] γ = sumZmodZmodDef_2 (matrixZmodMatrixDef_4 a γ) k := by
  ext1 z
  simp_rw [SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    sumZmodZmodDef_2, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ k)]
  congr 1
  rw [← (zmodDef_22 a γ).tsum_eq (eisSummand k · z)]
  simp only [core_arithmetic_eq_of_zmod_lem_116]

noncomputable def zmodDef_392 (a : Fin 2 → ZMod N) (k : ℤ) : SlashInvariantForm (Gamma N) k where
  toFun := sumZmodZmodDef_2 a k
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, core_arithmetic_dvd_of_zmod_lem_2, core_arithmetic_eq_of_zmod_lem_206 a hA]

lemma core_arithmetic_eq_of_zmod_lem_66 (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) :
    zmodDef_392 a k z = sumZmodZmodDef_2 a k z := rfl

lemma tendsto_sum_mem_of_zmod_lem {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (matrixAbsZmodDef N a)) ↦ (∑ x ∈ s, eisSummand k x ·))
      (sumZmodZmodDef_2 a k ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by norm_cast
  have core_arithmetic_eq_zero_lem_990 : Summable fun x : matrixAbsZmodDef N a ↦ ‖x.val‖ ^ (-k) :=
    mod_cast (summable_one_div_norm_rpow hk').subtype (· ∈ matrixAbsZmodDef N a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact, sumZmodZmodDef_2]
  intro K hK
  obtain ⟨A, B, hB, h_step_hyp_56190⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := core_arithmetic_eq_zero_lem_990.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun p z hz ↦ ?_)).mono h_step_hyp_56190
  simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) p hB hz

lemma tendsto_abs_lt_of_zmod_lem {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformlyOn (fun (s : Finset (matrixAbsZmodDef N a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand k x z)) (↑ₕ(zmodDef_392 a k))
          Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← Set.image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact tendsto_sum_mem_of_zmod_lem hk a
  · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
      Set.mapsTo_range_iff, Set.mem_univ, forall_const]

theorem core_arithmetic_prop_of_zmod_lem_72 {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    MDiff (zmodDef_392 a k) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕzmodDef_392 a k) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (zmodDef_392 a k) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact (tendsto_abs_lt_of_zmod_lem hk a).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

lemma norm_sum_le_of_zmod_lem_2 (a : Fin 2 → ZMod N) {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    ‖sumZmodZmodDef_2 a k z‖ ≤ ∑' (x : Fin 2 → ℤ), ‖eisSummand k x z‖ :=
  le_trans (norm_tsum_le_tsum_norm ((summable_norm_eisSummand hk z).subtype _))
    (Summable.tsum_subtype_le (fun (x : Fin 2 → ℤ) ↦ ‖(eisSummand k x z)‖) _ (fun _ ↦ norm_nonneg _)
      (summable_norm_eisSummand hk z))

theorem core_arithmetic_dvd_of_zmod_lem [NeZero N] (a : Fin 2 → ZMod N) {k : ℤ}
    (hk : 3 ≤ k) (A : SL(2, ℤ)) : IsBoundedAtImInfty (zmodDef_392 a k ∣[k] A) := by
  simp_rw [UpperHalfPlane.isBoundedAtImInfty_iff, zmodDef_392] at *
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k) * ‖x‖ ^ (-k), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N))
  rw [SlashInvariantForm.coe_mk, core_arithmetic_dvd_of_zmod_lem_2, ← core_arithmetic_eq_of_zmod_lem_66,
    ← SlashInvariantForm.T_zpow_width_invariant N k n (zmodDef_392 (matrixZmodMatrixDef_4 a A) k) z]
  apply le_trans (norm_sum_le_of_zmod_lem_2 (matrixZmodMatrixDef_4 a A) hk _)
  have hk' : (2 : ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum _
  · exact_mod_cast (summable_one_div_norm_rpow hk').mul_left <| r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k)
  · intro x
    simp_rw [eisSummand, norm_zpow]
    exact_mod_cast
      summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x two_pos
      (verticalStrip_anti_right N hz hn)

noncomputable def zmodDef_108 [NeZero N] {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := zmodDef_392 a k
  slash_action_eq' := (zmodDef_392 a k).slash_action_eq'
  holo' := core_arithmetic_prop_of_zmod_lem_72 hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ core_arithmetic_dvd_of_zmod_lem a hk γ

end CoreArithmeticNs2998

open CoreArithmeticNs2998 in
theorem core_arithmetic_le_lem_2580 : CoreArithmeticNs2998 := by
  intro p k _ hk a
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨((2 * (Real.pi : ℂ) * Complex.I) ^ k)⁻¹ • zmodDef_108 hk' a, fun τ => ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  change ∑' x : matrixAbsZmodDef p a, eisSummand k x τ = _
  rw [tsum_subtype (matrixAbsZmodDef p a) (fun v => eisSummand k v τ)]
  refine tsum_congr fun v => ?_
  by_cases core_arithmetic_eq_lem_15176 : (fun i => (v i : ZMod p)) = a
  · simp [Set.indicator_of_mem (show v ∈ matrixAbsZmodDef p a from core_arithmetic_eq_lem_15176), core_arithmetic_eq_lem_15176]
  · simp [Set.indicator_of_notMem (show v ∉ matrixAbsZmodDef p a from core_arithmetic_eq_lem_15176), core_arithmetic_eq_lem_15176]

end Arithmetic2.Variants.MatrixLinearNs12
