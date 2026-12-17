module
public import Proofs.Polynomial.PolyMatrixRingHom6
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open UpperHalfPlane Matrix CongruenceSubgroup EisensteinSeries ModularForm Filter Complex
open scoped MatrixGroups Manifold

namespace AuxNs5121

variable {N : ℕ}

def zmodDef_152 (N : ℕ) (a : Fin 2 → ZMod N) : Set (Fin 2 → ℤ) :=
  {v | (↑) ∘ v = a}

def matrixZmodDef_8 (a : Fin 2 → ZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → ZMod N :=
  a ᵥ* M.map (Int.castRingHom (ZMod N))

lemma mem_of_matrix_zmod_lem_8 {a : Fin 2 → ZMod N} {v : Fin 2 → ℤ} (aux_sym_6589 : v ∈ zmodDef_152 N a)
    (M : Matrix (Fin 2) (Fin 2) ℤ) : v ᵥ* M ∈ zmodDef_152 N (matrixZmodDef_8 a M) := by
  change (↑) ∘ (v ᵥ* M) = a ᵥ* M.map (Int.castRingHom (ZMod N))
  ext i
  have hv' : (fun j => ((v j : ℤ) : ZMod N)) = a := aux_sym_6589
  have := (Int.castRingHom (ZMod N)).map_vecMul M v i
  rw [← hv']
  simpa [Function.comp_def] using this

lemma eq_of_matrix_zmod_lem_56 (a : Fin 2 → ZMod N) (M M' : Matrix (Fin 2) (Fin 2) ℤ) :
    matrixZmodDef_8 (matrixZmodDef_8 a M) M' = matrixZmodDef_8 a (M * M') := by
  simp only [matrixZmodDef_8, vecMul_vecMul, Matrix.map_mul]

lemma eq_of_zmod_lem_191 (a : Fin 2 → ZMod N) : matrixZmodDef_8 a 1 = a := by
  simp [matrixZmodDef_8]

lemma eq_of_zmod_lem_280 (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    matrixZmodDef_8 a γ = a := by
  rw [Gamma_mem] at hγ
  obtain ⟨h_step_44196, aux_sym_3145, h_step_42554, h_step_11541⟩ := hγ
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_44196, aux_sym_3145, h_step_42554, h_step_11541]
  rw [matrixZmodDef_8, h, vecMul_one]

lemma matrix_eq_lem_270 (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.mul_adjugate]

lemma matrix_eq_lem_23 (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.adjugate_mul]

def matrixZmodDef_3 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    zmodDef_152 N a ≃ zmodDef_152 N (matrixZmodDef_8 a γ) where
  toFun v := ⟨v.1 ᵥ* γ, mem_of_matrix_zmod_lem_8 v.2 γ⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
      have := mem_of_matrix_zmod_lem_8 v.2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      rwa [eq_of_matrix_zmod_lem_56, matrix_eq_lem_270, eq_of_zmod_lem_191] at this⟩
  left_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, matrix_eq_lem_270, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, matrix_eq_lem_23, vecMul_one]

lemma eq_of_zmod_lem_149 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (v : zmodDef_152 N a) :
    (matrixZmodDef_3 a γ v : Fin 2 → ℤ) = v.1 ᵥ* γ := rfl

noncomputable def zmodComplexSumDef (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' x : zmodDef_152 N a, eisSummand k x z

lemma eq_of_zmod_lem_133 (a : Fin 2 → ZMod N) (k : ℤ) (γ : SL(2, ℤ)) :
    zmodComplexSumDef a k ∣[k] γ = zmodComplexSumDef (matrixZmodDef_8 a γ) k := by
  ext1 z
  simp_rw [SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    zmodComplexSumDef, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ k)]
  congr 1
  rw [← (matrixZmodDef_3 a γ).tsum_eq (eisSummand k · z)]
  simp only [eq_of_zmod_lem_149]

noncomputable def aux_sym_10619 (a : Fin 2 → ZMod N) (k : ℤ) : SlashInvariantForm (Gamma N) k where
  toFun := zmodComplexSumDef a k
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, eq_of_zmod_lem_133, eq_of_zmod_lem_280 a hA]

lemma eq_of_zmod_lem_95 (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) :
    aux_sym_10619 a k z = zmodComplexSumDef a k z := rfl

lemma filter_finset_mem_of_zmod_lem {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (zmodDef_152 N a)) ↦ (∑ x ∈ s, eisSummand k x ·))
      (zmodComplexSumDef a k ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by norm_cast
  have aux_sym_10043 : Summable fun x : zmodDef_152 N a ↦ ‖x.val‖ ^ (-k) :=
    mod_cast (summable_one_div_norm_rpow hk').subtype (· ∈ zmodDef_152 N a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact, zmodComplexSumDef]
  intro K hK
  obtain ⟨A, B, hB, h_step_49744⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := aux_sym_10043.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun p z hz ↦ ?_)).mono h_step_49744
  simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) p hB hz

lemma complex_filter_lt_of_zmod_lem {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformlyOn (fun (s : Finset (zmodDef_152 N a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand k x z)) (↑ₕ(aux_sym_10619 a k))
          Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← Set.image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact filter_finset_mem_of_zmod_lem hk a
  · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
      Set.mapsTo_range_iff, Set.mem_univ, forall_const]

theorem of_zmod_lem_215 {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    MDiff (aux_sym_10619 a k) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕaux_sym_10619 a k) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (aux_sym_10619 a k) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact (complex_filter_lt_of_zmod_lem hk a).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

lemma norm_sum_le_of_zmod_lem_4 (a : Fin 2 → ZMod N) {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    ‖zmodComplexSumDef a k z‖ ≤ ∑' (x : Fin 2 → ℤ), ‖eisSummand k x z‖ :=
  le_trans (norm_tsum_le_tsum_norm ((summable_norm_eisSummand hk z).subtype _))
    (Summable.tsum_subtype_le (fun (x : Fin 2 → ℤ) ↦ ‖(eisSummand k x z)‖) _ (fun _ ↦ norm_nonneg _)
      (summable_norm_eisSummand hk z))

theorem aux_sym_2862 [NeZero N] (a : Fin 2 → ZMod N) {k : ℤ}
    (hk : 3 ≤ k) (A : SL(2, ℤ)) : IsBoundedAtImInfty (aux_sym_10619 a k ∣[k] A) := by
  simp_rw [UpperHalfPlane.isBoundedAtImInfty_iff, aux_sym_10619] at *
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k) * ‖x‖ ^ (-k), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N))
  rw [SlashInvariantForm.coe_mk, eq_of_zmod_lem_133, ← eq_of_zmod_lem_95,
    ← SlashInvariantForm.T_zpow_width_invariant N k n (aux_sym_10619 (matrixZmodDef_8 a A) k) z]
  apply le_trans (norm_sum_le_of_zmod_lem_4 (matrixZmodDef_8 a A) hk _)
  have hk' : (2 : ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum _
  · exact_mod_cast (summable_one_div_norm_rpow hk').mul_left <| r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k)
  · intro x
    simp_rw [eisSummand, norm_zpow]
    exact_mod_cast
      summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x two_pos
      (verticalStrip_anti_right N hz hn)

noncomputable def subgroupZmodDef [NeZero N] {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := aux_sym_10619 a k
  slash_action_eq' := (aux_sym_10619 a k).slash_action_eq'
  holo' := of_zmod_lem_215 hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ aux_sym_2862 a hk γ

end AuxNs5121

open AuxNs5121 in
theorem aux_lem_12373 : AuxNs5121 := by
  intro p k _ hk a
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨((2 * (Real.pi : ℂ) * Complex.I) ^ k)⁻¹ • subgroupZmodDef hk' a, fun τ => ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  change ∑' x : zmodDef_152 p a, eisSummand k x τ = _
  rw [tsum_subtype (zmodDef_152 p a) (fun v => eisSummand k v τ)]
  refine tsum_congr fun v => ?_
  by_cases aux_sym_6589 : (fun i => (v i : ZMod p)) = a
  · simp [Set.indicator_of_mem (show v ∈ zmodDef_152 p a from aux_sym_6589), aux_sym_6589]
  · simp [Set.indicator_of_notMem (show v ∉ zmodDef_152 p a from aux_sym_6589), aux_sym_6589]

end aux_sym_5167.AuxNs105.aux_sym_66
