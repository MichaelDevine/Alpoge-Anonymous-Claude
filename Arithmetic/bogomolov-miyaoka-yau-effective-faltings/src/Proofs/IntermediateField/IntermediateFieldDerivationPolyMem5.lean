module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq3
public import Proofs.IntermediateField.IntermediateFieldPolyRingHom4

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K] {σ : AuxNs38} {ξ υ : K}
  {x : σ.AuxInd2 → k}

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem mem_of_poly_lem_9 (u v : K) (q : k[X][Y]) : aevalAeval u v q ∈ adjoin k {u, v} := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) n)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m a =>
      rw [aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (subset_adjoin _ _ (by simp)) m)

namespace AuxNs38

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_lem_19049 (c : σ.Γ) (j : Fin 3) :
    σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c j =
      aevalAeval ξ υ (polyDef_198 x (σ.s c j)) /
        aevalAeval ξ υ (derivative (polyDef_45 x)) ^ (4 * σ.auxDef_1669) :=
  rfl

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_lem_26230 (hy : aevalAeval ξ υ (derivative (polyDef_45 x)) ≠ 0) (c : σ.Γ) :
    σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c =
      aevalAeval ξ υ (polyDef_198 x (σ.s c 1)) / aevalAeval ξ υ (polyDef_198 x (σ.s c 0)) := by
  rw [aux_sym_10431, auxDef_2065, aux_lem_19049, aux_lem_19049, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_lem_26368 (hy : aevalAeval ξ υ (derivative (polyDef_45 x)) ≠ 0) (c : σ.Γ) :
    σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c =
      aevalAeval ξ υ (polyDef_198 x (σ.s c 2)) / aevalAeval ξ υ (polyDef_198 x (σ.s c 0)) := by
  rw [aux_sym_2797, auxDef_13601, aux_lem_19049, aux_lem_19049, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem Core.aux_ne_zero_lem_941 (h : Core x) (hc : AuxNs2547 ξ υ (polyDef_45 x)) (c : σ.Γ) :
    aevalAeval ξ υ (polyDef_198 x (σ.s c 0)) ≠ 0 ∧
      aevalAeval ξ υ (σ.polyDef_147 (aux_sym_4716 x) (polyDef_198 x) c) ≠ 0 := by
  rw [← mul_ne_zero_iff, ← map_mul, Ne, hc.aux_iff_lem_739]
  intro hdvd
  have h1 := AuxNs4957.aux_eq_zero_lem_32 (poly_lem_7 x σ.aux_decl_918) (h.nonzero c) (c := fun _ => 1)
    (by simpa using hdvd)
  exact one_ne_zero (congrFun h1 ())

private theorem Core.aux_lem_28806 (h : Core x) (hk : AuxNs2901 k σ.auxDef_1669)
    (hc : AuxNs2547 ξ υ (polyDef_45 x)) (hsep : auxDef_12956 k ξ)
    (hy : aevalAeval ξ υ (derivative (polyDef_45 x)) ≠ 0) (c : σ.Γ) :
    AuxNs2547 (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
        (aux_sym_4716 x c) ∧ auxDef_12956 k (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) := by
  set u := σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c with h_step_24134
  set v := σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c with h_step_50439
  obtain ⟨hd, hp⟩ := h.aux_ne_zero_lem_941 hc c
  have hu : u * aevalAeval ξ υ (polyDef_198 x (σ.s c 0)) = aevalAeval ξ υ (polyDef_198 x (σ.s c 1)) := by
    rw [h_step_24134, aux_lem_26230 hy, div_mul_cancel₀ _ hd]
  have aux_sym_6589 : v * aevalAeval ξ υ (polyDef_198 x (σ.s c 0)) = aevalAeval ξ υ (polyDef_198 x (σ.s c 2)) := by
    rw [h_step_50439, aux_lem_26368 hy, div_mul_cancel₀ _ hd]
  obtain ⟨h0, -, -, κ, hκ, hN⟩ := h.aux_eq_zero_lem_1144 hc.aeval_eq_zero hu aux_sym_6589 hd.isUnit hp.isUnit
  obtain ⟨κ', hκ', hT⟩ := poly_eq_lem_161 (G := aux_sym_4716 x) (N := polyDef_198 x) hc.aeval_eq_zero hu aux_sym_6589
    hd.isUnit hp.isUnit
  have hW : aevalAeval ξ υ (σ.polyDef_168 (aux_sym_4716 x) (polyDef_198 x) c) ≠ 0 := by
    intro hw
    have h_step_18868 : κ' = 0 := by
      rw [hw, zero_mul, mul_zero] at hκ'
      exact (mul_eq_zero.1 hκ').resolve_right (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hp))
    refine hd ?_
    rw [hT _ _ _ (aux_lem_11053 x c _) (h.transition c (σ.s c 0)), h_step_18868,
      zero_pow (σ.aux_sym_1698 _).ne', mul_zero]
  set δ := aux_sym_1376 k ξ
  have h1 := eq_of_derivation_poly_lem_8 δ hc.aeval_eq_zero (polyDef_198 x (σ.s c 1))
  have h_step_51736 := eq_of_derivation_poly_lem_8 δ hc.aeval_eq_zero (polyDef_198 x (σ.s c 0))
  rw [aux_eq_lem_14274 hsep, mul_one] at h1 h_step_51736
  have hl := congrArg δ hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have h_step_29740 : aevalAeval ξ υ (σ.polyDef_168 (aux_sym_4716 x) (polyDef_198 x) c) =
      aevalAeval ξ υ (derivative (polyDef_45 x)) * (aevalAeval ξ υ (polyDef_198 x (σ.s c 0)) ^ 2 * δ u) := by
    simp only [polyDef_168, aux_decl_533, map_sub, map_mul]
    rw [h1, h_step_51736]
    linear_combination (aevalAeval ξ υ (polyDef_198 x (σ.s c 0)) * aevalAeval ξ υ (derivative (polyDef_45 x))) *
      hl.symm + (aevalAeval ξ υ (derivative (polyDef_45 x)) * δ (aevalAeval ξ υ (polyDef_198 x (σ.s c 0)))) * hu
  have hδ : δ u ≠ 0 := fun h' => hW (by rw [h_step_29740, h', mul_zero, mul_zero])
  have aux_sym_10045 : auxDef_12956 k u := (aux_iff_lem_1412 hsep).2 hδ
  have h_step_28292 : ∀ j : Fin 3, aevalAeval ξ υ (polyDef_198 x (σ.s σ.aux_decl_918 j)) /
      aevalAeval ξ υ (polyDef_198 x (σ.s σ.aux_decl_918 0)) ∈ adjoin k {u, v} := by
    intro j
    rw [hN, hN, σ.aux_sym_8720, σ.aux_sym_8720, mul_div_mul_right _ _ (pow_ne_zero _ hκ.ne_zero)]
    exact div_mem (mem_of_poly_lem_9 u v _) (mem_of_poly_lem_9 u v _)
  have aux_sym_6653 := (h.aux_ne_zero_lem_941 hc σ.aux_decl_918).1
  have hξ : ξ = aevalAeval ξ υ (polyDef_198 x (σ.s σ.aux_decl_918 1)) /
      aevalAeval ξ υ (polyDef_198 x (σ.s σ.aux_decl_918 0)) := by
    have := hc.aux_iff_lem_739.2 h.aux_sym_5966
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ aux_sym_6653]
  have h_step_11329 : υ = aevalAeval ξ υ (polyDef_198 x (σ.s σ.aux_decl_918 2)) /
      aevalAeval ξ υ (polyDef_198 x (σ.s σ.aux_decl_918 0)) := by
    have := hc.aux_iff_lem_739.2 h.aux_sym_10859
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ aux_sym_6653]
  have htop : adjoin k {u, v} = ⊤ := by
    refine top_le_iff.1 (hc.aux_sym_5582 ▸ adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · exact (congrArg (· ∈ adjoin k {u, v}) hξ).mpr (h_step_28292 1)
    · exact (congrArg (· ∈ adjoin k {u, v}) h_step_11329).mpr (h_step_28292 2)
  exact ⟨of_poly_alg_hom_lem_14 aux_sym_10045.1 (poly_lem_7 x c) h0 htop
    (poly_alg_hom_lem_31 (poly_lem_7 x c) (h.irreducible hk c)), aux_sym_10045⟩

theorem Core.aux_lem_30649 (h : Core x) (hk : AuxNs2901 k σ.auxDef_1669) (hc : AuxNs2547 ξ υ (polyDef_45 x)) :
    σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x) := by
  have hn : (finrank k⟮ξ⟯ K : k) ≠ 0 := by
    rw [← hc.natDegree_eq, poly_eq_lem_143]
    exact hk _ (by have := aux_le_lem_2594 σ; omega) le_rfl
  have hsep : auxDef_12956 k ξ := of_finrank_lem_13 hc.transcendental hc.aux_sym_5582 hn
  have hy := hc.aux_iff_lem_940.2 hsep
  have aux_sym_6653 := (h.aux_ne_zero_lem_941 hc σ.aux_decl_918).1
  refine ⟨poly_lem_7 x, poly_eq_lem_143 x, aux_lem_20963 x, fun c => ?_,
    fun c => (h.aux_lem_28806 hk hc hsep hy c).1, fun c => (h.aux_lem_28806 hk hc hsep hy c).2, ?_, ?_⟩
  · rw [aux_lem_19049]
    exact div_ne_zero (h.aux_ne_zero_lem_941 hc c).1 (pow_ne_zero _ hy)
  · have := hc.aux_iff_lem_739.2 h.aux_sym_5966
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [aux_lem_26230 hy, this, mul_div_cancel_right₀ _ aux_sym_6653]
  · have := hc.aux_iff_lem_739.2 h.aux_sym_10859
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [aux_lem_26368 hy, this, mul_div_cancel_right₀ _ aux_sym_6653]

end AuxNs38

end aux_sym_5167.aux_sym_3096
