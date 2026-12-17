module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

public section

namespace AuxNs3019.AuxNs4487

open Polynomial IntermediateField Module Matrix
open AuxNs3019.AuxNs6255

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)

private lemma aux_lem_25276 (l : Fin (𝓑.m + 1)) :
    IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l) := by
  refine isIntegral_of_smul_mem_submodule
    (Submodule.span (Algebra.adjoin k {𝓑.t}) (Set.range 𝓑.ω)) ?_
    (Submodule.fg_span (Set.finite_range _)) (𝓑.ω l) fun n hn => ?_
  · rw [ne_eq, Submodule.span_eq_bot]
    exact fun h => one_ne_zero (h 1 ⟨0, 𝓑.fld_2087⟩)
  induction hn using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [smul_eq_mul, 𝓑.mul_eq]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hc : aeval 𝓑.t (𝓑.table l a b) ∈ Algebra.adjoin k {𝓑.t} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    exact Submodule.smul_mem _ (⟨_, hc⟩ : Algebra.adjoin k {𝓑.t})
      (Submodule.subset_span ⟨b, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

private lemma alg_hom_aeval_eq_of_poly_lem_6 (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private noncomputable def polyMatrixDef_2 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  Matrix.of fun l l' => C ((𝓑.m : k) + 1) * 𝓑.table l l' 0

private lemma trace_aeval_lem (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') =
      aeval (AdjoinSimple.gen k 𝓑.t) (polyMatrixDef_2 𝓑 l l') := by
  have := Module.Free.of_basis 𝓑.ω
  have := Module.Finite.of_basis 𝓑.ω
  have h_step_12338 : ∀ a, aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a =
      aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l l' a) • 𝓑.ω a := fun a => by
    rw [Algebra.smul_def, alg_hom_aeval_eq_of_poly_lem_6]
  simp_rw [𝓑.mul_eq, h_step_12338, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single 0 (fun a _ ha => by rw [𝓑.aux_sym_4869 a ha, mul_zero])
    (by simp), 𝓑.fld_2087, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
    finrank_eq_card_basis 𝓑.ω]
  simp [polyMatrixDef_2, mul_comm]

private lemma matrix_aeval_eq_lem_2 :
    (polyMatrixDef_2 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) *
      (Matrix.of fun i j => 𝓑.ω.repr (𝓑.dual j) i : Matrix (Fin (𝓑.m + 1)) _ k⟮𝓑.t⟯) = 1 := by
  refine Matrix.ext fun l j => ?_
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.aux_sym_1202 l j]
  conv_rhs => rw [← 𝓑.ω.sum_repr (𝓑.dual j)]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, trace_aeval_lem, smul_eq_mul, mul_comm]
  rfl

private lemma poly_det_le_lem :
    (polyMatrixDef_2 𝓑).det.natDegree ≤ 2 * ∑ l, 𝓑.d l := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (polyMatrixDef_2 𝓑 (σ i) i).natDegree ≤ ∑ i, (𝓑.d (σ i) + 𝓑.d i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [polyMatrixDef_2, Matrix.of_apply]
        refine natDegree_C_mul_le _ _ |>.trans ?_
        by_cases h : 𝓑.table (σ i) i 0 = 0
        · simp [h]
        · have := 𝓑.poly_fld_10 (σ i) i 0 h
          rw [𝓑.d_zero] at this
          omega
    _ = 2 * ∑ l, 𝓑.d l := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp σ 𝓑.d, two_mul]

theorem aux_lem_31259 : auxDef_6565 := by
  intro k K _ _ _ 𝓑
  refine ⟨aux_lem_25276 𝓑, (polyMatrixDef_2 𝓑).det, ?_, poly_det_le_lem 𝓑, fun s hs => ?_⟩
  · intro h
    have aux_sym_5060 := RingHom.map_det (aeval (AdjoinSimple.gen k 𝓑.t)).toRingHom (polyMatrixDef_2 𝓑)
    rw [h, map_zero, RingHom.mapMatrix_apply] at aux_sym_5060
    exact Matrix.det_ne_zero_of_right_inverse (matrix_aeval_eq_lem_2 𝓑) aux_sym_5060.symm
  have hp : ∀ l, ∃ q : k[X], aeval 𝓑.t q = (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) :=
    fun l => by simpa [Algebra.adjoin_singleton_eq_range_aeval] using hs l
  choose p hp using hp
  have hp' : ∀ l, aeval (AdjoinSimple.gen k 𝓑.t) (p l) = Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) :=
    fun l => (algebraMap k⟮𝓑.t⟯ K).injective (by rw [alg_hom_aeval_eq_of_poly_lem_6, hp]; rfl)
  have h_step_16401 : (polyMatrixDef_2 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) *ᵥ ⇑(𝓑.ω.repr s) =
      fun l => aeval (AdjoinSimple.gen k 𝓑.t) (p l) := by
    funext l
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hp', mul_comm s]
    conv_rhs => rw [← 𝓑.ω.sum_repr s]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, map_smul, trace_aeval_lem, smul_eq_mul, mul_comm]
  have aux_sym_6395 := RingHom.map_det (aeval (AdjoinSimple.gen k 𝓑.t)).toRingHom (polyMatrixDef_2 𝓑)
  have hadj := RingHom.map_adjugate (aeval (AdjoinSimple.gen k 𝓑.t)).toRingHom (polyMatrixDef_2 𝓑)
  simp only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at aux_sym_6395 hadj
  have key : aeval (AdjoinSimple.gen k 𝓑.t) (polyMatrixDef_2 𝓑).det • ⇑(𝓑.ω.repr s) =
      fun l => aeval (AdjoinSimple.gen k 𝓑.t) (((polyMatrixDef_2 𝓑).adjugate *ᵥ p) l) := by
    rw [aux_sym_6395, ← Matrix.one_mulVec (⇑(𝓑.ω.repr s)), ← Matrix.smul_mulVec,
      ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, h_step_16401, ← hadj]
    funext l
    simp [Matrix.mulVec, dotProduct, map_sum]
  refine ⟨(polyMatrixDef_2 𝓑).adjugate *ᵥ p, ?_⟩
  conv_lhs => rw [← 𝓑.ω.sum_repr s]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← alg_hom_aeval_eq_of_poly_lem_6 𝓑 (polyMatrixDef_2 𝓑).det,
    ← alg_hom_aeval_eq_of_poly_lem_6 𝓑 (((polyMatrixDef_2 𝓑).adjugate *ᵥ p) l), ← congrFun key l,
    Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]

end AuxNs3019.AuxNs4487
