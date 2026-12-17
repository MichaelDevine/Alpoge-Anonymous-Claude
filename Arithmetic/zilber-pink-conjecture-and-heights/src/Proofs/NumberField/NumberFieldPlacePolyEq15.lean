import Proofs.Galois.GaloisMvpolyPoly2
import Proofs.NumberField.NumberFieldMatrixDetEq21
import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10278.aux_sym_7733
open Matrix Complex NumberField Module Polynomial aux_sym_6671.L aux_sym_6671.E.AuxNs2752 aux_sym_6671.Z.aux_sym_4567
open W (auxDef_194 auxDef_2239)
variable {D : AuxStruct54}

theorem aux_eq_lem_3831 {X : aux_sym_5046 D.n ℝ} (h : X ∈ aux_decl_138 D.L ℝ) : Xᵀ * aux_sym_9137 D.L D.y₀ = aux_sym_9137 D.L D.y₀ * X := by
  have k : Xᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * X := aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_11030 h]
  have c : Commute X (ad D.L ℝ D.y₀) := aux_sym_3892.1 h _
  have c' : X * aux_sym_2332 D.L D.y₀ = aux_sym_2332 D.L D.y₀ * X := (Commute.one_right X).add_right ((c.pow_right 2).smul_right (2 : ℝ))
  rw [aux_sym_9137, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c']
theorem eq_of_det_complex_lem_4 {Q T : aux_sym_5046 D.n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) {μ : ℂ} (z : (scalar _ μ - T.map ofReal).det = 0) :
    ∃ r : ℝ, μ = r := by
  obtain ⟨P, P', d, e, -, rfl⟩ := aux_lem_15494 h s
  have e1 : scalar _ μ = P.map ofReal * (diagonal fun _ => μ) * P'.map ofReal := by
    rw [scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, aux_eq_lem_5421 e]
  rw [e1, aux_eq_lem_13605, aux_eq_lem_13605, diagonal_map ofReal_zero, ← sub_mul, ← mul_sub, diagonal_sub, det_mul, det_mul, mul_right_comm, ← det_mul, aux_eq_lem_5421 e,
    det_one, one_mul, det_diagonal, Finset.prod_eq_zero_iff] at z
  obtain ⟨i, -, a⟩ := z
  exact ⟨_, sub_eq_zero.1 a⟩
theorem number_field_finrank_iff_lem_2 (s : auxDef_194 D) (b : aux_sym_6058 D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* aux_sym_5046 D.n ℚ),
    1 < finrank ℚ K ∧ ∀ ω, ω ∈ auxDef_2239 D ↔ ∃ x, ρ x = ω := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (aux_decl_138 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (aux_eq_lem_2951 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := aux_sym_9457 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* aux_sym_5046 D.n ℚ), ∀ ω, ω ∈ auxDef_2239 D ↔ ∃ x, ρ x = ω :=
    ⟨aux_decl_138 D.L ℚ, f.toField, (aux_decl_138 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, aux_sym_3892.2 h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact aux_sym_3892.1 x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  refine ⟨K, inferInstance, {}, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩, ρ,
    by_contra fun l => ?_, h⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (aux_sym_4062 (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := eq_of_det_complex_lem_4 (aux_lem_13689 D.mem) (aux_eq_lem_3831 (aux_mem_lem_1184 (aux_sym_3892.2 ((h _).2 ⟨x, rfl⟩)))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · obtain ⟨ω, m, n⟩ := b
    obtain ⟨x, rfl⟩ := (h ω).1 m
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 (le_antisymm (not_lt.1 l) finrank_pos) x
    exact n c (by rw [map_rat_smul, map_one])

theorem aux_lem_24660 {B A' : aux_sym_5046 D.n ℤ} (e : (1 + (3 : ℤ) • B) * A' = 1) (r : aux_sym_10665.aux_sym_4497 D ((1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ))) :
    ∃ γ ∈ D.aux_sym_5807 3, γ.1 = 1 + (3 : ℤ) • B := by
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨_, A', e, mul_eq_one_comm.1 e⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm (Set.image_subset_iff.2 r.2)
    fun x hx => ⟨_, (aux_sym_10665.P.aux_lem_2217 r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (mul_nonsing_inv _ r.1.1)).trans
      (one_mulVec x))⟩⟩, fun i j => ?_⟩, rfl⟩
  · rw [map_mul, map_mul, ← aux_sym_10665.Y.aux_eq_lem_15097, ← aux_sym_10665.Y.aux_eq_lem_15097]
    exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))
  · simp only [add_sub_cancel_left]
    exact Dvd.intro _ rfl

end aux_sym_6671.aux_sym_10278.aux_sym_7733
