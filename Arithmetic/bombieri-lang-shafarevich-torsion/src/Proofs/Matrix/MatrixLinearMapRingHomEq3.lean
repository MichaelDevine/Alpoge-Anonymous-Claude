import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.NumberField.NumberFieldMod18
import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.NumberField.NumberFieldMatrixComplex2
import Proofs.NumberField.NumberFieldMatrixDetNeZero
import Proofs.Matrix.MatrixDetRingHom3
import Proofs.Matrix.MatrixRingHomComplexEq2

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K F M M' : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ AuxStruct232 A e}
  {j' : V (Fin g') →+ AuxStruct232 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {π' : aux_sym_9092 (Fin g') →+ AuxNs372.AuxStruct92 B}

theorem aux_sym_3305.aux_sym_378 (h : aux_sym_3305 A X π) (h' : aux_sym_3305 B Y π') {φ : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 B} (k : AuxNs6412 φ) :
    ∃ ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g'), matrixComplexDef_58 X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.aux_sym_5420
  obtain ⟨j', ⟨rfl, h_step_24422, ⟨k', -⟩, U', t', u', N', hu', aux_sym_3759, hj'⟩, hπ'⟩ := h'.aux_sym_5420
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, aux_sym_5952⟩ := aux_sym_4831.matrix_ring_hom_eq_lem_3 k ⟨U, t, fun σ => aux_lem_2354 _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => aux_lem_2354 _ _ _ _ _ σ _ hu'⟩
  replace aux_sym_5952 := aux_sym_5952 e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := h_step_24422.aux_lem_29120
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ aux_sym_5201 X.Ω (aux_sym_152 a))) = aux_sym_3628.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit aux_sym_3759), Matrix.one_mul, ← mulVec_mulVec, ← aux_sym_5952, ← hj, ← hπ]
    exact aux_sym_6736.aux_eq_lem_62 k rfl rfl _
  choose f hf using fun a => show ∃ b, aux_sym_152 b = P.symm (T *ᵥ aux_sym_5201 X.Ω (aux_sym_152 a)) by
    obtain ⟨n, n0, hn⟩ := AuxNs4764.aux_lem_29426 a
    refine aux_eq_lem_1763 (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => AuxNs4764.aux_injective_lem_41 ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => injective_of_ring_hom_lem_3 B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.aux_lem_29120
    simp only [aux_eq_lem_12072, hf, ← hP₀, map_add, mulVec_add]
  · change aux_sym_5201 _ (aux_sym_152 (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = aux_sym_3628.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem aux_lem_2098 {φ : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 B} (k : AuxNs6412 φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := aux_lem_22947 K A
  obtain ⟨b⟩ := aux_lem_22947 F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K aux_sym_4014))
  obtain ⟨v, aux_sym_6589⟩ := b.exp (e.comp (algebraMap F aux_sym_4014))
  obtain ⟨J, aux_sym_5952⟩ := aux_sym_4831.matrix_ring_hom_eq_lem_3 k a b
  replace aux_sym_5952 := aux_sym_5952 e _ _ rfl rfl u v hu aux_sym_6589
  have d := (aux_lem_14224 _ _ _ _ _ _ aux_sym_6589).1
  have l := aux_sym_4831.aux_lem_11381 (aux_lem_14224 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := eq_of_ring_hom_alg_hom_lem_50 (aux_lem_16877 aux_sym_1701.aux_sym_199) rfl m₀.ne' q
      rw [mulVecLin_apply, ← aux_sym_5952, ← hP, aux_sym_6736.aux_eq_lem_62, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, injective_of_ring_hom_lem_3 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => injective_of_ring_hom_lem_3 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (aux_sym_3628.map A e rfl P)
  rw [← aux_sym_6736.aux_eq_lem_62 k rfl rfl, ← hx, aux_sym_5952, ← mulVecLin_apply, l]
  simp

end aux_sym_4240.aux_sym_7528

end
