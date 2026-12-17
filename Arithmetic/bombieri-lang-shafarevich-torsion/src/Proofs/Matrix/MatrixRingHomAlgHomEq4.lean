import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.NumberField.NumberFieldMatrixRingHomEq5
import Proofs.Matrix.MatrixComplexEq
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Additive

theorem AuxNs717.aux_sym_378 {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ AuxStruct232 A e} (h : aux_sym_1065 A Ω j)
    {φ : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 A} (hφ : AuxNs372.AuxNs6412 φ) : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a a' P, aux_sym_5201 Ω a' = N *ᵥ aux_sym_5201 Ω a →
      j a = AuxNs372.aux_sym_3628.map A e rfl P → j a' = AuxNs372.aux_sym_3628.map A e rfl (φ P) := by
  obtain ⟨rfl, -, -, U, t, u, N, x, n0, hj⟩ := h
  obtain ⟨T, hT⟩ := AuxNs4304.matrix_complex_eq_lem_2 hφ x x
  refine ⟨N⁻¹ * T * N, fun a a' P ha hP => ?_⟩
  have e1 : N *ᵥ aux_sym_5201 Ω a' = T *ᵥ (N *ᵥ aux_sym_5201 Ω a) := by
    rw [ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit n0), Matrix.one_mul]
  rw [hj, e1, ← hT, ← hj, hP]
  exact AuxNs372.aux_sym_6736.aux_eq_lem_62 hφ rfl rfl P

theorem AuxNs717.eq_of_ring_hom_lem_239 {K : AuxStruct297} (A : AuxNs4256 K) {R R' : Type} [Field R] [Field R'] {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : AuxNs372.aux_sym_3628 A i) (f : A.X ⟶ A.X) : (AuxNs372.aux_sym_3628.map A ψ h P).hom ≫ f = (AuxNs372.aux_sym_3628.map A ψ h (ofMul (P.hom ≫ f))).hom :=
  Category.assoc (AuxNs372.schemeRingHomDef_32 ψ h) P.hom f

theorem AuxNs717.aux_sym_299 {K : AuxStruct297} {A : AuxNs4256 K} (f : A.X ⟶ A.X) (φ : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 A) (h : ∀ P, (φ P).aux_decl_92 = P.aux_decl_92 ≫ f.left) : AuxNs372.AuxNs6412 φ :=
  ⟨pullback.fst _ _ ≫ f.left, ((Category.assoc _ _ _).trans (congrArg _ (Over.w f))).trans pullback.condition,
    fun P s q _ => (h P).trans ((congrArg (· ≫ f.left) q.symm).trans (Category.assoc _ _ _))⟩

theorem aux_sym_951 : aux_sym_3085.matrixComplexDef_176 := by
  intro K _ A m c s f hf
  have add : ∀ P P' : AuxStruct92 A, push f (P + P') = push f P + push f P' := fun P P' => MonObj.mul_comp (M := A.toOver) (N := A.toOver) P.hom P'.hom f
  refine ⟨add, fun γ P => AuxNs717.eq_of_ring_hom_lem_239 (aux_sym_7835 A) (γ.1 : aux_sym_4014 →+* aux_sym_4014) (RingHom.ext fun z => γ.2 z z.2) P f,
    fun P => (AuxNs717.eq_of_ring_hom_lem_239 (aux_sym_7835 A) (i := RingHom.id K) (algebraMap K aux_sym_4014) (RingHom.comp_id _) P f).symm, ?_⟩
  obtain ⟨N, hN⟩ := AuxNs717.aux_sym_378 s.emb.tr (AuxNs717.aux_sym_299 (A := aux_sym_7835 A) f (AddMonoidHom.mk' (push f) add) fun _ => rfl)
  have on : ∀ z, ∃ a, aux_sym_5201 s.X.Ω a = z := fun z => by
    obtain ⟨a, b, h⟩ := AuxNs717.aux_sym_1139 s.X.Ω s.emb.tr.sg.2 z
    exact ⟨(a, b), h⟩
  refine ⟨N, fun z P h => ?_⟩
  obtain ⟨a, rfl⟩ := on z
  obtain ⟨a', h'⟩ := on (N *ᵥ aux_sym_5201 s.X.Ω a)
  rw [← h']
  exact (s.emb.aux_sym_8744.2 a' _).2 (hN a a' P h' ((s.emb.aux_sym_8744.2 a P).1 h))
end aux_sym_3085.P
