import Proofs.NumberField.NumberFieldMvpolyPolyLe19

namespace aux_sym_5167.AuxNs3704
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure AuxNs781 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def aux_sym_81 (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def aux_sym_3308 (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def aux_sym_9992 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * aux_sym_3308 0 G + C (MvPolynomial.C β) * aux_sym_3308 1 G + C lm * derivative G
structure AuxStruct29 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : AuxNs781 a N G
  lam : lm.IsHomogeneous (a - 1)
  aux_sym_4779 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ aux_sym_81 G (derivative G) → h ∣ aux_sym_81 G (aux_sym_9992 G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def mvpolyCoeffSumDef (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, aux_sym_4157.ht (P.coeff m)
noncomputable def coeffSumDef (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, mvpolyCoeffSumDef (G.coeff i)
end
def AuxNs5300 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), AuxStruct29 a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    aux_sym_4157.ht t ≤ A * (1 + coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lm + Real.log |(discr F : ℝ)|)
def auxDef_7997 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, AuxNs5300 a N d A
def computableDef_160 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, AuxNs5300 a N d (A (a, N, d))

theorem aux_lem_4173 {a N d : ℕ} {A : ℝ} (h : aux_sym_5167.D.AuxNs5300 a N d A) : AuxNs5300 a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.aux_sym_4779, hD.R⟩ s t hst

theorem aux_lem_5397 (h : aux_sym_5167.D.auxDef_3550) : auxDef_7997 := fun a N d => (h a N d).imp fun _ => aux_lem_4173

theorem aux_lem_15009 (h : aux_sym_5167.D.computableDef_102) : computableDef_160 := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => aux_lem_4173 (hc a N d)⟩

end aux_sym_5167.AuxNs3704
