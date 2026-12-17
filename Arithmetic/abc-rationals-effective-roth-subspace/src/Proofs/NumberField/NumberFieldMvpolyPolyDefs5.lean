import Proofs.Computability.Computable132

noncomputable section

namespace aux_sym_4781.AuxNs6255.NumberFieldMvpolyNs

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure MvpolyPolyCoeffStruct (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def auxDef_127 (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def mvpolyCoeffSumDef_8 (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def mvpolyDef_101 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * mvpolyCoeffSumDef_8 0 G + C (MvPolynomial.C β) * mvpolyCoeffSumDef_8 1 G +
    C lm * derivative G

structure MvpolyAlgHomStruct (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : MvpolyPolyCoeffStruct a N G
  lam : lm.IsHomogeneous (a - 1)
  aux_sym_4779 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ auxDef_127 G (derivative G) →
    h ∣ auxDef_127 G (mvpolyDef_101 G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def aux_decl_726 (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, aux_sym_4157.ht (P.coeff m)

noncomputable def aux_decl_491 (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, aux_decl_726 (G.coeff i)

end

section

def auxDef_7569 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    MvpolyAlgHomStruct a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    aux_sym_4157.ht t ≤ A * (1 + aux_decl_491 G + aux_sym_4157.ht α + aux_sym_4157.ht β + aux_decl_726 lm +
      Real.log |(discr F : ℝ)|)

def AuxNs1607 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, auxDef_7569 a N d A

def computableDef_16 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, auxDef_7569 a N d (A (a, N, d))

theorem aux_sym_3659 {a N d : ℕ} {A : ℝ} (h : aux_sym_5167.D.AuxNs5300 a N d A) : auxDef_7569 a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.aux_sym_4779, hD.R⟩

theorem aux_lem_3024 (h : aux_sym_5167.D.auxDef_3550) : AuxNs1607 :=
  fun a N d ↦ (h a N d).imp fun _ ↦ aux_sym_3659

theorem aux_lem_8109 (h : aux_sym_5167.D.computableDef_102) : computableDef_16 :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ aux_sym_3659 (hc a N d)⟩

end

theorem aux_sym_1300 : AuxNs1607 :=
  aux_lem_3024 aux_sym_3671

theorem aux_lem_30215 : computableDef_16 :=
  aux_lem_8109 aux_lem_8382

end aux_sym_4781.AuxNs6255.NumberFieldMvpolyNs
