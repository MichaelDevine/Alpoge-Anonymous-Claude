import Proofs.NumberField.NumberFieldMvpolyPoly21

noncomputable section
namespace aux_sym_4781.AuxNs1710
open aux_sym_5167 aux_sym_5167.D
open NumberField Polynomial

def numberFieldMvpolyPolyDef_14 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam ∧
        coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam ≤ cS N m * (1 + auxDef_24 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def numberFieldMvpolyEvalDef_5 (aux_sym_3979 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, auxDef_101 N G →
    ∃ (G' : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 1 N G' α β lam ∧
      coeffSumDef G' + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam ≤ aux_sym_3979 N * (1 + mvpolyCoeffSumDef G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        aux_sym_4157.ht (P j / P i) ≤ aux_sym_3979 N * (1 + mvpolyCoeffSumDef G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ aux_sym_4157.ht (P j / P i) ≤
            aux_sym_3979 N * (1 + mvpolyCoeffSumDef G + aux_sym_4157.ht t)

end aux_sym_4781.AuxNs1710
