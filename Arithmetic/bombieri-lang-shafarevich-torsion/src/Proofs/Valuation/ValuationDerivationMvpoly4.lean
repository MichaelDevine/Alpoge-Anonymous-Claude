module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs2889
open MvPolynomial
open scoped NNReal

def valuationDerivationNnrealDef : Prop := ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] (s : aux_sym_3292) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F), AuxNs1400 → AuxNs3083 s v → AuxNs564 v T → ∃ D : Fin g → Derivation aux_sym_7787 F F,
    (∀ i j, D j (T i) = if i = j then 1 else 0) ∧ (∀ j f, v f ≤ 1 → v (D j f) ≤ 1) ∧
      ∀ j f, v f < 1 → v (D j f) < 1

def valuationMvpolyAlgHomDef : Prop := ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] (s : aux_sym_3292) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (P : MvPolynomial (Fin g) aux_sym_7787), (∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) → (∀ i, v (T i) ≤ 1) →
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) →
  (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) → (∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j) →
  0 < P.totalDegree → v (aeval T P) < 1 →
    ∃ Q : MvPolynomial (Fin g) aux_sym_7787, (∀ m, s.v (Q.coeff m) ≤ 1) ∧ (∃ m, s.v (Q.coeff m) = 1) ∧
      Q.totalDegree < P.totalDegree ∧ v (aeval T Q) < 1

end aux_sym_5167.aux_sym_6953.Dual.AuxNs2889
