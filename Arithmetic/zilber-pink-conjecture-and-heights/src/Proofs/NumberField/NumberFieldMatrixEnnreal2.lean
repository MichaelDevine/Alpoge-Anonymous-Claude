import Proofs.NumberField.NumberFieldLogEnnreal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_3878 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (s : A.F) (j : ℕ), 2 ≤ k → E.aux_sym_10349 (s, 1) →
    E.aux_decl_973 (j + 1) ≤ (aux_sym_10033.aux_sym_3244 fun i : Fin (j + 1) =>
      (E.aux_sym_347 (s, 1)).step ((E.aux_sym_5734 : ℝ) - j - (i : ℕ) * k)).map (aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1))

def AuxNs3947 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) (s u : A.AuxStruct4) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.aux_sym_10349 (0, 1) → E.aux_sym_10349 ((s : A.F), 1) →
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j)))
      (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 ((s : A.F), 1)).step ((E.aux_sym_5734 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.aux_sym_68 ℓ).T.o) ≤
      A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
