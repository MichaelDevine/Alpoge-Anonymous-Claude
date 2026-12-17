import Proofs.MvPolynomial.MvpolyPolyMatrix230
import Proofs.IntermediateField.IntermediateFieldDetComplex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix Complex MvPolynomial
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 Eqv)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs79 aux_sym_1830 AuxNs173)
open aux_sym_10278 (AuxNs363 aux_sym_9701)
open E (AuxStruct297 aux_sym_2561 AuxNs2409 auxDef_6276)
open aux_sym_2902 (AuxNs4273)
variable (S : aux_sym_10109)
def auxDef_11109 : Prop := ∀ D, AuxNs363 D → aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 D) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ y U (B M : ℕ), D.aux_sym_7570 U y → D.AuxNs313 U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → aux_sym_4818 D (D.aux_sym_5807 M) U y ((B + M + 2) ^ c)
def mvpolyFinrankComplexDef_2 : Prop := ∀ D, AuxNs363 D → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.aux_sym_5355 V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  D.aux_sym_5787 V y → D.AuxNs313 V B' → D.Hom D δ → aux_sym_10647 N δ → aux_sym_4818 D (D.aux_sym_5807 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, aux_sym_1830 X (P.coeff μ)) ∧ ∀ x ∈ D.aux_sym_179 V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (aux_sym_816 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (aux_sym_9078.F.aux_sym_138 ((S.C D).θ 3) i₀ x)
      (aux_sym_9078.F.aux_sym_138 ((S.C D).θ 3) i₁ (aux_sym_816 δ x))) (q i)) P = 0
end aux_sym_6671.aux_sym_2639
