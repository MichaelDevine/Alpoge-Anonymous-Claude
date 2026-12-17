import Proofs.NumberField.NumberFieldPolyMatrix37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open W (aux_sym_816 aux_sym_8415 auxDef_194)
def aux_sym_9930 (D : AuxStruct54) (U : aux_sym_5898 D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def submoduleDef_43 : Prop := ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ m ≤ n, ∀ (v : Fin m → Fin m → ℤ) (S : Set (Fin m)) i, (∀ j k, |v j k| ≤ n) →
  v i ∉ Submodule.span ℤ (v '' S) → ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ v i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ v j
def auxDef_3369 : Prop := ∀ n (L : MatrixSumStruct n) T (R : aux_sym_6929.AuxNs2394 L T) (V : Submodule ℂ (aux_sym_3583 n ℂ)), (aux_sym_8060 L).Nonempty → Lie.Sub L V →
  (∀ j, R.z j ∈ V → R.z (R.aux_sym_6568 j) ∈ V) → ∀ i, (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V
def auxDef_7256 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y U (B : ℕ), D.aux_sym_7570 U y → D.AuxNs313 U B → aux_sym_9930 D U →
  ∃ x 𝔱 δ, AuxNs104 D y U 0 ((B + 2) ^ c) x 𝔱 δ ∧ 𝔱 ≤ U
def auxDef_11442 : Prop := ∀ D, auxDef_194 D → ∃ n c : ℕ, ∀ y U (B : ℕ), D.aux_sym_7570 U y → D.AuxNs313 U B → aux_sym_9930 D U →
  ∃ (D₁ : AuxStruct54) (ι : aux_sym_3340 D D₁) (X N s : ℕ) (τ : Fin s → aux_sym_5046 D₁.n ℚ), auxDef_194 D₁ ∧ D₁.n ≤ n ∧ aux_sym_8415 D D₁ ι X X ∧ X + N ≤ (B + 2) ^ c ∧ 0 < N ∧
    (∀ j, D₁.Hom D₁ (τ j) ∧ aux_sym_10647 N (τ j)) ∧ (∀ a, a ∈ U ↔ ∀ j, τ j *ᵥ ι *ᵥ a = ι *ᵥ a) ∧
    ∀ M, 0 < M → 3 ∣ M → ∀ γ ∈ D.aux_sym_5807 M, ∃ β ∈ D₁.aux_sym_5807 M, ι * aux_sym_3395 γ.1 = aux_sym_3395 β.1 * ι
def auxDef_7831 : Prop := submoduleDef_43 → auxDef_3369 → auxDef_7256 → aux_sym_6929.polyComplexDef_4 → aux_sym_6929.auxDef_2625 → aux_sym_6929.numberFieldFinrankComplexDef_4 → aux_sym_6929.auxDef_10730 → aux_sym_6929.coprimeNormDef → auxDef_11442
def complexDef_209 : Prop := ∀ D D₁ (ι : aux_sym_3340 D D₁) N X, auxDef_194 D → auxDef_194 D₁ → aux_sym_8415 D D₁ ι N X → ∃ (e : ℕ) (j : aux_sym_3583 D.n ℝ → ℂ), 0 < e ∧ e ≤ D₁.n ∧
  (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ Γ ≤ D.aux_sym_5807 3, ∀ Γ₁ ≤ D₁.aux_sym_5807 3, (∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * aux_sym_3395 γ.1 = aux_sym_3395 β.1 * ι) → ∀ k, ∀ f ∈ aux_sym_98 D₁ Γ₁ k,
    (fun y => j y ^ k * f (aux_sym_816 ι y)) ∈ aux_sym_98 D Γ (e * k)
def auxDef_12606 (S : aux_sym_10109) : Prop := aux_sym_10278.complexLogFinsetDef_2 S → auxDef_11442 → complexDef_209 → auxDef_8517 → auxDef_3701
end aux_sym_6671.aux_sym_2639
