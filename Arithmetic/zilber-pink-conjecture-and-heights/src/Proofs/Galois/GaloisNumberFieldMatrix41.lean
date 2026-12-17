import Proofs.Matrix.MatrixFinrankSubmodule41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex NumberField aux_sym_6671.aux_sym_2639
open aux_sym_7836 (AuxNs5604 aux_sym_3395)
open E (AuxStruct297 aux_sym_3254 aux_sym_274)
open aux_sym_6671.Lie (AuxNs120 aux_sym_1028)

def primeCoprimeDef_9 : Prop := ∀ (D : AuxStruct54) (l M : ℕ), l.Prime → 3 ≤ M → M.Coprime l → ∀ α ∈ aux_sym_3254 D l M, ∀ ω ∈ W.auxDef_2239 D, α * ω = ω * α
def numberFieldSubmoduleRingHomDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (ω : F →+* aux_sym_5046 m ℚ) (l : ℕ) [Fact l.Prime] (ε : aux_sym_5046 m ℚ_[l]),
  (∀ b : 𝓞 F, ∃ A, ω b = aux_sym_3395 A) → ε ∈ Submodule.span ℚ_[l] (aux_sym_274 '' Set.range ω) → ε * ε = ε → aux_sym_8252 1 ε
def auxDef_9143 : Prop := ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (h Z : aux_sym_3583 n ℚ_[l]) (𝔰 : aux_sym_6650 n ℚ_[l]) (T lam : aux_sym_5046 n ℚ_[l]) (e : ℕ), 0 < e →
  aux_decl_371 L h = ⊤ → (∀ i, ∀ v ∈ wt L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v) → AuxNs120 L T → (∀ a ∈ insert h (𝔰 : Set _), T *ᵥ a = a) →
  Z ∈ 𝔰 → IsNilpotent (ad L ℚ_[l] Z) → ∃ C : ℝ, ∀ ϑ, aux_sym_5717 L ϑ → (∀ g ∈ ({ϑ, ϑ⁻¹} : Set _), g ∈ Algebra.adjoin ℚ_[l]
    (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ aux_sym_9307 L 𝔰 ⊔ ⨆ i > 0, wt L h i))) → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ l ^ B →
    let g := IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ
    aux_sym_8252 C (g * T * g⁻¹)
def submoduleFinsetDef_3 : Prop := auxDef_959 fun {n} L K _ I => ∃ h ∈ I, aux_decl_371 L h = ⊤ ∧ ∃ s : Finset (aux_sym_3583 n K), (∀ a ∈ s, a ∈ I ∧ aux_decl_371 L a = ⊤ ∧
  ∀ b, aux_sym_1028 L K h b = 0 → aux_sym_1028 L K a b = 0) ∧ ∀ b ∈ I, aux_sym_1028 L K h b = 0 → b ∈ Submodule.span K (s : Set _)
def auxDef_2099 : Prop := auxDef_959 fun {n} L K _ I => ∀ (A : aux_sym_5046 n K), ∀ x ∈ I, (minpoly K A).Separable → ad L K x ∈ Algebra.adjoin K {A} →
  ¬ I ≤ aux_decl_371 L x → ∃ T ∈ Algebra.adjoin K {ad L K x}, AuxNs120 L T ∧ IsOfFinOrder T ∧ (∀ v ∈ aux_decl_371 L x, T *ᵥ v = v) ∧
    ∀ 𝔫, Lie.Sub L 𝔫 → (∀ v, T *ᵥ v - v ∈ 𝔫) → I ≤ 𝔫
def auxDef_12483 : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Finset (auxDef_8242 l)), (∀ τ : auxDef_8242 l ≃+* ℂ, ∀ c ∈ s, star (τ c) = τ c) →
  ∃ (L : AuxStruct297) (_ : NumberField L) (_ : IsTotallyReal L) (_ : IsGalois ℚ L) (j : L →+* auxDef_8242 l), ↑s ⊆ Set.range j
def AuxNs2552 : Prop := ∀ n (L : MatrixSumStruct n), ∀ x ∈ aux_sym_8060 L, ∀ s : aux_sym_5046 n ℂ, sᵀ * aux_sym_9261 L ℂ * s = aux_sym_9261 L ℂ → Commute s (ad L ℂ (aux_sym_135 x)) →
  Commute s (s.map star) → IsOfFinOrder s → s.map star = s
def complexDef_568 : Prop := ∀ (L : AuxStruct297) (σ : ℂ ≃+* ℂ) (r : ℕ), FiniteDimensional ℚ L → 0 < r →
  ∃ (p : ℕ) (v : AuxNs5604 p), AuxNs2424.aux_sym_7783 v ∧ ¬ p ∣ r ∧ ∀ a ∈ L, v.σ a = σ a
def auxDef_12552 : Prop := E.aux_sym_8136 → AuxNs2424.auxDef_6416 → complexDef_568
def auxDef_8059 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) k y (M : ℕ), C.AuxStruct101 k y → 0 < M → ∃ k' : AuxStruct297, k ≤ k' ∧ C.AuxStruct101 k' y ∧
  ∀ u, E.AuxNs181 C k' y u → aux_sym_2711 M (u M) 1
def auxDef_11148 : Prop := ∀ (D : AuxStruct54) U y, D.aux_sym_5787 U y → E.aux_sym_2561 D U → ∃ V x 𝔱, D.aux_sym_7570 V y ∧ (∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U) ∧
  x ∈ D.aux_sym_179 V y ∧ D.aux_sym_7570 𝔱 x ∧ D.aux_sym_5619 𝔱 = 𝔱 ∧ 𝔱 ≤ V
end aux_sym_6671.E7
