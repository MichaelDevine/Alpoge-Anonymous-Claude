import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021
open aux_sym_6671 Matrix Finset
open aux_sym_6671.aux_sym_5183 hiding aux_sym_10453 aux_sym_2857 auxDef_6731 aux_sym_6424
open aux_sym_6671.Top (aux_sym_6424)
open aux_sym_6671.W (aux_sym_816)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701 AuxNs4985)
section
variable (R : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (E : aux_sym_6424) (h : ι → ℂ) (ν : aux_sym_5908 → ι → ℤ) (𝔪 h_step_6904 h_step_21934 : Submodule ℂ (aux_sym_9930 ι))
def aux_sym_9917 : Prop := ∃ (k : ℕ) (B : aux_sym_3535 k) (e : Fin k → aux_sym_9930 ι) (c : Fin k → ℂ) (μ : aux_sym_5908 → Fin k → ℤ), (∀ i, aux_sym_10453 R (e i)) ∧ 2 ≤ k ∧ Bᵀ = B ∧
  B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
  (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ matrixDef_318 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
    (∀ σ, e i * aux_sym_92 (ν σ) - aux_sym_92 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
      (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
  IsLeast {W : Submodule ℂ (aux_sym_9930 ι) | (∀ X ∈ W, AuxStruct23 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_step_6904
def mvpolyMatrixDetDef_28 (U U' : Finset ι) : Prop := aux_sym_3254 h ν h_step_6904 h_step_21934 U U' ∧ ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), (∀ p q, aux_sym_1601 R (Ψ p q)) ∧
  let G := fun g : aux_sym_9930 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
  G 1 = 1 ∧ ∀ g : aux_sym_9930 ι, g * (1 - aux_decl_188 U') = 1 - aux_decl_188 U' → (∀ C, aux_sym_1951 h_step_21934 C → aux_decl_188 U' * C * aux_decl_188 U' * g = g * (aux_decl_188 U' * C * aux_decl_188 U')) →
    g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * aux_decl_188 U' = g * aux_decl_188 U' ∧
      (∀ C, aux_sym_1951 h_step_21934 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (aux_sym_9930 ι), (∀ X ∈ h_step_21934, AuxStruct23 X W) → ∃ G', G' * G g = 1 ∧
        ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
def aux_sym_5292 (D : AuxStruct54) (J : aux_sym_3583 D.n ℝ) (ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι) : Prop :=
  aux_sym_2788 D R ∧ aux_sym_8288 R J ∧ AuxNs367 R E ∧ Fintype.card ι ≤ R ∧ ∀ k, aux_sym_10453 R (ρ (Pi.single k 1))
end
variable (F : Sc)
def auxDef_11346 : Prop := auxDef_13530 fun {r} A 𝓜 _ s E h ν 𝔪 => ∀ R, aux_sym_6058 R → r ≤ R → #s ≤ F R ∧ (∀ p ∈ s, ∀ i, |p i| ≤ F R) ∧
  ∀ I I' β, aux_sym_9729 A 𝓜 I I' β → ∀ i, aux_sym_9917 R E h ν (𝔪 (I' i))
def auxDef_11884 : Prop := auxDef_13530 fun A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, aux_sym_6058 R → #s ≤ R → aux_sym_8288 R h → aux_sym_9729 A 𝓜 I I' β → ∃ K K', aux_sym_10453 (F R) K ∧ aux_sym_10453 (F R) K' ∧
  (∀ I₁, I ⊆ I₁ → aux_decl_474 E h ν (𝔪 I₁) K K') ∧ (∀ C, aux_sym_1951 (𝔪 I) C → C * K = K * C) ∧ aux_sym_10369 ν (𝔪 I) (fun i => aux_sym_10408 s (I' i) (π i)) K K' ∧
  ∀ col, aux_sym_2849 A 𝓜 ϖ s col I' β π → aux_sym_5183.aux_sym_2857 (fun i => aux_sym_10408 s (I' i) (π i)) K'
def auxDef_8735 : Prop := auxDef_13530 fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ R I' π n (g : Fin n → _), aux_sym_6058 R → #s ≤ R → n ≤ R → AuxStruct76 A 𝓜 ϖ s I' π g → auxDef_157 A (univ.image g) →
  ∃ U', mvpolyMatrixDetDef_28 (F R) h ν (𝔪 I') (𝔪 (univ.image g)) (aux_sym_10408 s I' π) U'
def complexFinsetProdDef : Prop := ∀ (D : AuxStruct54) R J E r A (P : Lie.AuxNs2409 D.L J E (r := r) A ⊤) ϖ (s : Finset (aux_sym_8101 r)) col (n : aux_sym_5908 → ℤ), aux_sym_2788 D R → aux_sym_5458 R P → #s ≤ R →
  (∀ p ∈ s, ∀ i, |p i| ≤ (R : ℕ)) → (∀ σ, |n σ| ≤ R) → J ∈ D.X → Lie.aux_sym_3590 E → P.aux_sym_142 → aux_sym_10804 A ϖ s col →
  (∀ σ τ : aux_sym_5908, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ, ∃ m ≤ F R, ∃ β ϱ ψ a z,
    aux_sym_6412 (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (aux_decl_370 A ϖ s col univ) ρ β ϱ ψ a z n ∧ aux_sym_5292 (F R) E D J ρ ∧
      (aux_sym_8288 (F R) fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧ aux_sym_10453 (F R) β ∧ AuxNs4330 (F R) ψ ∧ AuxNs4330 (F R) a ∧ aux_sym_10453 (F R) z
def aux_sym_3376 : Prop := (auxDef_4789 fun D J E _ _ _ _ _ _ ρ => ∀ R U t, aux_sym_5292 R E D J ρ → aux_sym_7833 ρ (aux_sym_5955 U) t → AuxNs4330 (F R) t) ∧
  auxDef_4654 fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ => ∀ R X c, aux_sym_6058 R → Fintype.card ι ≤ R → m ≤ R → aux_sym_10453 R β → aux_sym_10453 R X → aux_sym_10910 β X c → AuxNs4330 (F R) c
def aux_sym_7659 : Prop := auxDef_4789 fun D J E _ _ _ h ν 𝔪 ρ => ∀ R h_step_6904 U t, aux_sym_5292 R E D J ρ → aux_sym_5183.AuxNs34 E h ν 𝔪 h_step_6904 U → aux_sym_9917 R E h ν h_step_6904 → aux_sym_7833 ρ (aux_sym_5955 U) t → D.AuxNs199 D t →
  aux_sym_816 t J = J → aux_sym_10278.aux_sym_6058 D → ∃ H φ c J', AuxNs3941 (F R) D t H φ c ∧ aux_sym_816 φ J' + c = J ∧ aux_sym_10278.aux_sym_6058 H ∧ AuxNs3581 (F R) H ∧
    aux_sym_3135 H J' E h ν h_step_6904 (ρ ∘ₗ (aux_sym_9701 φ).mulVecLin) ∧ aux_sym_5292 (F R) E H J' (ρ ∘ₗ (aux_sym_9701 φ).mulVecLin)
def auxDef_6783 : Prop := auxDef_4654 fun D J E ι _ _ h ν _ ρ m β ϱ ψ a _ _ => ∀ R (H H' : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' aux_sym_2506 h_step_6904 h_step_21934 U U' e, aux_sym_6058 R → Fintype.card ι ≤ R → m ≤ R → aux_sym_10453 R β →
  aux_sym_3135 H J' E h ν h_step_6904 (ρ ∘ₗ (aux_sym_9701 φ).mulVecLin) → aux_sym_3135 H' aux_sym_2506 E h ν h_step_21934 (ρ ∘ₗ (aux_sym_9701 φ').mulVecLin) → mvpolyMatrixDetDef_28 R h ν h_step_6904 h_step_21934 U U' → aux_sym_10910 β (aux_decl_188 U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ AuxNs4985 ϱ a φ, b * aux_sym_9701 e' = aux_sym_9701 e' * b) ∧ AuxNs6530 (F R) ϱ ψ a J φ' e'
def auxDef_9752 : Prop := ∀ F, AuxStruct114 F → aux_sym_8800 F → auxDef_899 F → auxDef_11346 F → auxDef_11884 F → auxDef_8735 F → complexFinsetProdDef F → aux_sym_3376 F → aux_sym_7659 F → auxDef_6783 F → auxDef_5371 (aux_sym_8270 F)
end aux_sym_4729.aux_sym_5021
