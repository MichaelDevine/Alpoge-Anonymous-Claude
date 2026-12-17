import Proofs.IntermediateField.IntermediateFieldMatrixDetDefs2
import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.MvPolynomial.MvpolyComplexEval9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7303
open Matrix Complex MvPolynomial
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open aux_sym_6529 (aux_sym_4940 aux_sym_6166)
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9136 aux_sym_9036 toR aux_sym_345 aux_sym_2941 AuxNs1460)

def aux_sym_8900 : Prop := ∀ g, AuxNs1460 fun M => ∀ τ ∈ aux_sym_5808 g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → aux_sym_9078.aux_sym_5591 (aux_sym_9136 M τ) (σ ∘ aux_sym_9136 M τ) → ∀ i j,
    σ (aux_sym_9136 (M * N) τ i / aux_sym_9136 (M * N) τ j) ∈ T
def AuxNs188 {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := W.AuxNs188 X B k a b ∧
  ∀ y ∈ X, ∀ (l : ℂ) (β : ℝ), (∀ i, aux_sym_1830 β (l * b y i)) → aux_sym_1830 (B + k * β) (l ^ k * a y)
section
variable {A κ : Type} (X : Set A)
structure aux_sym_10453 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  aux_sym_4779 : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  aux_sym_8060 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, aux_sym_1830 B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
end
def auxDef_3761 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → aux_sym_10453 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, AuxNs292 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    aux_sym_1830 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ AuxNs188 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
def auxDef_502 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∃ c : ℕ, ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → AuxNs173 B (aux_sym_9078.aux_sym_9136 M τ) →
  AuxNs173 ((B + N + 2) ^ c) (aux_sym_9078.aux_sym_9136 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    AuxNs173 ((B + N + 2) ^ c) (Sum.elim (fun i => aux_sym_9078.aux_sym_9136 M (aux_sym_9078.complexDef_601 α τ) i ^ 2)
      fun i => ((aux_sym_9701 α).toBlocks₂₁ * τ + (aux_sym_9701 α).toBlocks₂₂).det * aux_sym_9078.aux_sym_9136 M τ i ^ 2)
def traceSubmoduleDef : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∃ c : ℕ, ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, ∀ (N : ℕ) (U : Set (aux_sym_9078.AuxNs196 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ aux_sym_9078.aux_sym_822 τ * A.map Int.cast = A.map Int.cast * aux_sym_9078.aux_sym_822 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  aux_sym_9078.aux_sym_822 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → AuxNs173 ((N + 2) ^ c) (aux_sym_9078.aux_sym_9136 M τ)
def auxDef_388 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : aux_sym_3628 g), 0 ≤ B → AuxNs2893 N τ τ' φ →
  aux_sym_9036 τ' * aux_sym_9701 φ = Λ * aux_sym_9036 τ → AuxNs173 B (aux_sym_9136 M τ) →
    AuxNs173 ((B + N + 2) ^ c) (Sum.elim (fun i => aux_sym_9136 M τ i ^ 2) fun i => Λ.det * aux_sym_9136 M τ' i ^ 2)
def submoduleRingHomComplexDef_3 : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : aux_sym_5046 m ℝ) (U : Set (aux_sym_5046 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (aux_sym_9078.matrixDef_73 u)ᵀ * Q = -(Q * aux_sym_9078.matrixDef_73 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, aux_sym_1830 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
section
variable {g : ℕ} (D : AuxStruct54) (τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g)
def aux_sym_9070 (B₀ : aux_sym_2504 D.L D.y₀) (p b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := AuxNs173 B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (aux_decl_190 D)) ℤ // ∀ j, aux_sym_8639 D y (aux_sym_3459 (Sᵀ j)) ≤ T} => 𝒥 y * aux_sym_8905 D B₀ y S ^ p)
  fun S : {S : Matrix (aux_sym_6975 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    aux_sym_6886 (τ y) S ^ b)
variable (M p b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) (Γ : Subgroup (aux_sym_5527 D.n)) (B c : ℕ)
def AuxNs223 : Prop := ∀ γ ∈ Γ, ∀ T y, aux_sym_5458 D T y →
  AuxNs173 ((B + T + 2) ^ c) (Sum.elim (aux_sym_5955 D τ M b 𝒥 (aux_sym_47 γ y)) (D.aux_sym_9256 (aux_sym_364 D γ) y ^ p • aux_sym_5955 D τ M b 𝒥 y))
def AuxNs2654 (l : aux_sym_5046 D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : aux_sym_3583 D.n ℝ → Fin m → ℂ,
  Span D (aux_sym_4831 D (aux_sym_1372 l)) (aux_sym_4509 D Γ l (p * k)) φ ∧ ∀ T y, aux_sym_816 l y = y → aux_sym_5458 D T y →
    AuxNs173 ((B + T + k + 2) ^ c) (Sum.elim (fun i => aux_sym_5955 D τ M b 𝒥 y i ^ k) (φ y))
end
def complexDef_293 : Prop := ∀ p b, auxDef_8334 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, AuxNs564 D.L D.y₀ D.y₀ B₀ → aux_sym_4578 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, aux_sym_816 l y = y → aux_sym_5458 D T y → ∀ T' ≥ (B + T + 2) ^ c, aux_sym_9070 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def auxDef_12252 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  aux_sym_10453 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → mvpolyComplexNhdsDef X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, aux_sym_1830 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def auxDef_8730 : Prop := ∀ g, AuxNs1460 fun M => ∀ q p b c₁, 0 < b → aux_sym_8984 g M b → auxDef_3007 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 → AuxNs5727 D Γ B → AuxNs223 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, aux_sym_10258 D B' (t i) l → AuxNs2654 D τ M p b 𝒥 Γ (B + B') c₁ l k) → AuxNs2654 D τ M p b 𝒥 Γ B c 1 k
def auxDef_6616 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∀ D₀ n q p b c₁, auxDef_194 D₀ → aux_sym_6058 D₀ → 0 < b → 0 < p → aux_sym_8984 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι B B → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 → AuxNs5727 D Γ B → d ≤ B →
    AuxNs163 D 1 τ (fun _ => Γ) D.X d → AuxNs223 D τ M p b 𝒥 Γ B c₁ → AuxNs2654 D τ M p b 𝒥 Γ B c 1 k
section
variable (D : AuxStruct54) (y₀ : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (η : ℝ) (Γ : Subgroup (aux_sym_5527 D.n)) (B T k : ℕ)
def AuxStruct302 (β : ℝ) (F : aux_sym_4940 D) : Prop := (∀ l x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D y₀ t η T l x → AuxNs173 β fun i => F i (l i) x) ∧
  ∀ i l, aux_sym_10258 D B (t i) l → ∃ (m : ℕ) (φ : aux_sym_3583 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (aux_sym_4831 D (aux_sym_1372 l)) (aux_sym_4509 D Γ l k) φ ∧
    ∀ y, aux_sym_816 l y = y → aux_sym_5458 D T y → F i l y ≠ 0 ∧ (AuxNs173 β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, AuxNs173 β ![F i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y), D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * F i l y]
end
def auxDef_1129 : Prop := ∀ η > 0, auxDef_3007 fun c D X y₀ t => ∀ Γ Y B k β F, AuxNs5727 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  AuxStruct302 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (aux_sym_4509 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ aux_sym_6166 D Γ w v ∧ ∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → v y ≠ 0 →
      AuxNs173 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def detDef_6 : Prop := ∀ g, AuxNs1460 fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : AuxStruct54) l l' r r' τ τ' B B₀ 𝒥 h_step_48746 γ φ y, D.n ≤ n → auxDef_194 D →
  |(aux_sym_9261 D.L ℤ).det| ≤ (B : ℕ) → AuxNs564 D.L D.y₀ D.y₀ B₀ → aux_sym_8690 (g := g) D l r τ B q → aux_sym_8690 D l' r' τ' B q → γ ∈ D.aux_sym_5807 3 → aux_sym_816 l y = y →
  aux_sym_816 l' (aux_sym_47 γ y) = aux_sym_47 γ y → aux_sym_5458 D B y → AuxNs2893 B (τ y) (τ' (aux_sym_47 γ y)) φ → 𝒥 y ≠ 0 → h_step_48746 (aux_sym_47 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    aux_sym_9070 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ aux_sym_9070 D τ' B₀ p b h_step_48746 (aux_sym_47 γ y) T ((T + 2) ^ c₁)) →
  AuxNs173 ((B + 2) ^ c) (Sum.elim (aux_sym_5955 D τ' M b h_step_48746 (aux_sym_47 γ y)) (D.aux_sym_9256 (aux_sym_364 D γ) y ^ p • aux_sym_5955 D τ M b 𝒥 y))
def auxDef_12462 : Prop := auxDef_9744 aux_sym_2857 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, AuxStruct302 D y₀ t τ.2 (D.aux_sym_5807 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def linIndepComplexDef_14 : Prop := auxDef_9744 aux_sym_2857 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.AuxStruct153 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ aux_sym_6166 D (D.aux_sym_5807 M) w' v ∧ ∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → v y ≠ 0 → z y ≠ 0 →
      AuxNs173 ((X + M + w + B + 2) ^ c) (z y)

end aux_sym_6671.aux_sym_7303
