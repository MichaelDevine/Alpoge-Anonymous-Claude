import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix57
import Proofs.Galois.GaloisMvpolyPoly2
import Proofs.IntermediateField.IntermediateFieldPolyMatrix37
import Proofs.IntermediateField.IntermediateFieldMatrixTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Complex
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985 MatrixStruct4 aux_sym_6058 AuxNs3581)
open LT.A (aux_sym_5908 aux_sym_360)
open LT.M (AuxStruct41)
abbrev aux_sym_6424 := IntermediateField ℚ ℂ

def matrixDef_110 : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (aux_sym_8101 r)), Lie.aux_sym_7490 A → Aᵀ = A → 2 ≤ r → (∀ μ ∈ 𝓜, Lie.auxDef_4564 A μ) →
  (∃ μ ∈ 𝓜, μ ≠ 0) → ∃ (e : Fin r ≃ Fin r) (f : aux_sym_8101 r → aux_sym_8101 r), (∀ μ ∈ 𝓜, Lie.aux_sym_5425 (A.submatrix e e) (μ ∘ e) (f μ)) ∧
    aux_sym_2427 (A.submatrix e e) (f '' 𝓜)

section
variable (D : AuxStruct54) (J : aux_sym_3583 D.n ℝ) (E : aux_sym_6424) {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℂ) (ν : aux_sym_5908 → ι → ℤ)
  (𝔪 : Submodule ℂ (aux_sym_9930 ι)) (ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι)
structure aux_sym_3135 : Prop where
  mem : J ∈ D.X ∧ Lie.aux_sym_3590 E ∧ aux_sym_10453 𝔪 ∧ ∀ p, h p ∈ E ∧ star (h p) = h p ∧ h p ≠ 0
  lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  aux_sym_6188 : ∀ k, matrixDef_318 E (ρ (Pi.single k 1))
  aux_sym_3752 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x, (∀ σ : aux_sym_5908, ρ (σ ∘ x) = 0) → x = 0
  ran : ∀ x, ρ x ∈ 𝔪
  lift : ∀ X ∈ 𝔪, ∃ x, ρ x = X ∧ ∀ σ : aux_sym_5908, aux_sym_360 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0
  aux_sym_4448 : ∀ (σ : aux_sym_5908) x, ρ (ad D.L ℂ (σ.symm ∘ aux_sym_135 J) *ᵥ x) = σ.symm I • (ρ x * aux_sym_92 (ν σ) - aux_sym_92 (ν σ) * ρ x)
variable {D}
def aux_sym_7833 (T : aux_sym_9930 ι) (t : aux_sym_5046 D.n ℚ) : Prop := ∀ x, ρ (aux_sym_9701 t *ᵥ x) * T = T * ρ x
def aux_sym_4629 (K K' : aux_sym_9930 ι) : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι := LinearMap.mulLeft ℂ K' ∘ₗ LinearMap.mulRight ℂ K ∘ₗ ρ
variable {m : ℕ} (β : Matrix ι (Fin m) ℂ) (ϱ : Fin D.n → aux_sym_5046 m ℚ) (ψ a : aux_sym_5046 m ℚ) (z : aux_sym_5046 m ℝ) (n : aux_sym_5908 → ℤ)
def aux_sym_10910 (X : aux_sym_9930 ι) (c : aux_sym_5046 m ℚ) : Prop := β * aux_sym_9701 c = X * β
def aux_sym_4731 (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 m ℝ := (2 : ℝ) • ∑ k, y k • aux_sym_1372 (ϱ k) + z
structure aux_sym_6412 : Prop where
  aux_sym_8374 : aux_sym_3135 D J E h ν 𝔪 ρ ∧ ∀ C, aux_sym_1951 𝔪 C → ∃ c : ℂ, C = c • 1
  fr : ∃ (K : AuxStruct41 E) (γ : Matrix (Fin m) ι ℂ) (α δ : ℂ), matrixDef_318 E β ∧ matrixDef_318 E γ ∧
    (∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0) ∧ ∑ t, (γ * β).map (K.s t) = 1 ∧
    aux_sym_9701 ψ = ∑ t, (βᴴ * diagonal (δ • h) * β).map (K.s t) ∧ aux_sym_10910 β (α • 1) a ∧ α ∈ E ∧ δ ∈ E ∧ star α = -α ∧ star δ = -δ ∧
    (∀ σ τ : aux_sym_5908, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧ ∀ (σ : aux_sym_5908) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
  aux_sym_7793 : ∀ k, aux_sym_10910 β (ρ (Pi.single k 1)) (ϱ k)
  aux_sym_9462 : ∀ σ : aux_sym_5908, (∃ c : ℝ, β.map σ * z.map ofReal = (I * c) • β.map σ) ∧
    β.map σ * (aux_sym_4731 ϱ z J).map ofReal = I • aux_sym_92 (fun p => 2 * n σ + 1 - 2 * ν σ p) * β.map σ
  aux_sym_9261 : ∃ q : ℚ, 0 < q ∧ ∀ x, (aux_sym_4416 ϱ x * aux_sym_4416 ϱ x).trace = q * (x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ x)
end
def auxDef_4789 (P : ∀ (D : AuxStruct54) (_ : aux_sym_3583 D.n ℝ) (_ : aux_sym_6424) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (aux_sym_5908 → ι → ℤ) →
    Submodule ℂ (aux_sym_9930 ι) → (aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι) → Prop) : Prop :=
  ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ, aux_sym_3135 D J E h ν 𝔪 ρ → P D J E h ν 𝔪 ρ
def auxDef_4654 (P : ∀ (D : AuxStruct54) (_ : aux_sym_3583 D.n ℝ) (_ : aux_sym_6424) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (aux_sym_5908 → ι → ℤ) →
    Submodule ℂ (aux_sym_9930 ι) → (aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι) → ∀ {m : ℕ}, Matrix ι (Fin m) ℂ → (Fin D.n → aux_sym_5046 m ℚ) → aux_sym_5046 m ℚ → aux_sym_5046 m ℚ →
      aux_sym_5046 m ℝ → (aux_sym_5908 → ℤ) → Prop) : Prop := ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ m
  (β : Matrix ι (Fin m) ℂ) ϱ ψ a z n, aux_sym_6412 J E h ν 𝔪 ρ β ϱ ψ a z n → P D J E h ν 𝔪 ρ β ϱ ψ a z n

def complexFinsetProdDef : Prop := ∀ (D : AuxStruct54) J E r A (P : Lie.AuxNs2409 D.L J E (r := r) A ⊤) ϖ s col (n : aux_sym_5908 → ℤ), J ∈ D.X → Lie.aux_sym_3590 E → P.aux_sym_142 →
  aux_sym_10804 A ϖ s col → (∀ σ τ : aux_sym_5908, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ m β ϱ ψ a z,
    aux_sym_6412 (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (aux_decl_370 A ϖ s col Finset.univ) ρ β ϱ ψ a z n
def auxDef_3992 : Prop := auxDef_4789 fun D _ E _ _ _ h _ 𝔪 ρ => (∀ X ∈ 𝔪, matrixDef_318 E X → (∃ x, ρ x = X ∧ (∀ k, x k ∈ E) ∧
      ∀ σ : aux_sym_5908, aux_sym_360 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0) ∧ (Xᴴ * diagonal h + diagonal h * X = 0 → ∃ x, ρ (aux_sym_135 (aux_sym_8218 x)) = X)) ∧
  (∀ ω ∈ auxDef_2239 D, ∃ f ∈ E, star f = f ∧ ∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x) ∧
  ∀ f ∈ E, star f = f → ∃ ω ∈ auxDef_2239 D, ∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x
def AuxNs4361 : Prop := auxDef_4789 fun D J E _ _ _ h ν 𝔪 ρ => (∀ K K', aux_decl_474 E h ν 𝔪 K K' → aux_sym_3135 D J E h ν 𝔪 (aux_sym_4629 ρ K K')) ∧
  ∀ (h_step_6904 : Fin 2 → _) (U : Fin 2 → _) K K', (∀ i, AuxNs34 E h ν 𝔪 (h_step_6904 i) (U i)) → aux_decl_474 E h ν 𝔪 K K' → aux_sym_10369 ν 𝔪 U K K' → auxDef_194 D → aux_sym_6058 D → AuxNs3581 D →
    ∃ t, aux_sym_10278.AuxNs200 D J t ∧ aux_sym_7833 ρ (aux_sym_5955 (U 0)) (t 0) ∧ aux_sym_7833 (aux_sym_4629 ρ K K') (aux_sym_5955 (U 1)) (t 1)
def auxDef_6731 : Prop := auxDef_4789 fun D J E _ _ _ h ν 𝔪 ρ => ∀ h_step_6904 U t, AuxNs34 E h ν 𝔪 h_step_6904 U → aux_sym_7833 ρ (aux_sym_5955 U) t → D.AuxNs199 D t → aux_sym_816 t J = J → aux_sym_6058 D →
  ∃ H φ c J', MatrixStruct4 D t H φ c ∧ aux_sym_816 φ J' + c = J ∧ aux_sym_6058 H ∧ AuxNs3581 H ∧ aux_sym_3135 H J' E h ν h_step_6904 (ρ ∘ₗ (aux_sym_9701 φ).mulVecLin)
def auxDef_4768 : Prop := auxDef_4654 fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n =>
  (∀ K K', aux_decl_474 E h ν 𝔪 K K' → aux_sym_6412 J E h ν 𝔪 (aux_sym_4629 ρ K K') (K' * β) ϱ ψ a z n) ∧ (∀ X, matrixDef_318 E X → ∃ c, aux_sym_10910 β X c) ∧
  (∀ i j, ϱ i * ϱ j - ϱ j * ϱ i = ∑ k, (D.L.c i k j : ℚ) • ϱ k ∧ (ϱ i)ᵀ * ψ + ψ * ϱ i = 0 ∧ a * ϱ i = ϱ i * a) ∧
  (ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * aux_sym_1372 ψ + aux_sym_1372 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {aux_sym_1372 a} ∧ ∃ ω ∈ auxDef_2239 D, (∀ i, ∑ k, ω k i • ϱ k = a * a * ϱ i) ∧ auxDef_2239 D ⊆ Algebra.adjoin ℚ {ω}) ∧ a ≠ 0 ∧
  (∀ c : aux_sym_5046 m ℚ, c * a = a * c → (∀ i, c * ϱ i = ϱ i * c) → c ∈ Algebra.adjoin ℚ {a}) ∧
  (aux_sym_1372 ψ * NormedSpace.exp ((Real.pi / 2) • aux_sym_4731 ϱ z J)).PosDef
def traceSumDef : Prop := auxDef_4654 fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n => ∀ h_step_6904 U t e (N N' : ℕ), AuxNs34 E h ν 𝔪 h_step_6904 U → aux_sym_7833 ρ (aux_sym_5955 U) t →
  D.AuxNs199 D t → aux_sym_816 t J = J → aux_sym_10910 β (aux_decl_188 U) e → (∀ C, (∀ X ∈ 𝔪, X * aux_decl_188 U = aux_decl_188 U * X → C * X = X * C) → C * aux_decl_188 U = aux_decl_188 U * C) →
  (∀ σ, ∀ p ∈ U, ν σ p = n σ ∨ ν σ p = n σ + 1) → (∀ X ∈ h_step_6904, (X * X * aux_decl_188 U).trace * N' = (X * X).trace * N) →
  (e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a ∧ ∀ x, t *ᵥ x = x ↔ (∑ k, x k • ϱ k) * e = e * ∑ k, x k • ϱ k) ∧
  (∀ c : aux_sym_5046 m ℚ, c * a = a * c → (∀ x, t *ᵥ x = x → c * ∑ k, x k • ϱ k = (∑ k, x k • ϱ k) * c) → c * e = e * c) ∧
  ∀ y ∈ D.X, aux_sym_816 t y = y → (aux_sym_4731 ϱ z y ^ 2 * aux_sym_1372 e = -aux_sym_1372 e ∧ ∀ v, aux_sym_1372 e *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (aux_sym_1372 ψ * aux_sym_4731 ϱ z y) *ᵥ v) ∧
    ∀ v ∈ D.pp y, aux_sym_816 t v = v → ((∑ k, v k • aux_sym_1372 (ϱ k)) ^ 2 * aux_sym_1372 e).trace * N' = ((∑ k, v k • aux_sym_1372 (ϱ k)) ^ 2).trace * N
def aux_sym_8992 : Prop := auxDef_4654 fun D _ E _ _ _ h ν 𝔪 ρ m β ϱ _ a _ _ => ∀ U K K' (t : Fin 2 → aux_sym_5046 D.n ℚ) (e : Fin 2 → aux_sym_5046 m ℚ),
  aux_decl_474 E h ν 𝔪 K K' → aux_sym_2857 U K' → aux_sym_7833 ρ (aux_sym_5955 (U 0)) (t 0) → aux_sym_7833 (aux_sym_4629 ρ K K') (aux_sym_5955 (U 1)) (t 1) → aux_sym_10910 β (aux_decl_188 (U 0)) (e 0) →
  aux_sym_10910 (K' * β) (aux_decl_188 (U 1)) (e 1) → ((e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree) ∧
  ∃ p ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → aux_sym_5046 D.n ℝ) (A : Fin 2 → aux_sym_5046 m ℝ),
    (∀ i, g i ∈ aux_sym_11009 D ∧ g i * aux_sym_1372 (t i) = aux_sym_1372 (t i) * g i ∧ IsUnit (A i) ∧ A i * aux_sym_1372 a = aux_sym_1372 a * A i ∧
      ∀ j, A i * aux_sym_1372 (ϱ j) = (∑ l, g i l j • aux_sym_1372 (ϱ l)) * A i) →
    (aux_sym_1372 (e 0) * p).rank ≤ (aux_sym_1372 (e 1) * (A 1)⁻¹ * A 0 * aux_sym_1372 (e 0) * p).rank + 2
def auxDef_6783 : Prop := auxDef_4654 fun D J E _ _ _ h ν _ ρ _ β ϱ ψ a _ _ => ∀ (H H' : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' aux_sym_2506 h_step_6904 h_step_21934 U U' e, aux_sym_3135 H J' E h ν h_step_6904 (ρ ∘ₗ (aux_sym_9701 φ).mulVecLin) →
  aux_sym_3135 H' aux_sym_2506 E h ν h_step_21934 (ρ ∘ₗ (aux_sym_9701 φ').mulVecLin) → aux_sym_3254 h ν h_step_6904 h_step_21934 U U' → aux_sym_10910 β (aux_decl_188 U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ AuxNs4985 ϱ a φ, b * aux_sym_9701 e' = aux_sym_9701 e' * b) ∧ aux_sym_10278.AuxNs882 ϱ ψ a J φ' e'
def traceNormExpDef : Prop := ∀ D, auxDef_194 D → aux_sym_6058 D → AuxNs3581 D → ∃ y t m ϱ ψ a z e, aux_sym_10278.AuxStruct249 (D := D) (m := m) ϱ ψ a y z t e ∧
  (aux_sym_1372 ψ * NormedSpace.exp ((Real.pi / 2) • aux_sym_4731 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, aux_sym_816 (t i) y = y →
    ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v → ((∑ k, v k • aux_sym_1372 (ϱ k)) ^ 2 * aux_sym_1372 (e i)).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)
def auxDef_9752 : Prop := Lie.auxDef_899 → matrixDef_110 → aux_sym_3085 → auxDef_11884 → auxDef_8735 → complexFinsetProdDef → AuxNs4361 → auxDef_6731 → auxDef_4768 → traceSumDef → aux_sym_8992 → auxDef_6783 → traceNormExpDef
theorem aux_decl_55 (h : traceNormExpDef) : aux_sym_10278.auxDef_5371 := fun D a b c =>
  let ⟨y, t, m, ϱ, ψ, a, z, e, d, _⟩ := h D a b c
  ⟨y, t, m, ϱ, ψ, a, z, e, d⟩

end aux_sym_6671.aux_sym_5183
