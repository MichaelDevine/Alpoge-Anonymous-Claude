import Proofs.MvPolynomial.MvpolyPolyMatrix254
import Proofs.Matrix.MatrixDetRingHom40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial AuxStruct54
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv AuxNs34 aux_sym_3308)
open AuxNs2521 (aux_sym_8606 aux_sym_10453)
open AuxNs2424 (aux_sym_7783)
open Top (aux_sym_6424)
open aux_sym_4504 (AuxNs6081 AuxNs742)

variable (D : AuxStruct54)
def AuxNs163 (𝔱 : aux_sym_5898 D.n) (δ₀ : aux_sym_5046 D.n ℚ) : Prop := AuxNs742 D 𝔱 δ₀ ∧ (∀ a, δ₀ *ᵥ a = a → a ∈ 𝔱) ∧ (minpoly ℚ δ₀).Separable ∧
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
variable {D}
def auxDef_13919 : Prop := ∀ (D : AuxStruct54) 𝔱 x, AuxNs6081 D 𝔱 x → ∃ δ₀, AuxNs163 D 𝔱 δ₀ ∧ (∀ δ, AuxNs742 D 𝔱 δ → ∃ P : ℚ[X], δ = aeval δ₀ P) ∧
  ∃ P : ℂ[X], D.aux_sym_905 x = aeval (AuxNs6498.aux_decl_38 δ₀) P
def detNormAevalDef : Prop := ∀ (D : AuxStruct54), ∀ x ∈ D.X, ∀ δ, (∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) → δ.det ≠ 0 → aux_sym_4062 δ *ᵥ x = x →
  D.AuxNs199 D δ ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ aux_sym_638 δ, ‖b‖ = 1) ∧ ∀ P, polyComplexAevalDef_2 (aux_sym_638 δ) P → D.AuxNs199 D (aeval δ P) ∧
    ∀ a, δ *ᵥ a = a → aeval δ P *ᵥ a = a
def auxDef_5734 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) k y, C.AuxStruct101 k y → ∀ M, 0 < M → (∀ σ u u', C.AuxNs1714 σ y y u → C.AuxNs1714 σ y y u' →
  aux_sym_2711 M (u M) (u' M)) ∧ ∃ E : aux_sym_6424, FiniteDimensional ℚ E ∧ ∀ σ u, aux_sym_34 E σ → C.AuxNs1714 σ y y u → aux_sym_2711 M (u M) 1
def auxDef_1748 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), (∀ k y, C.AuxStruct101 k y → ∃ N, 0 < N ∧ ∀ p (v : AuxNs5604 p), ¬ p ∣ N → One v k → aux_sym_8606 C v y) ∧
  ∀ x, D.aux_sym_3590 x → ∃ k, C.AuxStruct101 k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.AuxNs1714 τ x x u → aux_sym_34 k τ
def polyRingHomFinsetDef : Prop := ∀ (n l : ℕ) (H : aux_sym_7836.AuxNs4060 n l) (μ : Fin l → ℤ) (F : Type) [Field F] (σ : F →+* F) (G c : aux_sym_5046 n F)
  (s : ℤ → Finset F), (∀ i, ∀ a ∈ s i, σ a = a ∧ ∀ j, a ∈ s j → j = i) → aux_sym_4504.AuxNs6441 H μ c → aux_sym_4504.AuxNs4985 σ G G c →
  (∀ i j, H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ → aeval c (∏ a ∈ s (H.wt i ⬝ᵥ μ), (Polynomial.X - Polynomial.C a)) i j = 0) → aux_sym_4504.AuxNs6441 H μ G
section
variable {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_4504.aux_sym_6649 D C p)
def aux_sym_8954 (x : aux_sym_3583 D.n ℝ) (δ₀ : aux_sym_5046 D.n ℚ) : Prop := AuxNs6498.auxDef_8790 e.w C x ∧ (∃ d, d.Coprime p ∧ AuxNs6498.aux_sym_10430 D D d δ₀) ∧ AuxNs6498.aux_sym_79 δ₀ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, AuxNs6498.aux_decl_38 δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • aux_sym_135 x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ aux_sym_638 δ₀, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (b - q) < ε) ∧ ∀ b' ∈ aux_sym_638 δ₀, e.v.ν (b - b') < 1 → wt b = wt b'
def auxDef_8896 (x : aux_sym_3583 D.n ℝ) : Prop := ∀ x' u, C.AuxNs1714 e.v.σ x x' u → ∃ α, (∃ j, AuxNs6498.aux_sym_10430 D D (p ^ j) α) ∧ AuxNs6498.aux_sym_79 α x = x' ∧
  (∀ M, 0 < M → M.Coprime p → Eqv p M α (aux_sym_3395 (u M))) ∧ ∀ d β, Nat.Coprime d p → AuxNs6498.aux_sym_10430 D D d β → AuxNs6498.aux_sym_79 β x' = x →
    ∀ (z : aux_sym_3583 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 → ad D.L ℂ (Complex.I • aux_sym_135 x) *ᵥ z = (k : ℂ) • z → AuxNs6498.aux_decl_38 (β * α) *ᵥ z = a • z →
      e.v.ν a = e.v.ν p ^ k
end
def matrixDetRingHomDef_18 : Prop := aux_sym_4504.primeDef_117 fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def auxDef_11381 : Prop := aux_sym_4504.primeDef_117 fun e _ => ∀ x δ₀, aux_sym_8954 e x δ₀ → auxDef_8896 e x
def auxDef_3699 : Prop := aux_sym_4504.ringHomDef_31 → aux_sym_4504.auxDef_6781 → matrixDetRingHomDef_18
def auxDef_13228 : Prop := F.aux_sym_3085 → F.aux_sym_2246 → aux_sym_2902.aux_sym_67 → detNormAevalDef → polyRingHomFinsetDef → aux_sym_4504.ringHomDef_31 → aux_sym_4504.auxDef_6781 → aux_sym_4504.aux_sym_1345 → aux_sym_4504.auxDef_9725 → aux_sym_4504.aux_sym_10213 → aux_sym_4504.AuxNs2885 → matrixDetRingHomDef_18 → auxDef_11381
def auxDef_6686 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∃ k : aux_sym_6424, FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, AuxNs6081 D 𝔱 x → AuxNs163 D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : AuxNs5604 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) → (S.C D).AuxNs1714 w.σ x x u → ∃ ψ, AuxNs742 D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (aux_sym_3395 (u M))) ∧ ∀ (z : aux_sym_3583 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • aux_sym_135 x) *ᵥ z = (k : ℂ) • z → AuxNs6498.aux_decl_38 ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def auxDef_5382 : Prop := auxDef_10135 → auxDef_13919 → detNormAevalDef → auxDef_1748 → auxDef_11381 → ∀ S, aux_sym_4504.primeComplexDef S → auxDef_6686 S
def auxDef_6340 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.aux_sym_3388 → auxDef_10135 → auxDef_13919 → detNormAevalDef → auxDef_5734 → auxDef_1748 → polyCoprimeComplexDef → ∀ S, auxDef_6686 S → aux_sym_4504.auxDef_3463 S
def auxDef_2602 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.aux_sym_3388 → auxDef_13919 → detNormAevalDef → auxDef_5734 → auxDef_1748 → auxDef_3881 → auxDef_13858 → ∀ S, auxDef_6686 S → aux_sym_4504.auxDef_1261 S
def auxDef_7817 : Prop := detNormAevalDef → polyDetPrimeDef_5 → auxDef_2864 → aux_sym_4504.auxDef_692

variable (C : D.AuxNs171) (l : ℕ) [Fact l.Prime]
def AuxNs6127 (y : aux_sym_3583 D.n ℝ) (σ : aux_sym_5908) (a : aux_sym_5046 D.n ℤ_[l]) : Prop := ∃ u, C.AuxNs1714 σ y y u ∧
  ∀ (j : ℕ) i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i'
variable {l} in
def AuxNs6466 {n : ℕ} {F : Type} [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin n × Fin n) F) (a : aux_sym_5046 n ℤ_[l]) : Prop :=
  MvPolynomial.eval (fun i => algebraMap ℚ_[l] F (a i.1 i.2)) Q = 0
def auxDef_3335 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y → ∃ c, 0 < c ∧
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin D.n × Fin D.n) F) (E : aux_sym_6424) (r : ℕ),
    FiniteDimensional ℚ E → 0 < r → (∀ p (v : AuxNs5604 p) a, ¬ p ∣ r → One v E → AuxNs6127 (S.C D) l y v.σ a → AuxNs6466 Q a) →
    ∀ σ a, aux_sym_34 k σ → AuxNs6127 (S.C D) l y σ a → AuxNs6466 Q (a ^ c)
def auxDef_13749 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.aux_sym_3388 → auxDef_13856 → detNormAevalDef → auxDef_5734 → auxDef_1748 → submonoidPrimeDef_3 → auxDef_786 → ∀ S, AuxNs2424.auxDef_591 S → auxDef_3335 S

end aux_sym_6671.AuxNs5964
