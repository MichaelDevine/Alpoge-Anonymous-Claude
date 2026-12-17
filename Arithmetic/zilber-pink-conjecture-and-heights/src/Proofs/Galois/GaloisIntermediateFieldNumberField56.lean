import Proofs.Matrix.MatrixFinrankSubmodule41
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix NumberField Module
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10453 AuxNs30 AuxNs2394)
open aux_sym_10278 (aux_sym_9701 AuxNs363)
open aux_sym_6671.Top (auxDef_13952 AuxNs3660)
variable (S : aux_sym_10109)

abbrev aux_sym_5908 := RingAut ℂ
abbrev aux_sym_2949 (k : AuxStruct297) : Subgroup aux_sym_5908 := fixingSubgroup aux_sym_5908 (k : Set ℂ)
def aux_decl_1001 (N : Subgroup aux_sym_5908) : Prop := ∃ k : AuxStruct297, FiniteDimensional ℚ k ∧ aux_sym_2949 k ≤ N
def AuxNs4222 (r : ℕ) (N : Subgroup aux_sym_5908) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) σ, q.Prime → ¬ q ∣ r → O.valuation (q : ℂ) < 1 →
  aux_sym_9078.aux_sym_6091.AuxNs3849 O σ → σ ∈ N
def auxDef_1838 : Prop := ∃ c : ℕ, ∀ (N : Subgroup aux_sym_5908) (τ : aux_sym_5908) (r : ℕ) (𝓑 : Finset ℕ), aux_decl_1001 N → (∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) → 0 < r → AuxNs4222 r N →
  ∃ (p : ℕ) (v : AuxNs5604 p), AuxNs2424.aux_sym_7783 v ∧ ¬ p ∣ r ∧ p ∉ 𝓑 ∧ τ⁻¹ * v.σ ∈ N ∧ (p : ℝ) ≤ (N.index + Real.log r + 𝓑.card + 2) ^ c
def numberFieldFinrankDef_77 : Prop := ∀ (k : AuxStruct297) [NumberField k], (aux_sym_2949 k).index = finrank ℚ k ∧ AuxNs4222 (discr k).natAbs (aux_sym_2949 k)
def auxDef_13979 : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : AuxNs5604 l) (F : AuxStruct297) [NumberField F], ∃ v : aux_sym_360 l, (∃ τ, v.AuxNs399 τ ∧ aux_sym_6929.aux_sym_9214 F τ w.σ) ∧
  (w.σ ∈ aux_sym_2949 F → ¬ (l : ℤ) ∣ discr F → (∀ z ∈ F, z ∈ v.κ.range) ∧ ∀ (m : ℕ) (u : ℂ), ∀ ζ ∈ F, 0 < m → u ^ m = l → ζ ^ m = 1 →
    ∃ τ, v.AuxNs399 τ ∧ τ u = ζ * u)
def auxDef_663 : Prop := ∀ (p : ℕ) (z : ℂ), p.Prime → IsAlgebraic ℚ z → (∀ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l), l ≠ p → v.ν z ≤ 1) →
  ∃ j : ℕ, IsIntegral ℤ ((p : ℂ) ^ j * z)
def auxDef_6585 {n : ℕ} (g : aux_sym_5046 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
def auxDef_146 : Prop := ∀ n, (∀ (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : aux_sym_5046 n ℚ_[l]), aux_sym_8252 (‖(l : ℚ_[l])‖ ^ 2) (g - 1) → auxDef_6585 (g.map i)) ∧
  (∀ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l) (g : aux_sym_5046 n ℂ), aux_sym_8736 v.toVal (v.ν l ^ 2) (g - 1) → auxDef_6585 g) ∧
  ∀ (g : aux_sym_5046 n ℂ) (m : ℕ), IsUnit g → auxDef_6585 g → 0 < m → g ∈ Algebra.adjoin ℂ {g ^ m}
def mvpolyMatrixRingHomDef_6 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
  (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
  (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
  (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
    (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧ ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0

structure AuxNs6127 {D : AuxStruct54} (C : D.AuxNs171) (k : AuxStruct297) (y : aux_sym_3583 D.n ℝ) where
  ϱ : ∀ (l : ℕ) [Fact l.Prime], aux_sym_2949 k →* aux_sym_5046 D.n ℚ_[l]
  ex : ∀ σ : aux_sym_2949 k, ∃ u, C.AuxNs1714 σ.1 y y u
  lim : ∀ (σ : aux_sym_2949 k) u, C.AuxNs1714 σ.1 y y u → ∀ (l : ℕ) [Fact l.Prime], aux_sym_5717 D.L (ϱ l σ) ∧ ∀ N : ℕ, 0 < N →
    aux_sym_8252 ‖(N : ℚ_[l])‖ (ϱ l σ - aux_sym_274 (aux_sym_3395 (u N)))
  aux_sym_10587 : ∀ N : ℕ, 0 < N → ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ ∀ σ ∈ aux_sym_2949 k', ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_2711 N (u N) 1
def auxDef_1862 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) k y, C.AuxStruct101 k y → Nonempty (AuxNs6127 C k y)
def aux_sym_8261 {n l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (ε : aux_sym_5046 n ℂ) (g : aux_sym_5046 n ℚ_[l]) : ℕ := aux_decl_579 (ε * g.map i + (1 - ε))
def aux_sym_299 (D : AuxStruct54) (s : aux_sym_5046 D.n ℂ) : Subalgebra ℂ (aux_sym_5046 D.n ℂ) := Algebra.adjoin ℂ (insert s (aux_sym_9701 '' W.auxDef_2239 D))
def aux_sym_7723 (D : AuxStruct54) (V : aux_sym_5898 D.n) (a : aux_sym_3583 D.n ℂ) : Prop := a ∈ aux_sym_9307 D.L (aux_sym_13 V) ∧ (minpoly ℂ (ad D.L ℂ a)).Separable ∧
  ∀ b ∈ aux_sym_13 V, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ b ∈ aux_sym_299 D (ad D.L ℂ a)
def subalgebraComplexDef_5 {n : ℕ} (v : Val ℂ) (d : ℕ) (𝒜 : Subalgebra ℂ (aux_sym_5046 n ℂ)) : Prop := ∀ π ∈ 𝒜, π * π = π → aux_sym_8736 v 1 ((d : ℂ) • π)
section
variable {D : AuxStruct54} {C : D.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} (R : AuxNs6127 C k y)
def AuxNs6127.aux_sym_10149 (N : ℕ) (σ τ : aux_sym_2949 k) : Prop := ∀ (l : ℕ) [Fact l.Prime], aux_sym_8252 ‖(N : ℚ_[l])‖ (R.ϱ l σ - R.ϱ l τ)
def AuxNs6127.Top (i : ℚ_[3] →+* ℂ) (σ : aux_sym_2949 k) : Prop := R.aux_sym_10149 9 σ 1 ∧ ∀ ε, AuxNs369 D ε → ∀ τ, R.aux_sym_10149 9 τ 1 → aux_sym_8261 i ε (R.ϱ 3 τ) ≤ aux_sym_8261 i ε (R.ϱ 3 σ)
def AuxNs6127.aux_sym_8530 (σ : aux_sym_2949 k) (p d : ℕ) : Prop := 0 < d ∧ ∀ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l) a, l ≠ p → aux_sym_5128 D.L (R.ϱ l σ) a →
  subalgebraComplexDef_5 v.toVal d (aux_sym_299 D (ad D.L ℂ (v.κ ∘ a))) ∧ ∀ U, AuxNs5436 D U y → aux_sym_7723 D (aux_sym_251 D U) (v.κ ∘ a)
end
def auxDef_3310 : Prop := ∀ D D', auxDef_13952 D → auxDef_13952 D' → ∃ c : ℕ, ∀ y y' k η (R : AuxNs6127 (S.C D) k y) (R' : AuxNs6127 (S.C D') k y') i (N r : ℕ) (s : aux_sym_2949 k),
  (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → (S.C D').AuxStruct101 k y' → (S.C D').AuxNs211 k y' η → 0 < N → 0 < r → AuxNs4222 r (aux_sym_2949 k) →
  R.aux_sym_10149 9 s 1 → R'.aux_sym_10149 9 s 1 → ∃ (p : ℕ) (v : AuxNs5604 p) (σ : aux_sym_2949 k), AuxNs2424.aux_sym_7783 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.Top i σ ∧ R'.Top i σ ∧
    R.aux_sym_10149 N σ s ∧ R'.aux_sym_10149 N σ s ∧ (p : ℝ) ≤ (finrank ℚ k + η + N + Real.log r + 2) ^ c

def aux_sym_1633 {n l : ℕ} [Fact l.Prime] (p : ℕ) (w : ℕ → aux_sym_5527 n) (W : aux_sym_5046 n ℚ_[l]) : Prop := ∀ M, AuxNs34 p M → aux_sym_8252 ‖(M : ℚ_[l])‖ (W - aux_sym_274 (aux_sym_3395 (w M).1))
def primeDef_80 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) k y (R : AuxNs6127 C k y) (σ : aux_sym_2949 k) p (v : AuxNs5604 p) r₀ γ c E e x w 𝔱 δ₀ δ, 3 < p →
  C.AuxNs1714 σ.1 y y γ → AuxNs2521.aux_sym_6097 C v r₀ y γ c E e x w 𝔱 δ₀ δ → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ W, aux_sym_1633 p w W ∧ aux_sym_5717 D.L W ∧ aux_sym_9993 D W ∧
    W * aux_sym_274 δ ^ e = R.ϱ l σ ^ (c * e) * W ∧ ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ aux_sym_9275 a = W *ᵥ aux_sym_9275 a
def complexDef_482 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (η : aux_sym_5046 D.n ℚ) (N N' q : ℕ), aux_sym_10576 D.L η → aux_sym_4062 η * ad D.L ℝ x = ad D.L ℝ x * aux_sym_4062 η →
  (∀ ω ∈ W.auxDef_2239 D, η * ω = ω * η) → aux_sym_10647 (N * q) η → 0 < N' → IsIntegral ℤ ((N' : ℚ) • η) → (minpoly ℚ η).Separable ∧ ∃ d, 0 < d ∧ d ≤ (N + N' + 2) ^ c ∧
    ∀ v : Val ℂ, v.ν q = 1 → subalgebraComplexDef_5 v d (aux_sym_299 D (aux_sym_9701 η))
def submoduleComplexFinsetDef_5 : Prop := ∀ D : AuxStruct54, (∀ 𝔱 δ, D.aux_sym_5619 𝔱 = 𝔱 → Lie.AuxNs120 D.L δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ∀ ω ∈ W.auxDef_2239 D, δ * ω = ω * δ) ∧
  ∃ s : Finset (aux_sym_5046 D.n ℂ), (∀ ε, ε ∈ s ↔ AuxNs369 D ε) ∧ ∑ ε ∈ s, ε = 1 ∧ Submodule.span ℂ s = Submodule.span ℂ (aux_sym_9701 '' W.auxDef_2239 D) ∧
    ∀ ε ∈ s, (∀ i j, IsAlgebraic ℚ (ε i j)) ∧ ∀ ε' ∈ s, ε ≠ ε' → ε * ε' = 0
def auxDef_1249 : Prop := ∀ n (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (T : aux_sym_6650 n K), (aux_sym_8060 L).Nonempty →
  (∀ s ∈ T, ∀ s' ∈ T, ad L K s *ᵥ s' = 0) → aux_sym_9307 L T ≤ T → Nonempty (AuxNs2394 L T)
def complexDef_296 : Prop := ∀ (D : AuxStruct54) U y a, D.AuxNs458 (aux_sym_251 D U) y → a ∈ aux_sym_9307 D.L (aux_sym_13 (aux_sym_251 D U)) → (minpoly ℂ (ad D.L ℂ a)).Separable →
  (∀ ε, AuxNs369 D ε → ∀ b ∈ aux_sym_13 (aux_sym_251 D U), aux_decl_579 (ε * ad D.L ℂ (a + b)) ≤ aux_decl_579 (ε * ad D.L ℂ a)) → aux_sym_7723 D (aux_sym_251 D U) a
def auxDef_11148 : Prop := ∀ (D : AuxStruct54) U y, D.AuxNs458 U y → D.AuxNs458 (aux_sym_251 D U) y ∧ D.aux_sym_5619 (aux_sym_251 D U) = D.aux_sym_5619 U ∧ ∀ e, aux_sym_1505 D U e → aux_sym_10453 D.L e ∧
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ a ∈ aux_sym_9307 D.L (aux_sym_13 (aux_sym_251 D U)), ad D.L ℂ a * e = e * ad D.L ℂ a) ∧
  (∀ ω ∈ W.auxDef_2239 D, ∃ z : ℂ, e * aux_sym_9701 ω = z • e) ∧ (aux_sym_13 U).map e.mulVecLin = LinearMap.range e.mulVecLin ∧
  ∀ γ ∈ D.aux_sym_5807 3, (∀ a ∈ aux_sym_251 D U, aux_sym_3395 γ.1 *ᵥ a ∈ aux_sym_251 D U) → aux_sym_9701 (aux_sym_3395 γ.1) * e = e * aux_sym_9701 (aux_sym_3395 γ.1)
def primeDef_152 : Prop := ∀ D U₀, AuxNs3660 D U₀ → ∀ y ∈ aux_sym_4713 U₀, ∀ k η (R : AuxNs6127 (S.C D) k y) i σ, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → R.Top i σ →
  ∀ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l) ε τ, AuxNs369 D ε → R.aux_sym_10149 (l ^ 2) τ 1 → aux_sym_8261 v.κ ε (R.ϱ l τ) ≤ aux_sym_8261 i ε (R.ϱ 3 σ)
def finrankComplexLogDef : Prop := ∀ D U₀, AuxNs3660 D U₀ → ∃ (c N₀ : ℕ) (ζ : ℂ), 0 < N₀ ∧ IsAlgebraic ℚ ζ ∧ ∀ y ∈ aux_sym_4713 U₀, ∀ k η (R : AuxNs6127 (S.C D) k y),
  (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → ζ ∈ k → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ (finrank ℚ k + η + 2) ^ c ∧
    ∀ p (v : AuxNs5604 p) (σ : aux_sym_2949 k) i, AuxNs2424.aux_sym_7783 v → v.σ = σ → ¬ p ∣ r → R.aux_sym_10149 N₀ σ 1 → R.Top i σ → ∃ d ≤ p ^ c, R.aux_sym_8530 σ p d
def linearMapComplexDef_21 : Prop := ∀ (D : AuxStruct54) U y a, D.AuxNs458 (aux_sym_251 D U) y → aux_sym_2561 D (aux_sym_251 D U) → aux_sym_7723 D (aux_sym_251 D U) a →
  let 𝔰 := aux_sym_13 (aux_sym_251 D U) ⊓ LinearMap.ker (ad D.L ℂ a).mulVecLin
  (∀ b, ad D.L ℂ a *ᵥ b = 0 → ∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) ∧ ∀ b, (∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) → b ∈ 𝔰 ⊔ aux_sym_13 (D.aux_sym_5619 (aux_sym_251 D U))
def auxDef_3040 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, 0 < c ∧ ∀ U y a (v : Val ℂ) (d N : ℕ) P, D.AuxNs458 (aux_sym_251 D U) y → aux_sym_2561 D (aux_sym_251 D U) → aux_sym_7723 D (aux_sym_251 D U) a →
  subalgebraComplexDef_5 v d (aux_sym_299 D (ad D.L ℂ a)) → D.AuxNs244 (aux_sym_251 D U) N P → aux_sym_8736 v (v.ν N) (((c * d ^ 2 : ℕ) : ℂ) • P.map (Int.cast : ℤ → ℂ))

def primeNormDef_6 : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] (g : aux_sym_5046 D.n ℚ_[l]) γ (t : aux_sym_3583 D.n ℤ), (∀ j : ℕ, aux_sym_8252 (‖(l : ℚ_[l])‖ ^ j) (g - aux_sym_274 (aux_sym_3395 (γ (l ^ j))))) →
  (∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L ℚ_[l] (aux_sym_9275 (aux_sym_7755 t)) *ᵥ a = 0 → ad D.L ℚ_[l] (aux_sym_9275 (aux_sym_7755 t)) *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) →
  AuxNs2521.aux_sym_8954 l γ t
def aux_sym_8992 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y U t B, aux_sym_11009 D y U t B → aux_sym_2561 D (aux_sym_251 D U) → aux_sym_4504.AuxStruct27 D (aux_sym_251 D U ⊔ aux_sym_6077 D U t) t y ∧
  (∃ N ≤ (B + 2) ^ c, D.AuxNs313 (aux_sym_251 D U ⊔ aux_sym_6077 D U t) N) ∧ D.aux_sym_1508 (aux_sym_251 D U ⊔ aux_sym_6077 D U t) = aux_sym_251 D U ∧
  ∀ x, D.aux_sym_7570 (aux_sym_251 D U ⊔ aux_sym_6077 D U t) x → x ∈ D.aux_sym_179 (aux_sym_251 D U) y
def auxDef_5209 {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) {p : ℕ} (v : AuxNs5604 p) (E : ℕ) (x : aux_sym_3583 D.n ℝ) (w : ℕ → aux_sym_5527 D.n)
    (𝔱 : aux_sym_5898 D.n) (δ₀ : aux_sym_5046 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.AuxNs1714 v.σ y y γ ∧ AuxNs2521.aux_sym_6097 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  aux_sym_7836.Sub p E (aux_sym_251 D U ⊔ aux_sym_6077 D U t) t y x γ w 𝔱
def auxDef_7493 : Prop := ∀ D U₀, AuxNs3660 D U₀ → AuxNs363 D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ aux_sym_4713 U₀, ∀ k η U t (B : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  aux_sym_11009 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : AuxStruct297), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ AuxNs4222 r (aux_sym_2949 k₁) ∧
    ∀ k' (R : AuxNs6127 (S.C D) k' y) p (v : AuxNs5604 p) (σ : aux_sym_2949 k') d, k₁ ≤ k' → AuxNs2424.aux_sym_7783 v → v.σ = σ → ¬ p ∣ r → R.aux_sym_10149 N₀ σ 1 → R.aux_sym_8530 σ p d →
      ∃ E x w 𝔱 δ₀, auxDef_5209 (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def auxDef_11946 : Prop := ∀ n n' (L : MatrixSumStruct n) (L' : MatrixSumStruct n') T (_ : AuxNs2394 L T) (e : aux_sym_5046 n ℂ) e' ψ δ (𝒜 : Subalgebra ℂ (aux_sym_5046 n' ℂ)),
  (aux_sym_9261 L ℂ).det ≠ 0 → AuxNs30 L L' e e' ψ → (∀ s ∈ T, ad L ℂ s * e = e * ad L ℂ s ∧ δ *ᵥ s = s ∧ ad L' ℂ (ψ *ᵥ s) ∈ 𝒜) → aux_sym_10576 L δ →
  ∀ π ∈ Algebra.adjoin ℂ {δ}, π * π = π → ∃ π' ∈ 𝒜, π' * π' = π' ∧ ψ * π = π' * ψ

section
variable {n : ℕ} (L : MatrixSumStruct n) (e : aux_sym_5046 n ℂ)
def aux_sym_10419 (g : aux_sym_5046 n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧ ∀ x, g * ad L ℂ (e *ᵥ x) * e = ad L ℂ (g *ᵥ e *ᵥ x) * g * e
def AuxNs2478 : Submonoid (aux_sym_5046 n ℂ) := .closure {g | aux_sym_10419 L e g ∧ auxDef_6585 g}
variable (𝔰 h_step_12987 : aux_sym_6650 n ℂ)
def aux_sym_7490 : Prop := (∀ b, b ∈ 𝔰 ↔ e *ᵥ b = b ∧ ∀ s ∈ 𝔰, ad L ℂ s *ᵥ b = 0) ∧ ∀ s ∈ 𝔰, (minpoly ℂ (ad L ℂ s * e)).Separable
def aux_sym_273 : Set (aux_sym_3583 n ℂ) := {ν ∈ 𝔰 | ∀ z ∈ spectrum ℂ (ad L ℂ ν * e), ∃ q : ℚ, z = q}
def aux_sym_3053 : Set (aux_sym_5046 n ℂ) := {g ∈ AuxNs2478 L e | 𝔰.map g.mulVecLin = 𝔰}
def aux_sym_9790 (τ : aux_sym_5908) (ω g : aux_sym_5046 n ℂ) : Prop := 𝔰.map g.mulVecLin = h_step_12987 ∧ ∀ ν ∈ aux_sym_273 L e 𝔰, τ ∘ (g *ᵥ ν) = g *ᵥ ω *ᵥ ν
def aux_decl_960 (K : AuxStruct297) : Prop := ∀ ω ∈ aux_sym_3053 L e 𝔰, ∃ τ ∈ aux_sym_2949 K, aux_sym_9790 L e 𝔰 𝔰 τ ω 1
end
def auxDef_4582 (P : ℕ → ∀ {n : ℕ}, MatrixSumStruct n → aux_sym_5046 n ℂ → aux_sym_6650 n ℂ → Prop) : Prop := ∀ n, ∃ c, ∀ (L : MatrixSumStruct n) e 𝔰, (aux_sym_9261 L ℂ).det ≠ 0 → aux_sym_10453 L e →
  aux_sym_7490 L e 𝔰 → P c L e 𝔰
def AuxNs406 : Prop := auxDef_4582 fun c _ L e 𝔰 => (∃ s : Finset _, s.card ≤ c ∧ ↑s ⊆ aux_sym_3053 L e 𝔰 ∧ ∀ ω ∈ aux_sym_3053 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) ∧
  (∀ ν ∈ 𝔰, ν ≠ 0 → 𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' aux_sym_3053 L e 𝔰)) ∧ 𝔰 ≤ Submodule.span ℂ (aux_sym_273 L e 𝔰)
def auxDef_13874 : Prop := auxDef_4582 fun _ _ L e 𝔰 => ∀ h_step_12987 K a a', aux_sym_10419 L e a → aux_sym_10419 L e a' →
  (∀ ω ∈ aux_sym_3053 L e 𝔰, ∃ τ ∈ aux_sym_2949 K, ∃ g ∈ AuxNs2478 L e, aux_sym_9790 L e 𝔰 h_step_12987 τ ω (a' * g * a)) → aux_decl_960 L e h_step_12987 K
def AuxNs915 : Prop := auxDef_4582 fun _ _ L e 𝔰 => ∀ ω ∈ aux_sym_3053 L e 𝔰, ∃ (m : ℕ) (ζ : ℂ) (h : _), 0 < m ∧ ζ ^ m = 1 ∧ e *ᵥ h = h ∧ (∀ b, e *ᵥ b ∈ aux_decl_371 L h) ∧
  ∀ g : aux_sym_5046 _ ℂ, (∀ k, ∀ b ∈ wt L h k, e *ᵥ b = b → g *ᵥ b = ζ ^ k • b) → ∀ b ∈ 𝔰, g *ᵥ b = ω *ᵥ b
def primeComplexDef_5 : Prop := auxDef_4582 fun _ n L e 𝔰 => ∀ ω ∈ aux_sym_3053 L e 𝔰, ∀ (K : AuxStruct297) (r : ℕ), FiniteDimensional ℚ K → 0 < r → (∀ i j, e i j ∈ K) →
  (∀ ν ∈ aux_sym_273 L e 𝔰, ∀ i, ν i ∈ K) → ∃ (l : ℕ) (_ : Fact l.Prime) (v : aux_sym_360 l) (τ : aux_sym_5908) (a : aux_sym_3583 n ℚ_[l]) (h_step_12987 : _), ¬ l ∣ r ∧
    (∀ z ∈ K, z ∈ v.κ.range) ∧ v.AuxNs399 τ ∧ v.κ ∘ a ∈ h_step_12987 ∧ (∀ b, e *ᵥ b = b → ad L ℂ (v.κ ∘ a) *ᵥ b = 0 → b ∈ h_step_12987) ∧
    ∃ g ∈ AuxNs2478 L e, aux_sym_9790 L e 𝔰 h_step_12987 τ ω g

section
variable {n l : ℕ} [Fact l.Prime] (L : MatrixSumStruct n)
def aux_sym_6806 (a : aux_sym_3583 n ℚ_[l]) : aux_sym_6650 n ℚ_[l] := LinearMap.ker (ad L ℚ_[l] a).mulVecLin
def aux_sym_4774 (V : aux_sym_6650 n ℚ_[l]) (v : aux_sym_5046 n ℚ_[l]) : Prop := aux_sym_10576 L v ∧ aux_sym_8252 (‖(l : ℚ_[l])‖ ^ 2) (v - 1) ∧
  v - 1 ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)
def aux_sym_5961 (a : aux_sym_3583 n ℚ_[l]) : Prop := ‖a‖ ≤ 1 ∧ (∀ b ∈ aux_sym_6806 L a, ad L ℚ_[l] b ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a}) ∧ ∃ f : Polynomial ℤ,
  f.Monic ∧ Polynomial.aeval (ad L ℚ_[l] a) f = 0 ∧ (f.map (Int.castRingHom (ZMod l))).Separable
def aux_sym_1158 (π : aux_sym_5046 n ℚ_[l]) (V : aux_sym_6650 n ℚ_[l]) : Prop := aux_sym_8252 1 π ∧ π * π = π ∧ πᵀ * aux_sym_9261 L ℚ_[l] = aux_sym_9261 L ℚ_[l] * π ∧
  LinearMap.range π.mulVecLin = V ∧ Lie.Sub L V
def aux_sym_3505 (c : ℕ) (V T : aux_sym_6650 n ℚ_[l]) (g : aux_sym_5046 n ℚ_[l]) : Prop := ∀ x ∈ V, ∃ x₀ ∈ V ⊓ T, ‖x - x₀‖ ≤ (l : ℝ) ^ c * ‖g *ᵥ x - x‖
def aux_sym_1211 (l : ℕ) [Fact l.Prime] (U : aux_sym_5898 n) : aux_sym_6650 n ℚ_[l] := Submodule.span ℚ_[l] (aux_sym_9275 '' (U : Set (aux_sym_3583 n ℚ)))
end
def auxDef_4654 (P : ∀ {n : ℕ} (_ : MatrixSumStruct n) (l : ℕ) [Fact l.Prime], Prop) : Prop := ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime],
  (aux_sym_8060 L).Nonempty → P L l
def normDef_25 : Prop := auxDef_4654 fun L l _ => ∀ (V : aux_sym_6650 _ ℚ_[l]) (b : ℝ), ∀ a ∈ V, ∀ a' ∈ V, Lie.Sub L V → 1 ≤ b → ‖a‖ ≤ 1 →
  (∀ x ∈ V ⊓ aux_sym_6806 L a, V ⊓ aux_sym_6806 L a ≤ aux_sym_6806 L x) →
  (∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ aux_sym_6806 L a) → b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 →
  ∃ v, aux_sym_4774 L V v ∧ (V ⊓ aux_sym_6806 L a).map v.mulVecLin = V ⊓ aux_sym_6806 L a'
def AuxNs3054 : Prop := auxDef_4654 fun L l _ => ∀ (G : Type) [Group G] (ϱ : G →* aux_sym_5046 _ ℚ_[l]) (G₀ : Subgroup G), (∀ g, aux_sym_5717 L (ϱ g)) → G₀.index ≠ 0 →
  ∀ x ∈ Submodule.span ℚ_[l] {a | ∃ g, aux_sym_5128 L (ϱ g) a}, ∀ ε > 0, ∃ g₀ ∈ G₀, ∃ δ > 0, ∀ g, aux_sym_5717 L g → aux_sym_8252 δ (g - ϱ g₀) →
    ∃ (a : _) (c : ℚ_[l]), aux_sym_5128 L g (c • a) ∧ c ≠ 0 ∧ ‖a - x‖ < ε
def finrankNormDef : Prop := auxDef_4654 fun L l _ => ∀ (a : aux_sym_3583 _ ℚ_[l]) π V T' g g' (c : ℕ), aux_sym_5961 L a → aux_sym_1158 L π V → a ∈ aux_sym_9307 L V → aux_sym_3505 c V (aux_sym_6806 L a) g →
  aux_sym_8252 (‖(l : ℚ_[l])‖ ^ (c + 3)) (g - g') → T' ≤ V → (∀ x ∈ T', g' *ᵥ x = x ∧ T' ≤ aux_sym_6806 L x) →
  finrank ℚ_[l] ↥(V ⊓ aux_sym_6806 L a) ≤ finrank ℚ_[l] T' → ∃ v, aux_sym_4774 L V v ∧ (V ⊓ aux_sym_6806 L a).map v.mulVecLin = T'
def detNormDef_5 : Prop := auxDef_4654 fun {n} L l _ => n < l → ‖(aux_sym_9261 L ℚ_[l]).det‖ = 1 → ∀ π (V : aux_sym_6650 _ ℚ_[l]), aux_sym_1158 L π V → (∃ x ∈ V, ¬ V ≤ aux_sym_6806 L x) →
  ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z))
def detNormExpDef : Prop := auxDef_4654 fun {n} L l _ => 2 * n < l → ‖(aux_sym_9261 L ℚ_[l]).det‖ = 1 → ∀ (a : aux_sym_3583 _ ℚ_[l]) π V g s, aux_sym_5961 L a → aux_sym_1158 L π V →
  a ∈ aux_sym_9307 L V → aux_sym_5717 L g → aux_sym_5717 L s → (∀ x ∈ aux_sym_6806 L a, g *ᵥ x = x ∧ s *ᵥ x = x) → aux_sym_3505 0 ⊤ (aux_sym_6806 L a) s → ¬ aux_sym_3505 (2 * n) V (aux_sym_6806 L a) g →
  ∃ Z ∈ V, IsNilpotent (ad L ℚ_[l] Z) ∧ let u := IsNilpotent.exp (ad L ℚ_[l] Z)
    aux_sym_8252 (l ^ n) u ∧ aux_sym_8252 (l ^ n) u⁻¹ ∧ aux_sym_8252 1 (u⁻¹ * g * u) ∧ ¬ aux_sym_8252 1 (u⁻¹ * s * u)

structure aux_sym_3156 (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) (B : ℕ) (a : aux_sym_3583 D.n ℤ) (f : Polynomial ℤ) (d : ℕ) : Prop where
  ker : ∀ b, (b ∈ 𝔱 ↔ ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0) ∧ (b ∈ 𝔱 → ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)})
  aux_sym_5331 : f.Monic ∧ f.natDegree ≤ D.n + 1 ∧ f.eval 0 = 0 ∧ Polynomial.aeval (ad D.L ℤ a) f = 0 ∧ ∀ z ∈ f.rootSet ℂ, ‖z‖ ≤ B
  aux_sym_6495 : 0 < d ∧ d ≤ B ∧ (d : Polynomial ℤ) ∈ Ideal.span {f, f.derivative}
def aux_sym_9778 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ 𝔱 x δ N, D.aux_sym_7570 𝔱 x → D.aux_sym_5619 𝔱 = 𝔱 → D.Hom D δ → aux_sym_10647 N δ → (∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) →
  ∃ a f d, aux_sym_3156 D 𝔱 ((N + 2) ^ c) a f d
def auxDef_10196 : Prop := ∀ (D : AuxStruct54) 𝔱 B a f d h_step_6848 B' a' f' d', aux_sym_3156 D 𝔱 B a f d → aux_sym_3156 D h_step_6848 B' a' f' d' → finrank ℚ 𝔱 = finrank ℚ h_step_6848
def aux_sym_4369 {n : ℕ} (e : aux_sym_5046 n ℂ) (𝔱 : aux_sym_5898 n) : aux_sym_6650 n ℂ := (aux_sym_13 𝔱).map e.mulVecLin
def auxDef_11408 : Prop := ∀ (D : AuxStruct54) U y e 𝔱 B a f d, D.AuxNs458 U y → aux_sym_1505 D U e → aux_sym_3156 D 𝔱 B a f d → 𝔱 ≤ aux_sym_251 D U ⊔ D.aux_sym_5619 U →
  Nonempty (AuxNs2394 D.L (aux_sym_13 𝔱)) ∧ aux_sym_7490 D.L e (aux_sym_4369 e 𝔱) ∧ aux_sym_4369 e 𝔱 ≤ aux_sym_13 𝔱 ∧ aux_sym_4369 e 𝔱 = aux_sym_4369 e (𝔱 ⊓ aux_sym_251 D U) ∧
    let F := IntermediateField.adjoin ℚ (f.rootSet ℂ); (∀ i j, e i j ∈ F) ∧ ∀ ν ∈ aux_sym_273 D.L e (aux_sym_4369 e 𝔱), ∀ i, ν i ∈ F
def aux_sym_8900 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.aux_sym_7570 𝔱 x → aux_sym_3156 D 𝔱 B a f d → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : aux_sym_5046 D.n ℚ) (q : ℕ) (A : aux_sym_5046 D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ aux_sym_10647 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • aux_sym_3395 A ∧ aux_sym_3505 0 ⊤ (aux_sym_1211 l 𝔱) (aux_sym_274 s)
def auxDef_959 (Q : ℕ → ∀ {D : AuxStruct54} {C : D.AuxNs171} {k y}, AuxNs6127 C k y → aux_sym_5898 D.n → aux_sym_3583 D.n ℤ → ℕ → Prop) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ,
  ∀ k y (R : AuxNs6127 (S.C D) k y) U t B, (S.C D).AuxStruct101 k y → aux_sym_11009 D y U t B → Q c R U t B
def auxDef_13518 : Prop := auxDef_959 S fun c D C k y R U t B => ∀ p (v : AuxNs5604 p) (σ : aux_sym_2949 k) E x w 𝔱 δ₀, v.σ = σ → auxDef_5209 C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    aux_sym_1633 p w W → aux_sym_3505 c (aux_sym_1211 l (aux_sym_251 D U)) ((aux_sym_1211 l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def AuxNs2220 {D : AuxStruct54} {C : D.AuxNs171} {k y} (R : AuxNs6127 C k y) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (e : aux_sym_5046 D.n ℂ) (K : AuxStruct297) (N : ℕ) (s : aux_sym_2949 k) : Prop :=
  0 < N ∧ ∀ p (v : AuxNs5604 p) (σ : aux_sym_2949 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.aux_sym_10149 N σ s → auxDef_5209 C y U t v E x w 𝔱 δ₀ → aux_decl_960 D.L e (aux_sym_4369 e 𝔱) K
def aux_sym_10207 : Prop := auxDef_959 S fun _ D _ k _ R U t _ => ∀ e (K : AuxStruct297) (G₀ : Subgroup (aux_sym_2949 k)), aux_sym_1505 D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, AuxNs2220 R U t e K N s
def auxDef_2625 : Prop := ∀ f : ℕ, auxDef_959 S fun c D C k y R U t B => ∀ e (K : AuxStruct297) [NumberField K] p (v : AuxNs5604 p) (σ : aux_sym_2949 k) (E : ℕ) x w 𝔱 δ₀, aux_sym_1505 D U e →
  finrank ℚ K ≤ f → v.σ = σ → auxDef_5209 C y U t v E x w 𝔱 δ₀ → aux_decl_960 D.L e (aux_sym_4369 e 𝔱) K →
  ∃ N, AuxNs2220 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def auxDef_12822 : Prop := ∀ D' : AuxStruct54, auxDef_959 S fun c D C k y R U t _ => ∀ y' (R' : AuxNs6127 (S.C D') k y') U' β e e' ψ (K : AuxStruct297) p (v : AuxNs5604 p) (σ : aux_sym_2949 k)
  (E d m : ℕ) x w 𝔱 δ₀, AuxNs5436 D' U' y' → AuxNs21 ψ U U' β e e' → v.σ = σ → auxDef_5209 C y U t v E x w 𝔱 δ₀ → aux_decl_960 D.L e (aux_sym_4369 e 𝔱) K → R'.aux_sym_8530 σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ aux_sym_9275 (β *ᵥ a) = aux_sym_7848 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ aux_sym_9275 a) →
  ∀ M, AuxNs34 p M → ∃ x' h_step_6848 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ AuxNs104 D y U t ((E + d) ^ c) x' h_step_6848 δ ∧ AuxNs3239 ψ p ((E + d) ^ c) δ ∧ auxDef_5201 D K e h_step_6848 ∧
    AuxNs57 C v ((E + d) ^ c) M x' y ∧ AuxNs57 C v ((E + d) ^ c) M y x'

def auxDef_997 : Prop := Ext S → auxDef_3310 S
def auxDef_3041 : Prop := Ext S → primeDef_49 S → finrankComplexLogDef S
def auxDef_1808 : Prop := Ext S → finrankSubmoduleLinearMapDef_2 → auxDef_7493 S
def auxDef_2633 : Prop := submodulePrimeCoprimeDef → finrankSubmoduleLinearMapDef_2 → auxDef_13518 S
def auxDef_13633 : Prop := aux_sym_8136 → primeDef_49 S → finrankSubmoduleLinearMapDef_2 → aux_sym_10207 S
def auxDef_329 : Prop := aux_sym_8136 → finrankSubmoduleLinearMapDef_2 → auxDef_13518 S → auxDef_2625 S
def auxDef_12926 : Prop := AuxNs2521.auxDef_11578 S → finrankSubmoduleLinearMapDef_2 → auxDef_12822 S
def auxDef_5272 : Prop := finrankSubmoduleLinearMapDef_2 → auxDef_3310 S → finrankComplexLogDef S → aux_sym_6736 S
def auxDef_6256 : Prop := auxDef_3310 S → finrankComplexLogDef S → auxDef_7493 S → aux_sym_10207 S → auxDef_2625 S → auxDef_12822 S → auxDef_4043 S
theorem aux_decl_351 (a : auxDef_997 S) (b : auxDef_3041 S) (c : auxDef_1808 S) (d : auxDef_2633 S) (e : auxDef_13633 S) (f : auxDef_329 S) (g : auxDef_12926 S) (h : auxDef_5272 S)
    (i : auxDef_6256 S) (x : Ext S) (r : primeDef_49 S) (t : finrankSubmoduleLinearMapDef_2) : aux_sym_6736 S ∧ auxDef_4043 S :=
  ⟨h t (a x) (b x r), i (a x) (b x r) (c x t) (e x.ar.2.1 r t) (f x.ar.2.1 t (d x.ar.2.2.2.2.2.2.2 t)) (g x.aux_sym_3262.2.2.2.2.1 t)⟩
end aux_sym_6671.aux_sym_3065
