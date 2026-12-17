import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix25
import Proofs.Matrix.MatrixFinrankPrime
import Proofs.Complex.DetComplexLe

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
def AuxNs2054 (mm : ℕ) {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) {p : ℕ} (v : AuxNs5604 p) (E : ℕ) (x : aux_sym_3583 D.n ℝ) (w : ℕ → aux_sym_5527 D.n)
    (𝔱 : aux_sym_5898 D.n) (δ₀ : aux_sym_5046 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.AuxNs1714 v.σ y y γ ∧ AuxNs2521.aux_sym_6097 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  aux_sym_4729.AuxNs5718.auxDef_8600 mm p E (aux_sym_251 D U ⊔ aux_sym_6077 D U t) t y x γ w 𝔱
def primeCoprimeDef_7 (mm : ℕ) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.aux_sym_7570 𝔱 x → aux_sym_3156 D 𝔱 B a f d → 0 < mm → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : aux_sym_5046 D.n ℚ) (q : ℕ) (A : aux_sym_5046 D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ aux_sym_10647 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • aux_sym_3395 A ∧
      s ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)} ∧ aux_sym_3505 0 ⊤ (aux_sym_1211 l 𝔱) (aux_sym_274 (s ^ mm))
variable (S : aux_sym_10109)
namespace aux_sym_2249.N
def auxDef_5209 {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) {p : ℕ} (v : AuxNs5604 p) (E : ℕ) (x : aux_sym_3583 D.n ℝ) (w : ℕ → aux_sym_5527 D.n)
    (𝔱 : aux_sym_5898 D.n) (δ₀ : aux_sym_5046 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.AuxNs1714 v.σ y y γ ∧ AuxNs2521.aux_sym_6097 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  aux_sym_4729.AuxNs5415.auxDef_9180 p (aux_sym_251 D U ⊔ aux_sym_6077 D U t) t y x w 𝔱
def AuxNs2220 {D : AuxStruct54} {C : D.AuxNs171} {k y} (R : AuxNs6127 C k y) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (e : aux_sym_5046 D.n ℂ) (K : AuxStruct297) (N : ℕ) (s : aux_sym_2949 k) : Prop :=
  0 < N ∧ ∀ p (v : AuxNs5604 p) (σ : aux_sym_2949 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.aux_sym_10149 N σ s → auxDef_5209 C y U t v E x w 𝔱 δ₀ → aux_decl_960 D.L e (aux_sym_4369 e 𝔱) K
def aux_sym_10207 : Prop := auxDef_959 S fun _ D _ k _ R U t _ => ∀ e (K : AuxStruct297) (G₀ : Subgroup (aux_sym_2949 k)), aux_sym_1505 D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, AuxNs2220 R U t e K N s
def auxDef_13633 : Prop := aux_sym_8136 → primeDef_49 S → finrankSubmoduleLinearMapDef_2 → aux_sym_10207 S
end aux_sym_2249.N
def finrankLogDef (mm : ℕ) : Prop := ∀ D U₀, AuxNs3660 D U₀ → AuxNs363 D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ aux_sym_4713 U₀, ∀ k η U t (B : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  aux_sym_11009 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : AuxStruct297), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ AuxNs4222 r (aux_sym_2949 k₁) ∧
    ∀ k' (R : AuxNs6127 (S.C D) k' y) p (v : AuxNs5604 p) (σ : aux_sym_2949 k') d, k₁ ≤ k' → AuxNs2424.aux_sym_7783 v → v.σ = σ → ¬ p ∣ r → R.aux_sym_10149 N₀ σ 1 → R.aux_sym_8530 σ p d →
      ∃ E x w 𝔱 δ₀, AuxNs2054 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def auxDef_11479 (mm : ℕ) : Prop := auxDef_959 S fun c D C k y R U t B => ∀ p (v : AuxNs5604 p) (σ : aux_sym_2949 k) E x w 𝔱 δ₀, v.σ = σ → AuxNs2054 mm C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    aux_sym_1633 p w W → aux_sym_3505 c (aux_sym_1211 l (aux_sym_251 D U)) ((aux_sym_1211 l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def numberFieldFinrankLogDef_114 (mm : ℕ) : Prop := ∀ f : ℕ, auxDef_959 S fun c D C k y R U t B => ∀ e (K : AuxStruct297) [NumberField K] p (v : AuxNs5604 p) (σ : aux_sym_2949 k) (E : ℕ) x w 𝔱 δ₀, aux_sym_1505 D U e →
  finrank ℚ K ≤ f → v.σ = σ → AuxNs2054 mm C y U t v E x w 𝔱 δ₀ → aux_decl_960 D.L e (aux_sym_4369 e 𝔱) K →
  ∃ N, aux_sym_2249.N.AuxNs2220 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def primeDef_106 (mm : ℕ) : Prop := ∀ D' : AuxStruct54, auxDef_959 S fun c D C k y R U t _ => ∀ y' (R' : AuxNs6127 (S.C D') k y') U' β e e' ψ (K : AuxStruct297) p (v : AuxNs5604 p) (σ : aux_sym_2949 k)
  (E d m : ℕ) x w 𝔱 δ₀, AuxNs5436 D' U' y' → AuxNs21 ψ U U' β e e' → v.σ = σ → AuxNs2054 mm C y U t v E x w 𝔱 δ₀ → aux_decl_960 D.L e (aux_sym_4369 e 𝔱) K → R'.aux_sym_8530 σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ aux_sym_9275 (β *ᵥ a) = aux_sym_7848 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ aux_sym_9275 a) →
  ∀ M, AuxNs34 p M → ∃ x' h_step_6848 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ AuxNs104 D y U t ((E + d) ^ c) x' h_step_6848 δ ∧ AuxNs3239 ψ p ((E + d) ^ c) δ ∧ auxDef_5201 D K e h_step_6848 ∧
    AuxNs57 C v ((E + d) ^ c) M x' y ∧ AuxNs57 C v ((E + d) ^ c) M y x'
theorem AuxNs2054.aux_sym_6542 {mm D C y U t p v E x w 𝔱 δ₀} (h : @AuxNs2054 mm D C y U t p v E x w 𝔱 δ₀) : aux_sym_2249.N.auxDef_5209 C y U t v E x w 𝔱 δ₀ :=
  let ⟨aux_sym_838, r₀, γ, c, e, δ, a, k, s⟩ := h; ⟨aux_sym_838, r₀, γ, c, e, δ, a, k, s.2⟩
end aux_sym_6671.aux_sym_3065
namespace aux_sym_4729.AuxNs4961
open aux_sym_6671 aux_sym_3065
open aux_sym_6671.Top (AuxNs3660)
open aux_sym_10278 (AuxNs363)
variable (S : aux_sym_10109) (D D' : AuxStruct54) (U₀ : aux_sym_5898 D.n) (m f R : ℕ)
def auxDef_315 := aux_sym_3268 fun h : finrankLogDef S m ∧ AuxNs3660 D U₀ ∧ AuxNs363 D => h.1 D U₀ h.2.1 h.2.2
def auxDef_10139 := aux_sym_2926 fun h : primeCoprimeDef_7 m => h D
def auxDef_506 := aux_sym_2926 fun h : auxDef_11479 S m => h D
def auxDef_299 := aux_sym_2926 fun h : numberFieldFinrankLogDef_114 S m => h f D
def auxDef_9336 := aux_sym_2926 fun h : primeDef_106 S m => h D' D
structure PrimeStruct : Prop where
  aux_sym_10991 : AuxNs3660 D U₀
  sz : aux_sym_1601 D R
  aux_sym_5355 : (S.C D).r 3 ≤ R ∧ aux_sym_1701 R ((S.C D).ζ 3)
  aux_sym_5212 : ∃ c ≤ R, ∃ n ≤ R, auxDef_574 S D c n
  aux_sym_3262 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → AuxNs2521.aux_sym_10453 D r₀ y) ∧ AuxNs5718.AuxStruct21 S D R r₀
def auxDef_6106 : Prop := ∀ D U₀ R, auxDef_150 R → PrimeStruct S D U₀ R → ∃ c ≤ A 300 R, auxDef_11189 S D U₀ c
def auxDef_5231 : Prop := ∀ D D' U₀ h_step_45381 f R, auxDef_150 R → PrimeStruct S D U₀ R → auxDef_3907 D R → PrimeStruct S D' h_step_45381 R → f ≤ R → ∃ c ≤ A 300 R, auxDef_1725 S D D' U₀ h_step_45381 f c
def auxDef_5760 : Prop := F.aux_sym_3085 → F.aux_sym_3740 → F.AuxNs5713 → F.aux_sym_11004 → aux_sym_6671.auxDef_12687 → aux_sym_6671.auxDef_1901 → aux_sym_2902.aux_sym_5618 → AuxNs2424.auxDef_6416 → aux_sym_9078.aux_sym_6091.auxDef_3853 → AuxNs5415.auxDef_2585 →
  ∀ S, aux_sym_2639.Ext S → aux_sym_2639.primeDef_49 S → aux_sym_2639.finrankSubmoduleLinearMapDef_2 → auxDef_6106 S ∧ auxDef_5231 S
end aux_sym_4729.AuxNs4961
