module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial
open scoped Polynomial

abbrev aux_sym_3199 : Type := MvPolynomial (Fin 2) ℚ

def ev (f : aux_sym_3199) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def val (f : aux_sym_3199) (z : ℤ × ℤ) : ℚ := ev f ((z.1 : ℚ), (z.2 : ℚ))

def NotOntoNatInternal : Prop := ∀ f : aux_sym_3199, Set.range (val f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def LandauFewInternal (f : aux_sym_3199) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def FewIfBelowInternal : Prop := ∀ f : aux_sym_3199, BddBelow (Set.range (val f)) → LandauFewInternal f

def PairingUniqueInternal : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def NoIntPairingInternal : Prop := ∀ f : aux_sym_3199, ¬ Set.BijOn (val f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

def aux_decl_53 (z : ℤ × ℤ) : ℝ := 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)|

def aux_sym_1891 : Prop := ∀ (g₁ g₂ : aux_sym_3199) (ε : ℝ), 0 < ε → ∃ (H : aux_sym_3199) (C : ℝ), H ≠ 0 ∧ ∀ z, val H z ≠ 0 →
  |(val (pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂) z : ℝ)| ≤ C * aux_decl_53 z ^ ε * |(val (g₁ * g₂) z : ℝ)|

def auxDef_3550 : Prop := ∀ (H : aux_sym_3199) (ε : ℝ), H ≠ 0 → 0 < ε → ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (ℤ × ℤ),
  (∀ z ∈ T, aux_decl_53 z ≤ Y ∧ val H z = 0 ∧ ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
    p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧ aeval ![p, q] H = 0) → (T.card : ℝ) ≤ C * Y ^ ε

def auxDef_10555 (f : aux_sym_3199) (S : Set (ℚ × ℚ)) : Prop := ∃ (H : aux_sym_3199) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ ∀ N : ℝ, 1 ≤ N →
  ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N ^ (1 - δ)

def AuxNs1162 (f : aux_sym_3199) (S : Set (ℚ × ℚ)) : Prop := ∃ (M : ℤ) (b : ℚ), 0 < M ∧ ∀ z : ℤ × ℤ,
  ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → M ∣ z.1 → M ∣ z.2 → b ≤ val f z

def aux_sym_3472 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (z : ℚ × ℚ) : ℚ × ℚ := (ev (σ (X 0)) z, ev (σ (X 1)) z)

def auxDef_12235 (f : aux_sym_3199) (S : Set (ℚ × ℚ)) : Prop := ∃ (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (c₀ : ℚ), aux_sym_3472 σ 0 = 0 ∧
  (σ f).degreeOf 0 ≤ 1 ∧ ∀ c, c₀ < c → ∃ t₀ : ℚ, ∀ t, t₀ < t → aux_sym_3472 σ (t, c) ∈ S

def AuxNs397 (f : aux_sym_3199) : Prop := (∃ (P : ℚ[X]) (Q : aux_sym_3199), 2 ≤ P.natDegree ∧ f = Polynomial.aeval Q P) ∨
  ∃ (u v : aux_sym_3199) (Δ : ℤ) (c e : ℚ), ¬ IsSquare Δ ∧ f = C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e

def polyAlgHomAevalDef_5 (f : aux_sym_3199) : Prop := ∃ (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (c b : ℚ) (g : ℚ[X]), aux_sym_3472 σ 0 = 0 ∧
  σ f = C c * X 1 ^ 2 + C b * X 1 + Polynomial.aeval (X 0) g

def AuxNs5216 (f : aux_sym_3199) (S : Set (ℚ × ℚ)) : Prop := auxDef_12235 f S ∨ AuxNs397 f ∨ (polyAlgHomAevalDef_5 f ∧ ¬ AuxNs1162 f S)

def AuxNs6656 (lam : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def auxDef_6577 (lam : ℚ) (a κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def AuxNs3832 (R : ℝ → ℝ → Set (ℚ × ℚ)) (P : Set (ℚ × ℚ) → Prop) : Prop := ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ P (R κ c)

def aux_sym_4585 (S : Set (ℚ × ℚ)) : Prop := ∀ A : ℚ, ∃ c : ℚ, ∀ z : ℚ × ℚ, |z.1| ≤ A * z.2 → c < z.2 → z ∈ S

def wt (lam : ℚ) (m : Fin 2 →₀ ℕ) : ℚ := m 0 * lam + m 1

def AuxNs103 (f : aux_sym_3199) (lam μ : ℚ) : Prop := (∀ m ∈ f.support, wt lam m ≤ μ) ∧ ∃ m ∈ f.support, wt lam m = μ

def aux_decl_391 (f : aux_sym_3199) (lam μ : ℚ) : ℚ[X] :=
  ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 0) (f.coeff m)

def aux_sym_199 (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ) : ℕ := ((aux_decl_391 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a

def auxDef_8276 (f : aux_sym_3199) (lam μ : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) := {z | ∃ a : ℝ, 0 < a ∧ 0 < aux_sym_199 f lam μ a ∧ z ∈ auxDef_6577 lam a κ c}

def auxDef_248 (f : aux_sym_3199) (S : Set (ℚ × ℚ)) : Prop := ∃ c : ℚ, 0 < c ∧ ∀ z ∈ S, ∀ m ∈ f.support,
  c * (|z.1| ^ m 0 * |z.2| ^ m 1) ≤ |ev f z|

def aux_sym_5642 : Set (ℚ × ℚ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def AuxNs423 : Prop := ∀ (f : aux_sym_3199) (ε : ℝ), 0 < ε → ∃ (H : aux_sym_3199) (C : ℝ), H ≠ 0 ∧ 1 ≤ C ∧ ∀ z, val H z ≠ 0 → ∀ i j : ℕ,
  |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
    (C * aux_decl_53 z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|

def auxDef_4602 : Prop := aux_sym_1891 → AuxNs423

def auxDef_6153 : Prop := ∀ f : aux_sym_3199, (∀ S S', S ⊆ S' → auxDef_10555 f S' → auxDef_10555 f S) ∧
  (∀ S S', auxDef_10555 f S → auxDef_10555 f S' → auxDef_10555 f (S ∪ S')) ∧
  ∀ A : ℚ, auxDef_10555 f {z | |z.1| ≤ A} ∧ auxDef_10555 f {z | |z.2| ≤ A}

def auxDef_237 : Prop := ∀ (f H : aux_sym_3199) (S : Set (ℚ × ℚ)) (δ C A : ℝ), H ≠ 0 → 0 < δ → (∀ z ∈ S, 1 ≤ z.2) →
  (∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 → (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A) →
  (∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧
    |(val f z : ℝ)| ≤ N ∧ B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ C * N ^ (1 - δ)) → auxDef_10555 f S

def polyFinsetCardDef_7 : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + (N / L) ^ (1 / k : ℝ))

def polyAevalDef_16 : Prop := ∀ (g : aux_sym_3199) (lam ν : ℚ) (A η : ℝ), (∀ m ∈ g.support, wt lam m ≤ ν) → 0 < η →
  ∃ c : ℝ, 1 ≤ c ∧ ∀ u v : ℝ, |u| ≤ A * v ^ (lam : ℝ) → c < v →
    |aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (aux_decl_391 g lam ν)| ≤ η * v ^ (ν : ℝ)

def mvpolyAevalDef_8 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ), AuxNs103 f lam μ → 0 < lam → 0 < a →
  ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
    e * v ^ ((μ : ℝ) - aux_sym_199 f lam μ a * lam) ≤ |aeval ![u, v] ((pderiv 0)^[aux_sym_199 f lam μ a] f)| ∧
    e * v ^ ((μ : ℝ) - aux_sym_199 f lam μ a) ≤ |aeval ![u, v] ((pderiv 1)^[aux_sym_199 f lam μ a] f)|

def auxDef_3840 : Prop := polyAevalDef_16 → mvpolyAevalDef_8

def auxDef_1315 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (κ A : ℝ), AuxNs103 f lam μ → 0 < lam → 0 < κ → ∃ c : ℝ, 0 < c ∧
  auxDef_248 f (AuxNs6656 lam A c \ (AuxNs6656 lam κ c ∪ auxDef_8276 f lam μ κ c))

def auxDef_1368 : Prop := polyAevalDef_16 → auxDef_1315

def polyDef_101 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ), AuxNs103 f lam μ → 0 < lam →
  (∃ A : ℚ, AuxNs3832 (AuxNs6656 lam) fun S => auxDef_248 f (S ∩ {z | A < z.1})) ∨
  ∃ h_step_53604 μ' : ℚ, 0 < h_step_53604 ∧ h_step_53604 < lam ∧ AuxNs103 f h_step_53604 μ' ∧
    (aux_decl_391 f h_step_53604 μ').natDegree = (aux_decl_391 f lam μ).natTrailingDegree ∧
    (aux_decl_391 f h_step_53604 μ').natTrailingDegree < (aux_decl_391 f lam μ).natTrailingDegree ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ' : ℝ, 0 < κ' → ∃ c : ℝ, 0 < c ∧
      auxDef_248 f (AuxNs6656 lam κ c \ (AuxNs6656 h_step_53604 κ' c ∪ auxDef_8276 f h_step_53604 μ' κ' c))

def auxDef_12581 : Prop := auxDef_1315 → polyDef_101

def AuxNs2834 : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), auxDef_248 f S → (∀ z ∈ S, 0 < z.1 ∧ 0 < z.2) →
  3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (2 ≤ f.degreeOf 0 ∨ ∃ A : ℚ, ∀ z ∈ S, z.1 ≤ A * z.2) → auxDef_10555 f S

def mvpolyDef_5 : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), f.totalDegree ≤ 2 → aux_sym_4585 S →
  auxDef_12235 f S ∨ AuxNs397 f ∨ f.degreeOf 0 ≤ 1

def auxDef_8096 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (a κ c : ℝ), AuxNs103 f lam μ → 0 < lam → 0 < a → 0 < κ → 0 < c →
  AuxNs1162 f (auxDef_6577 lam a κ c) → Even (aux_sym_199 f lam μ a)

def auxDef_6374 : Prop := polyAevalDef_16 → auxDef_8096

def polyFinsetCardDef : Prop := ∀ (θ : ℝ) (e : ℕ), Irrational θ → (minpoly ℚ θ).natDegree = e + 1 → ∃ C : ℝ, ∀ (s t w l : ℝ)
  (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l → (∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
    (T.card : ℝ) ≤ C * (1 + l * (w + w ^ (1 / e : ℝ)))

def AuxNs4317 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ), AuxNs103 f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ aux_sym_199 f lam μ a → lam + aux_sym_199 f lam μ a * (1 + lam) < μ → AuxNs3832 (auxDef_6577 lam a) (auxDef_10555 f)

def auxDef_946 : Prop := AuxNs423 → auxDef_237 → polyFinsetCardDef_7 → mvpolyAevalDef_8 → AuxNs4317

def polyDef_128 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ), AuxNs103 f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ aux_sym_199 f lam μ a → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  lam + aux_sym_199 f lam μ a * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ aux_sym_199 f lam μ a = 2) ∨
    (lam = 1 ∧ μ = 2 * aux_sym_199 f lam μ a + 1 ∧ ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3)) ∨
    (lam = 1 ∧ μ = 2 * aux_sym_199 f lam μ a ∧ 2 ≤ aux_sym_199 f lam μ a ∧ (minpoly ℚ a).natDegree = 2) ∨
    (μ = 2 ∧ aux_sym_199 f lam μ a = 1 ∧ (aux_decl_391 f lam μ).natTrailingDegree = 0)

def auxDef_13357 : Prop := ∀ (f : aux_sym_3199) (a : ℝ), AuxNs103 f (2 / 3) 4 → 0 < a → aux_sym_199 f (2 / 3) 4 a = 2 →
  AuxNs3832 (auxDef_6577 (2 / 3) a) (auxDef_10555 f)

def mvpolyDef_121 : Prop := ∀ (f : aux_sym_3199) (a : ℝ), AuxNs103 f (2 / 3) 4 → 0 < a → aux_sym_199 f (2 / 3) 4 a = 2 →
  ∃ (c r : ℚ) (g : aux_sym_3199), c ≠ 0 ∧ 0 < r ∧ (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) ∧
    pderiv 1 f = C c * (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g)

def auxDef_13641 : Prop := ∀ (g : aux_sym_3199) (r : ℚ) (e : ℝ), 0 < r → 0 < e → (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) →
  ∃ c Y₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
    (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ c * Y ^ (1 / 6 : ℝ)) →
    (∀ i, e * Y ≤ (z i).1 ∧ e * (z i).1 ≤ Y ∧ e * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧ e * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
    ∃ i, Y ^ (9 / 4 : ℝ) < |(val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) (z i) : ℝ)|

def auxDef_11168 : Prop := AuxNs423 → auxDef_237 → polyFinsetCardDef_7 → mvpolyAevalDef_8 → mvpolyDef_121 → auxDef_13641 → auxDef_13357

def polyDef_87 : Prop := ∀ (f : aux_sym_3199) (k : ℕ) (a : ℝ), AuxNs103 f 1 (2 * k + 1) → 0 < a → Irrational a →
  ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3) → 1 ≤ k → aux_sym_199 f 1 (2 * k + 1) a = k →
  AuxNs3832 (auxDef_6577 1 a) (auxDef_10555 f)

def auxDef_10624 : Prop := AuxNs423 → auxDef_237 → mvpolyAevalDef_8 → polyFinsetCardDef → polyDef_87

def auxDef_1821 (f : aux_sym_3199) (k : ℕ) (a b : ℝ) : Prop := ∃ (F : MvPolynomial (Fin 2) ℝ) (a' b' : ℝ), a' ≠ a ∧
  map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F ∧
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1

def polyDef_170 : Prop := ∀ (f : aux_sym_3199) (k : ℕ) (a : ℝ), AuxNs103 f 1 (2 * k) → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  aux_sym_199 f 1 (2 * k) a = k → AuxNs397 f ∨ ∃ b, auxDef_1821 f k a b

def auxDef_8860 : Prop := ∀ (f : aux_sym_3199) (k : ℕ) (a b ε : ℝ), 2 ≤ k → 0 < ε → auxDef_1821 f k a b → ∃ (H : aux_sym_3199) (C : ℝ), H ≠ 0 ∧
  AuxNs3832 (auxDef_6577 1 a) fun S => ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
    (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) ∧
    |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ C * (1 + |(val f z : ℝ)|) ^ (1 + ε)

def auxDef_12212 : Prop := AuxNs423 → auxDef_8860

def polyDef_41 : Prop := ∀ (f : aux_sym_3199) (k : ℕ) (a b : ℝ), Irrational a → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  auxDef_1821 f k a b → AuxNs3832 (auxDef_6577 1 a) (auxDef_10555 f)

def mvpolyEvalDef_41 : Prop := ∀ (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) →
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
    G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧ e * B ≤ |t i| ∧
      e * |t i| ≤ B ∧ |eval ![s i, t i] ((pderiv 0)^[k - 2] F)| ≤ G) →
    |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B)

def auxDef_12629 : Prop := AuxNs423 → auxDef_237 → polyFinsetCardDef → auxDef_8860 → mvpolyEvalDef_41 → polyDef_41

def auxDef_8658 : Prop := ∀ (f : aux_sym_3199) (lam : ℚ), AuxNs103 f lam 2 → 0 < lam → (aux_decl_391 f lam 2).natTrailingDegree = 0 →
  polyAlgHomAevalDef_5 f

def auxDef_1494 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ), AuxNs103 f lam μ → 0 < lam → 0 < a →
  AuxNs103 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) ∧
  aux_sym_199 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) (a ^ (-(1 / lam : ℝ))) = aux_sym_199 f lam μ a

def auxDef_4371 : Prop := ∀ (lam : ℚ) (a κ c : ℝ), 0 < lam → 0 < a → 0 < κ →
  AuxNs3832 (auxDef_6577 lam a) (· ⊆ Prod.swap ⁻¹' auxDef_6577 (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c)

def auxDef_181 : Prop := ∀ (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (f : aux_sym_3199) (S : Set (ℚ × ℚ)), aux_sym_3472 σ 0 = 0 →
  (∀ z, ev (σ f) z = ev f (aux_sym_3472 σ z)) ∧ Function.Bijective (aux_sym_3472 σ) ∧
  (∀ M : ℤ, 0 < M → ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
    aux_sym_3472 σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ))) ∧
  (AuxNs397 (σ f) → AuxNs397 f) ∧ (polyAlgHomAevalDef_5 (σ f) → polyAlgHomAevalDef_5 f) ∧ (AuxNs5216 (σ f) (aux_sym_3472 σ ⁻¹' S) → AuxNs5216 f S) ∧
  ((∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, aux_sym_3472 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) →
    auxDef_10555 (σ f) S → auxDef_10555 f (aux_sym_3472 σ '' S))

def auxDef_53 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ), AuxNs103 f lam μ → 0 < lam → 0 < a → 1 ≤ aux_sym_199 f lam μ a →
  ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r) → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  AuxNs3832 (auxDef_6577 lam a) (auxDef_10555 f) ∨ AuxNs397 f ∨ (polyAlgHomAevalDef_5 f ∧ aux_sym_199 f lam μ a = 1)

def auxDef_4594 : Prop := auxDef_6153 → auxDef_181 → auxDef_1494 → auxDef_4371 → polyDef_128 → AuxNs4317 → auxDef_13357 → polyDef_87 →
  polyDef_170 → polyDef_41 → auxDef_8658 → auxDef_53

def mvpolyAlgHomDef_18 : Prop := ∀ (f : aux_sym_3199) (n : ℕ) (μ a s : ℚ), AuxNs103 f n μ → 1 ≤ n → s ≠ 0 → ∃ σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199,
  (∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) ∧ AuxNs103 (σ f) n μ ∧
  (aux_decl_391 (σ f) n μ).natTrailingDegree = aux_sym_199 f n μ a ∧ (σ f).degreeOf 0 = f.degreeOf 0 ∧
  (n = 1 → (σ f).totalDegree = f.totalDegree)

def polyDef_90 : Prop := ∀ (f : aux_sym_3199) (q : ℕ) (μ : ℚ) (a : ℝ), AuxNs103 f (1 / q) μ → 1 ≤ q → 0 < a →
  q * aux_sym_199 f (1 / q) μ a ≤ (aux_decl_391 f (1 / q) μ).natDegree

def mvpolyDef_256 (f : aux_sym_3199) (lam : ℚ) : Prop := ∀ S : Set (ℚ × ℚ), AuxNs3832 (AuxNs6656 lam) (· ⊆ S) →
  ((3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ aux_sym_4585 S) → AuxNs3832 (AuxNs6656 lam) (auxDef_10555 f) ∨ AuxNs5216 f S ∨
    (¬ (3 ≤ f.totalDegree ∧ lam ≤ 1) ∧ f.degreeOf 0 ≤ 1)

def mvpolyDef_261 : Prop := ∀ (f : aux_sym_3199) (n : ℕ) (μ a : ℚ) (S : Set (ℚ × ℚ)), AuxNs103 f n μ → 1 ≤ n → AuxNs3832 (auxDef_6577 n a) (· ⊆ S) →
  3 ≤ f.totalDegree → (n = 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ g : aux_sym_3199, AuxNs103 g n μ → (aux_decl_391 g n μ).natTrailingDegree = aux_sym_199 f n μ a → mvpolyDef_256 g n) →
  AuxNs3832 (auxDef_6577 n a) (auxDef_10555 f) ∨ AuxNs5216 f S

def auxDef_4438 : Prop := auxDef_6153 → auxDef_181 → mvpolyAlgHomDef_18 → mvpolyDef_261

def mvpolyPolyDef_29 : Prop := ∀ (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ) (S : Set (ℚ × ℚ)), AuxNs103 f lam μ → 0 < lam → 0 < a →
  1 ≤ aux_sym_199 f lam μ a → AuxNs3832 (auxDef_6577 lam a) (· ⊆ S) → 3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ (g : aux_sym_3199) (n : ℕ) (ν : ℚ), AuxNs103 g n ν → 1 ≤ n → (aux_decl_391 g n ν).natTrailingDegree = aux_sym_199 f lam μ a →
    ((n : ℚ) = lam ∨ aux_sym_199 f lam μ a < (aux_decl_391 f lam μ).natDegree) → mvpolyDef_256 g n) →
  AuxNs3832 (auxDef_6577 lam a) (auxDef_10555 f) ∨ AuxNs5216 f S

def auxDef_4980 : Prop := auxDef_6153 → auxDef_181 → auxDef_8096 → auxDef_53 → mvpolyDef_261 → auxDef_1494 → auxDef_4371 → polyDef_90 →
  mvpolyPolyDef_29

def AuxNs343 : Prop := ∀ (f : aux_sym_3199) (lam : ℚ), f ≠ 0 → 0 < lam → mvpolyDef_256 f lam

def auxDef_1539 : Prop := auxDef_6153 → polyDef_101 → AuxNs2834 → mvpolyDef_5 → mvpolyPolyDef_29 → AuxNs343

def AuxNs305 : Prop := ∀ f : aux_sym_3199, 3 ≤ f.totalDegree → auxDef_10555 f aux_sym_5642 ∨ AuxNs5216 f aux_sym_5642

def auxDef_3454 : Prop := auxDef_6153 → auxDef_1315 → AuxNs2834 → auxDef_181 → mvpolyPolyDef_29 → AuxNs343 → AuxNs305

def auxDef_1902 : Prop := ∀ f : aux_sym_3199, auxDef_10555 f Set.univ ∨ AuxNs5216 f Set.univ

def auxDef_12021 : Prop := auxDef_6153 → auxDef_181 → mvpolyDef_5 → AuxNs305 → auxDef_1902

def AuxNs158 : Prop := ∀ (G : aux_sym_3199) (p q : ℚ[X]), Irreducible G → (0 < p.natDegree ∨ 0 < q.natDegree) →
  aeval ![p, q] G = 0 → ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
    ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def finsetDef_31 : Prop := ∀ f G : aux_sym_3199, Irreducible G → ∃ (E : Finset ℚ) (C : ℝ) (A : ℕ), ∀ z : ℤ × ℤ, val G z = 0 →
  val f z ∉ E → aux_decl_53 z ≤ C * (1 + |(val f z : ℝ)|) ^ A

def polyFinsetCardDef_2 : Prop := ∀ f H : aux_sym_3199, H ≠ 0 → ∃ (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ),
  (∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) ∧ ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val H z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) → (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

def auxDef_1020 : Prop := auxDef_3550 → polyFinsetCardDef_7 → AuxNs158 → finsetDef_31 → polyFinsetCardDef_2

def auxDef_12494 : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), auxDef_12235 f S →
  ¬ Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S}

def auxDef_6588 : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), auxDef_12235 f S → BddBelow (Set.range (val f)) → AuxNs397 f

def auxDef_12869 : Prop := ∀ f : aux_sym_3199, polyAlgHomAevalDef_5 f → ¬ Function.Injective (val f)

def auxDef_7598 : Prop := auxDef_181 → auxDef_12494 ∧ auxDef_6588 ∧ auxDef_12869

def zmodPrimeDef_14 {q : ℕ} (χ : DirichletCharacter ℤ q) (m : ℕ) : Prop :=
  0 < m ∧ ∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)

def auxDef_11916 : Prop := ∀ Δ : ℤ, ¬ IsSquare Δ → ∃ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q ∧ χ ≠ 1 ∧
  ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 ≠ 0 → zmodPrimeDef_14 χ (x ^ 2 - Δ * y ^ 2).natAbs

def logSqrtFinsetDef_2 : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, zmodPrimeDef_14 χ m ∧ (m : ℝ) ≤ Y) → ∑ m ∈ T, (1 / m : ℝ) ≤ C * Real.sqrt (Real.log Y)

def logSqrtFinsetDef : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, zmodPrimeDef_14 χ m ∧ (m : ℝ) ≤ Y) → (T.card : ℝ) ≤ C * Y / Real.sqrt (Real.log Y)

def auxDef_3042 : Prop := logSqrtFinsetDef_2 → logSqrtFinsetDef

def auxDef_9652 : Prop := ∀ f : aux_sym_3199, AuxNs397 f → LandauFewInternal f

def auxDef_6755 : Prop := polyFinsetCardDef_7 → auxDef_11916 → logSqrtFinsetDef → auxDef_9652

def auxDef_12867 : Prop := ∀ f : aux_sym_3199, LandauFewInternal f → ∃ n : ℕ, (n : ℚ) ∉ Set.range (val f)

def auxDef_3230 : Prop := auxDef_6588 → auxDef_1902 → polyFinsetCardDef_2 → auxDef_9652 → FewIfBelowInternal

def auxDef_4829 : Prop := FewIfBelowInternal → auxDef_12867 → NotOntoNatInternal

def polyFinsetEvalDef : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), S = aux_sym_5642 ∨ S = Set.univ → auxDef_10555 f S →
  (∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
      (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def auxDef_11214 : Prop := polyFinsetCardDef_2 → polyFinsetEvalDef

def polyFinsetEvalDef_6 : Prop := ∀ L : Finset (ℚ[X] × ℚ[X]), ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
  (l.1.eval r, l.2.eval r) ≠ ((x : ℚ), (y : ℚ))

def auxDef_3500 : Prop := auxDef_1902 → polyFinsetEvalDef → polyFinsetEvalDef_6 → auxDef_12494 → auxDef_12869 → auxDef_9652 → auxDef_12867 →
  NoIntPairingInternal

def auxDef_126 (f : aux_sym_3199) : Prop := ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, val f ((x : ℤ), (y : ℤ)) = (e (x, y) : ℚ)

def mvpolyDef_90 : Prop := ∀ f : aux_sym_3199, auxDef_126 f → f.totalDegree ≤ 2

def auxDef_10486 : Prop := AuxNs305 → polyFinsetEvalDef → polyFinsetEvalDef_6 → auxDef_12494 → auxDef_9652 → auxDef_12867 → mvpolyDef_90

def mvpolyDef_182 : Prop := ∀ f : aux_sym_3199, auxDef_126 f → f.totalDegree ≤ 2 →
  ∃ d e g : ℚ, 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def auxDef_13942 : Prop := auxDef_12494 → auxDef_9652 → auxDef_12867 → mvpolyDef_182

def auxDef_4511 : Prop := ∀ (f : aux_sym_3199) (d e g : ℚ), auxDef_126 f → 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g →
  g = 0 ∧ ((d = 3 ∧ e = 1) ∨ (d = 1 ∧ e = 3))

def auxDef_1776 : Prop := mvpolyDef_90 → mvpolyDef_182 → auxDef_4511 → PairingUniqueInternal

structure AuxNs5867 : Prop where
  aux_sym_1072 : auxDef_4602
  aux_sym_10590 : auxDef_6153
  aux_sym_10739 : auxDef_237
  aux_sym_4962 : polyFinsetCardDef_7
  aux_sym_4165 : polyAevalDef_16
  aux_sym_2851 : auxDef_3840
  aux_sym_5540 : auxDef_1368
  aux_sym_5856 : auxDef_12581
  aux_sym_1182 : AuxNs2834
  aux_sym_2817 : mvpolyDef_5
  aux_sym_10443 : auxDef_6374
  aux_sym_1330 : polyFinsetCardDef
  aux_sym_10241 : auxDef_946
  aux_sym_6625 : polyDef_128
  aux_sym_4767 : mvpolyDef_121
  aux_sym_9108 : auxDef_13641
  aux_sym_6626 : auxDef_11168
  aux_sym_6880 : auxDef_10624
  aux_sym_9655 : polyDef_170
  aux_sym_4941 : auxDef_12212
  aux_sym_5714 : mvpolyEvalDef_41
  aux_sym_3796 : auxDef_12629
  aux_sym_7361 : auxDef_8658
  aux_sym_10929 : auxDef_1494
  aux_sym_6192 : auxDef_4371
  transport : auxDef_181
  aux_sym_1788 : auxDef_4594
  aux_sym_9961 : mvpolyAlgHomDef_18
  aux_sym_6122 : polyDef_90
  aux_sym_563 : auxDef_4438
  aux_sym_817 : auxDef_4980
  aux_sym_1235 : auxDef_1539
  aux_sym_8357 : auxDef_3454
  aux_sym_4148 : auxDef_12021
  parameter : AuxNs158
  aux_sym_9341 : finsetDef_31
  aux_sym_4463 : auxDef_1020
  aux_sym_10203 : auxDef_7598
  aux_sym_10690 : auxDef_11916
  aux_sym_2957 : logSqrtFinsetDef_2
  aux_sym_494 : auxDef_3042
  aux_sym_9476 : auxDef_6755
  aux_sym_3271 : auxDef_12867
  aux_sym_832 : auxDef_3230
  aux_sym_4577 : auxDef_4829
  aux_sym_5837 : auxDef_11214
  aux_sym_10734 : polyFinsetEvalDef_6
  aux_sym_10472 : auxDef_3500
  aux_sym_9335 : auxDef_10486
  aux_sym_1925 : auxDef_13942
  aux_sym_4619 : auxDef_4511
  aux_sym_5365 : auxDef_1776

theorem AuxNs5867.aux_sym_1114 (h : AuxNs5867) (J : aux_sym_1891) (K : auxDef_3550) :
    NotOntoNatInternal ∧ FewIfBelowInternal ∧ PairingUniqueInternal ∧ NoIntPairingInternal := by
  have c := h.aux_sym_1072 J
  have d := h.aux_sym_2851 h.aux_sym_4165
  have a := h.aux_sym_5540 h.aux_sym_4165
  have t := h.aux_sym_1788 h.aux_sym_10590 h.transport h.aux_sym_10929 h.aux_sym_6192 h.aux_sym_6625
    (h.aux_sym_10241 c h.aux_sym_10739 h.aux_sym_4962 d) (h.aux_sym_6626 c h.aux_sym_10739 h.aux_sym_4962 d h.aux_sym_4767 h.aux_sym_9108)
    (h.aux_sym_6880 c h.aux_sym_10739 d h.aux_sym_1330) h.aux_sym_9655
    (h.aux_sym_3796 c h.aux_sym_10739 h.aux_sym_1330 (h.aux_sym_4941 c) h.aux_sym_5714) h.aux_sym_7361
  have s := h.aux_sym_817 h.aux_sym_10590 h.transport (h.aux_sym_10443 h.aux_sym_4165) t
    (h.aux_sym_563 h.aux_sym_10590 h.transport h.aux_sym_9961) h.aux_sym_10929 h.aux_sym_6192 h.aux_sym_6122
  have m := h.aux_sym_8357 h.aux_sym_10590 a h.aux_sym_1182 h.transport s
    (h.aux_sym_1235 h.aux_sym_10590 (h.aux_sym_5856 a) h.aux_sym_1182 h.aux_sym_2817 s)
  have w := h.aux_sym_4148 h.aux_sym_10590 h.transport h.aux_sym_2817 m
  have v := h.aux_sym_4463 K h.aux_sym_4962 h.parameter h.aux_sym_9341
  obtain ⟨o₁, o₂, aux_sym_2174⟩ := h.aux_sym_10203 h.transport
  have l := h.aux_sym_9476 h.aux_sym_4962 h.aux_sym_10690 (h.aux_sym_494 h.aux_sym_2957)
  have b := h.aux_sym_832 o₂ w v l
  exact ⟨h.aux_sym_4577 b h.aux_sym_3271, b,
    h.aux_sym_5365 (h.aux_sym_9335 m (h.aux_sym_5837 v) h.aux_sym_10734 o₁ l h.aux_sym_3271)
      (h.aux_sym_1925 o₁ l h.aux_sym_3271) h.aux_sym_4619,
    h.aux_sym_10472 w (h.aux_sym_5837 v) h.aux_sym_10734 o₁ aux_sym_2174 l h.aux_sym_3271⟩

end aux_sym_5167.AuxNs288.AuxNs4518
