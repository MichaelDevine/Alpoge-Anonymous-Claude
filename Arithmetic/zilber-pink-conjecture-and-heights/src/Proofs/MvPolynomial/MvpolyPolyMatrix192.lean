import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475
open MvPolynomial Complex Matrix
open scoped Real Classical

abbrev V (a : ℕ) := Fin a → ℂ
abbrev aux_sym_9930 (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def aux_sym_6279 (ρ : ℝ) (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ}
def AuxStruct101 (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1}
section
variable {s a m r : ℕ} (ζ : V s) (R : ℕ)
def aux_sym_4942 {κ : Type} (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin s ⊕ κ) ℤ, aux_sym_1601 R P ∧ Q = aeval (Sum.elim (fun i => C (ζ i)) X) P
structure AuxNs4220 (F : ℕ → ℕ) : Prop where
  aux_sym_8744 : AuxStruct114 F
  up : s ≤ F 0 ∧ ∀ i, ‖ζ i‖ ≤ F 0
  lo : ∀ R (P : MvPolynomial (Fin s) ℤ), aux_sym_1601 R P → aeval ζ P ≠ 0 → 1 ≤ F R * ‖aeval ζ P‖
def aux_sym_9214 (S : Set (V a)) (f : V a → ℂ) : Prop :=
  ∃ Q : MvPolynomial (Option (Fin a)) ℂ, aux_sym_4942 ζ R Q ∧ Q ≠ 0 ∧ ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0
def aux_sym_360 (S : Set (V a)) (f : V a → V m) (g : V a → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ R ∧ ∀ x ∈ S, g x = eval (f x) P
def aux_sym_4937 (S : Set (V a)) (f : V a → V m) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ i j, aux_sym_360 R S f fun x => fderiv ℂ f x (Pi.single j 1) i
def aux_sym_567 (ρ : ℝ) (φ : V a → V r) : Prop := a ≤ R ∧ r ≤ R ∧ ∃ m ≤ R, ∃ f : V a → V m, aux_sym_4937 R (aux_sym_6279 ρ a) f ∧
  (∀ i, aux_sym_9214 ζ R (aux_sym_6279 ρ a) (f · i)) ∧ ∀ k, ∃ i, ∀ x ∈ aux_sym_6279 ρ a, φ x k = f x i
def AuxNs204 (ρ : ℝ) (φ : V a → V r) : Prop := aux_sym_567 ζ R ρ φ ∧ ∀ x ∈ aux_sym_6279 ρ a, Function.Injective (fderiv ℂ φ x)
def AuxNs2555 (S : Set (V r)) (Q : ∀ a, (V a → V r) → Prop) : Prop := ∃ N ≤ R, ∃ (a : Fin N → ℕ) (φ : ∀ i, V (a i) → V r),
  (∀ i, AuxNs204 ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∀ p ∈ S, ∃ i, ∃ x ∈ AuxStruct101 (a i), φ i x = p
def auxDef_5809 (a : ℕ) (φ : V a → V r) : Prop := ∀ Q : MvPolynomial (Fin r) ℂ, aux_sym_4942 ζ R Q →
  (∀ x ∈ aux_sym_6279 1000 a, eval (φ x) Q = 0) ∨ ∀ x ∈ aux_sym_6279 1000 a, eval (φ x) Q ≠ 0
def mono (M : Matrix (Fin a) (Fin a) ℕ) (w : V a) : V a := fun j => ∏ i, w i ^ M j i
def aux_sym_347 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : Polynomial ℂ :=
  aeval (fun o => o.elim Polynomial.X fun i => Polynomial.C (p i)) Q
end
def aux_sym_7508 (k : ℕ) (P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop) : Prop := ∀ s (ζ : V s) F R, AuxNs4220 ζ F → aux_sym_6058 R → P ζ R (F^[k] R)

def auxDef_768 : Prop := aux_sym_7508 2 fun ζ R R' => ∀ a m ρ (g : V a → V m) (h : V a → ℂ) (Q : MvPolynomial (Option (Fin m)) ℂ), a ≤ R → m ≤ R →
  AnalyticOnNhd ℂ g (aux_sym_6279 ρ a) → AnalyticOnNhd ℂ h (aux_sym_6279 ρ a) → (∀ i, aux_sym_9214 ζ R (aux_sym_6279 ρ a) (g · i)) → aux_sym_4942 ζ R Q →
  (∀ x ∈ aux_sym_6279 ρ a, (aux_sym_347 Q (g x)).eval (h x) = 0) → (∃ x ∈ aux_sym_6279 ρ a, aux_sym_347 Q (g x) ≠ 0) → aux_sym_9214 ζ R' (aux_sym_6279 ρ a) h
def auxDef_10406 : Prop := aux_sym_7508 4 fun ζ R R' => ∀ a r ρ (φ : V a → V r), aux_sym_567 ζ R ρ φ → AnalyticOnNhd ℂ φ (aux_sym_6279 ρ a) ∧
  (∀ R₁ ρ₁, R ≤ R₁ → ρ₁ ≤ ρ → aux_sym_567 ζ R₁ ρ₁ φ) ∧
  (∀ a' ρ' (ψ : V a' → V a), aux_sym_567 ζ R ρ' ψ → Set.MapsTo ψ (aux_sym_6279 ρ' a') (aux_sym_6279 ρ a) → aux_sym_567 ζ R' ρ' (φ ∘ ψ)) ∧
  (∀ r' (φ' : V a → V r'), aux_sym_567 ζ R ρ φ' → aux_sym_567 ζ R' ρ fun x => Fin.append (φ x) (φ' x)) ∧
  ∀ r' ≤ R, ∀ (h : V a → V r') (Q : Fin r' → MvPolynomial (Option (Fin r)) ℂ), AnalyticOnNhd ℂ h (aux_sym_6279 ρ a) →
    (∀ i, aux_sym_4942 ζ R (Q i) ∧ ∀ x ∈ aux_sym_6279 ρ a, (aux_sym_347 (Q i) (φ x)).eval (h x i) = 0 ∧ (aux_sym_347 (Q i) (φ x)).derivative.eval (h x i) ≠ 0) →
      aux_sym_567 ζ R' ρ h
def auxDef_2474 : Prop := aux_sym_7508 2 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (aux_sym_6279 1000 a) → aux_sym_9214 ζ R (aux_sym_6279 1000 a) f →
  ∀ x ∈ aux_sym_6279 900 a, ‖f x‖ * ∏ j, ‖x j‖ ^ R ≤ R'
def auxDef_6868 : Prop := aux_sym_7508 3 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (aux_sym_6279 1000 a) → aux_sym_9214 ζ R (aux_sym_6279 1000 a) f →
  (∀ x ∈ aux_sym_6279 1000 a, f x ≠ 0) → ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ R') ∧
    ∀ x ∈ aux_sym_6279 800 a, ‖f x‖ ≤ R' * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ R' * ‖f x‖
def auxDef_11092 : Prop := ∀ a (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (aux_sym_6279 3 a) → (∀ x ∈ aux_sym_6279 3 a, ‖f x‖ ≤ B) →
  ∀ x ∈ aux_sym_6279 2 a, ∀ y ∈ aux_sym_6279 2 a, ‖f x - f y‖ ≤ a * B * ‖x - y‖
def auxDef_9991 : Prop := aux_sym_7508 1 fun ζ R R' => ∀ a ≤ R, AuxNs2555 ζ R' (AuxStruct101 a) fun a' ψ =>
  Set.MapsTo ψ (aux_sym_6279 1000 a') (aux_sym_6279 (1 + 1 / R) a) ∧ ∀ x ∈ aux_sym_6279 1000 a', ∀ y ∈ aux_sym_6279 1000 a', ‖ψ x - ψ y‖ ≤ 1 / R
def auxDef_6686 : Prop := aux_sym_7508 1 fun ζ R R' => ∀ a ≤ R, (∀ (M : Matrix (Fin a) (Fin a) ℕ) ρ, (∀ i j, M i j ≤ R) →
    (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 → AuxNs204 ζ R' ρ (mono M)) ∧
  ∀ Γ : Finset (Fin a → ℤ), Γ.card ≤ R → (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) → ∃ 𝒜 : Finset (Matrix (Fin a) (Fin a) ℕ), 𝒜.card ≤ R' ∧
    (∀ M ∈ 𝒜, (∀ i j, M i j ≤ R') ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0) ∧ ∀ x ∈ AuxStruct101 a, ∃ M ∈ 𝒜, ∃ w ∈ AuxStruct101 a, mono M w = x
def auxDef_3720 : Prop := aux_sym_7508 2 fun ζ R R' => ∀ r ≤ R, ∀ Q : MvPolynomial (Option (Fin r)) ℂ, aux_sym_4942 ζ R Q → ∀ p p' : V r,
  (∀ P, aux_sym_4942 ζ R' P → (eval p P = 0 ↔ eval p' P = 0)) →
    (aux_sym_347 Q p).degree = (aux_sym_347 Q p').degree ∧ (aux_sym_347 Q p).roots.toFinset.card = (aux_sym_347 Q p').roots.toFinset.card
def auxDef_1136 : Prop := ∀ (a d k : ℕ) (ρ : ℝ) (P : V a → Polynomial ℂ), 0 < ρ → (∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) (aux_sym_6279 (ρ ^ d.factorial) a)) →
  (∀ x ∈ aux_sym_6279 (ρ ^ d.factorial) a, (P x).degree = d ∧ (P x).roots.toFinset.card = k) → ∃ r : V a → V k, AnalyticOnNhd ℂ r (aux_sym_6279 ρ a) ∧
    ∀ w ∈ aux_sym_6279 ρ a, Function.Injective (r w) ∧ ∀ Y, (P (w ^ d.factorial)).eval Y = 0 ↔ Y ∈ Set.range (r w)
def auxDef_11671 : Prop := aux_sym_7508 60 fun ζ R R' => ∀ a k (r : V a → V k), aux_sym_567 ζ R 1000 r → (∀ x ∈ aux_sym_6279 1000 a, Function.Injective (r x)) →
  AuxNs2555 ζ R' {p : V (a + 1) | Fin.tail p ∈ AuxStruct101 a ∧ p 0 ∉ Set.range (r (Fin.tail p))} fun a' ψ =>
    ∀ w ∈ aux_sym_6279 1000 a', Fin.tail (ψ w) ∈ aux_sym_6279 1000 a ∧ ψ w 0 ∉ Set.range (r (Fin.tail (ψ w)))
def auxDef_10267 : Prop := ∀ s (ζ : V s) F R R₁ r, AuxNs4220 ζ F → aux_sym_6058 R → r ≤ R → F^[5] R ≤ R₁ →
  AuxNs2555 ζ R₁ (Set.univ : Set (V r)) (auxDef_5809 ζ (F^[5] R)) → AuxNs2555 ζ (F^[110] R₁) (Set.univ : Set (V (r + 1))) (auxDef_5809 ζ R)
def auxDef_8050 : Prop := ∀ s (ζ : V s) F R r, AuxNs4220 ζ F → aux_sym_6058 R → r ≤ R → AuxNs2555 ζ (F^[115 * r] R) (Set.univ : Set (V r)) (auxDef_5809 ζ R)
def auxDef_3632 : Prop := ∀ s (ζ : V s), ∃ F, AuxNs4220 ζ F
def auxDef_2454 : Prop := ∀ s (ζ : V s) R, aux_sym_6058 R → s ≤ R → (∀ i, aux_sym_1701 R (ζ i)) → AuxNs4220 ζ fun t => A 10 (t + R)

def aux_sym_2849 (η : ℝ) (a : ℕ) : Set (V a) := {z | ∀ j, -η < (z j).im}
def aux_sym_8115 (a : ℕ) : Set (V a) := {z | ∀ j, |(z j).re| < 1 ∧ -(1 / 4) < (z j).im}
def aux_sym_2758 {a : ℕ} (z : V a) : V a := fun j => exp (2 * π * I * z j)
def polyComplexDerivDef_3 (N : ℕ) (p : ℕ → Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range N, (p i).eval z * iteratedDeriv i g z
def aux_sym_605 : Prop := ∀ n K : ℕ, ∃ p : ℕ → Polynomial ℂ, (∀ i, (p i).natDegree ≤ n) ∧
  (∀ q : Polynomial ℂ, q.natDegree < n → ∀ z, polyComplexDerivDef_3 (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
  ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
    (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[n] g z = 0) →
    (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
    ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖polyComplexDerivDef_3 (n * (K + 2) + 1) p g z‖ ≤ aux_sym_8248 3 (n + K + 9) * B ∧
      ‖deriv (polyComplexDerivDef_3 (n * (K + 2) + 1) p g) z‖ ≤ aux_sym_8248 3 (n + K + 9) * B * Real.exp (-π * z.im)
def AuxNs3054 : Prop := ∀ a L (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (aux_sym_2849 (3 / 4) a) →
  (∀ z ∈ aux_sym_2849 (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ aux_sym_2849 (1 / 2) a, ‖f z - eval (aux_sym_2758 z) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L
abbrev aux_sym_3528 (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
structure AuxNs462 (R : ℕ) {a n q : ℕ} (G : V a → aux_sym_3528 n q) (G' : V a → aux_sym_3528 q n) (T : Fin a → aux_sym_9930 n) : Prop where
  dim : a ≤ R ∧ n ≤ R ∧ q ≤ R
  aux_sym_5420 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (aux_sym_2849 (3 / 4) a) ∧ AnalyticOnNhd ℂ (G' · k i) (aux_sym_2849 (3 / 4) a)
  aux_sym_3790 : ∀ j, (T j - 1) ^ 3 = 0 ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ i k, ‖T j i k‖ ≤ R
  aux_sym_5201 : ∀ z ∈ aux_sym_2849 (3 / 4) a, G z * G' z = 1 ∧ ∀ j, G (z + Pi.single j 1) = T j * G z ∧ G' (z + Pi.single j 1) * T j = G' z
  aux_sym_8744 : ∀ z ∈ aux_sym_2849 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → ∀ i k,
    ‖G z i k‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1)) ∧ ‖G' z k i‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))
def aux_sym_10109 (R : ℕ) {a n q m : ℕ} (f : V a → V m) (G : V a → aux_sym_3528 n q) : Prop := ∀ j, ∃ Ω : V a → aux_sym_9930 q,
  (∀ i k, aux_sym_360 R (aux_sym_2849 (3 / 4) a) f (Ω · i k)) ∧ ∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ i k, fderiv ℂ (G · i k) z (Pi.single j 1) = (G z * Ω z : aux_sym_3528 n q) i k
def auxDef_9806 : Prop := ∀ R a n q m (f : V a → V m) (G : V a → aux_sym_3528 n q) G' T, aux_sym_6058 R → AuxNs462 R G G' T → aux_sym_4937 R (aux_sym_2849 (3 / 4) a) f → aux_sym_10109 R f G →
  (∀ j, aux_sym_360 R (aux_sym_2849 (3 / 4) a) f (· j) ∧ aux_sym_360 R (aux_sym_2849 (3 / 4) a) f (aux_sym_2758 · j) ∧ aux_sym_360 R (aux_sym_2849 (3 / 4) a) f fun z => (aux_sym_2758 z j)⁻¹) →
  ∃ B : V a → aux_sym_3528 q n, (∀ i k, aux_sym_360 (A 1 R) (aux_sym_2849 (3 / 4) a) f (B · i k)) ∧ ∀ z ∈ aux_sym_8115 a, ∀ i k, ‖(G z * B z - 1 : aux_sym_9930 n) i k‖ ≤ 1 / (2 * n) ∧
    ∀ j, ‖fderiv ℂ (fun w => (G w * B w : aux_sym_9930 n) i k) z (Pi.single j 1)‖ ≤ A 1 R * Real.exp (-π * (z j).im)

end aux_sym_4729.AuxNs475
