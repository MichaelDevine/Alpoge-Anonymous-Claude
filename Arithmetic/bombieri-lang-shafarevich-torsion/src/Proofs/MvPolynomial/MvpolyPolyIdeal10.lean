import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom12
import Proofs.Measure.MeasureMvpolyPoly5

set_option autoImplicit false
noncomputable section
namespace AuxNs3410.aux_sym_5701
open Filter Topology Metric MvPolynomial aux_sym_10583
open Function (Injective Surjective Bijective)
open AuxNs2240.aux_sym_995 (E auxDef_607 aux_sym_10117)

def aux_sym_1908 {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) := {x | I ≤ aux_sym_407 ℂ x}
structure aux_sym_7528 {ι κ : Type} [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) (f : (ι → ℂ) → κ → ℂ)
    (N : ℕ) (w : MvPolynomial κ ℂ) : Prop where
  ne : w ∉ J
  maps : Continuous f ∧ Set.MapsTo f (aux_sym_1908 I) (aux_sym_1908 J)
  card : ∀ x ∈ aux_sym_1908 J, eval x w ≠ 0 → {y ∈ aux_sym_1908 I | f y = x}.Finite ∧ {y ∈ aux_sym_1908 I | f y = x}.ncard = N
  lift : ∀ n a r (s : E n → κ → ℂ), aux_sym_10665 s a r → (∀ z ∈ ball a r, s z ∈ aux_sym_1908 J ∧ eval (s z) w ≠ 0) → ∃ σ : Fin N → E n → ι → ℂ,
    (∀ j, aux_sym_10665 (σ j) a r) ∧ ∀ z ∈ ball a r, Injective (σ · z) ∧ Set.range (σ · z) = {y ∈ aux_sym_1908 I | f y = s z}
  aux_sym_2804 : ∀ P, ∃ Q, (P ∉ I → Q ∉ J) ∧ (∀ y ∈ aux_sym_1908 I, eval y P = 0 → eval (f y) Q = 0) ∧
    ∀ x ∈ aux_sym_1908 J, eval x w ≠ 0 → eval x Q = ∏ᶠ y ∈ {y ∈ aux_sym_1908 I | f y = x}, eval y P
def auxDef_11671 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ))
  (f : κ → MvPolynomial ι ℂ), I.IsPrime → IsIntegrallyClosed (MvPolynomial κ ℂ ⧸ J) → (∀ P, P ∈ J ↔ bind₁ f P ∈ I) →
  (∀ i, ∃ χ : Polynomial (MvPolynomial κ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ f).toRingHom (X i) ∈ I) →
    ∃ N w, 0 < N ∧ aux_sym_7528 I J (fun y k => eval y (f k)) N w
def auxDef_10406 : Prop := (∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] I J (K : Ideal (MvPolynomial μ ℂ)) (f : (ι → ℂ) → κ → ℂ) g N N' w w',
    K.IsPrime → aux_sym_7528 I J f N w → aux_sym_7528 J K g N' w' → ∃ w'', aux_sym_7528 I K (g ∘ f) (N' * N) w'') ∧
  ∀ (ι : Type) [Fintype ι] n I (f : (ι → ℂ) → E n) N w (s : E n → ι → ℂ) z, aux_sym_7528 I ⊥ f N w → eval z w ≠ 0 → ContinuousAt s z →
    (∀ᶠ u in 𝓝 z, s u ∈ aux_sym_1908 I ∧ f (s u) = u) → map s (𝓝 z) = 𝓝[aux_sym_1908 I] s z
variable (S : aux_sym_10109 ℂ)
abbrev t (x : S.ι → ℂ) : E S.n := x ∘ Sum.inl
structure aux_sym_8690 (N e : ℕ) : Prop where
  le : S.d ≤ N ∧ 0 < e
  F : ∀ i, ∃ w, aux_sym_7528 S.I S.I S.aux_sym_387^[i] (N ^ i) w
  T : ∀ i, ∃ w, aux_sym_7528 S.I ⊥ (t S ∘ S.aux_sym_387^[i]) (e * N ^ i) w
  aux_sym_10741 : ∃ C ≥ (1 : ℝ), ∀ i, ∀ y ∈ aux_sym_1908 S.I, ‖y‖ ^ S.d ^ i ≤ C ^ S.d ^ i * ‖t S (S.aux_sym_387^[i] y)‖
def auxDef_10081 : Prop := ∀ S : aux_sym_10109 ℂ, ∃ N e, aux_sym_8690 S N e
def auxDef_3007 (P : aux_sym_10109 ℂ → ℕ → Prop) : Prop := ∀ S N e, aux_sym_8690 S N e → P S N
def aux_sym_10325 (i : ℕ) (a : E S.n) (r : ℝ) {J : Type} (σ : J → E S.n → S.ι → ℂ) : Prop := (∀ j, aux_sym_10665 (σ j) a r) ∧
  ∀ z ∈ ball a r, Injective (σ · z) ∧ ∀ j, σ j z ∈ aux_sym_1908 S.I ∧ t S (S.aux_sym_387^[i] (σ j z)) = z
def AuxStruct76 (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) : Prop := 0 < r ∧ aux_sym_10665 s a r ∧ ∀ z ∈ ball a r, s z ∈ aux_sym_1908 S.I ∧ t S (s z) = z
def aux_sym_10360 : Prop := auxDef_3007 fun S N => ∀ P ∉ S.I, ∃ C : ℝ, ∀ i a (r δ : ℝ) (J : Type) [Fintype J] σ, 0 < δ → δ ≤ r → aux_sym_10325 S i a r σ →
  (∀ j : J, ∃ z ∈ ball a (r - δ), eval (σ j z) P = 0) → (Fintype.card J : ℝ) ≤ C * (N / S.d) ^ i * (r / δ) ^ (2 * S.n)
def aux_sym_5368 : Prop := auxDef_3007 fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, AuxStruct76 S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), 3 * N ^ i ≤ 4 * m ∧ aux_sym_10325 S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32),
    S.aux_sym_387^[i] (σ j z) = s z ∧ ‖σ j z - σ j a‖ ≤ ε ∧ ∀ k ≤ i, eval (S.aux_sym_387^[k] (σ j z)) P ≠ 0
def aux_sym_5668 (Q : S.R) (D : ℝ) : Prop := 1 ≤ D ∧ ∃ K : ℝ, ∃ w ∉ S.I, ∀ x ∈ aux_sym_1908 S.I, eval x w ≠ 0 → ‖eval x Q‖ ≤ K * (1 + ‖x‖) ^ D
def aux_sym_7144 : Prop := auxDef_3007 fun S _ => ∀ (a : E S.n) (ρ R : ℝ), 0 < ρ → ∃ C > (0 : ℝ), ∀ Q D (M : ℝ), aux_sym_5668 S Q D →
  (∀ y ∈ aux_sym_1908 S.I, t S y ∈ ball a ρ → ‖eval y Q‖ ≤ M) → ∀ y₀ ∈ aux_sym_1908 S.I, ‖y₀‖ ≤ R → ‖eval y₀ Q‖ ≤ M * Real.exp (C * D)
def auxDef_2806 : Prop := auxDef_3007 fun S _ => ∃ Δ ∉ S.I, ∀ x ∈ aux_sym_1908 S.I, eval x Δ ≠ 0 → ∀ V ∈ 𝓝[aux_sym_1908 S.I] x, ∀ R : ℝ, ∃ C > (0 : ℝ), ∀ Q D, aux_sym_5668 S Q D →
  ∀ y₀ ∈ aux_sym_1908 S.I, ‖y₀‖ ≤ R → ∃ y ∈ V, y ∈ aux_sym_1908 S.I ∧ ‖eval y₀ Q‖ ≤ ‖eval y Q‖ * Real.exp (C * D)
def auxDef_10267 : Prop := auxDef_3007 fun S N => ∀ w, aux_sym_7528 S.I S.I S.aux_sym_387 N w → ∀ᶠ R : ℝ in atTop, ∃ C > (0 : ℝ), ∀ Q Q' D, aux_sym_5668 S Q D →
  (∀ x ∈ aux_sym_1908 S.I, eval x w ≠ 0 → eval x Q' = ∏ᶠ y ∈ {y ∈ aux_sym_1908 S.I | S.aux_sym_387 y = x}, eval y Q) → aux_sym_5668 S Q' (D * (N / S.d)) ∧
    ∀ y₀ ∈ aux_sym_1908 S.I, ‖y₀‖ ≤ R → ∃ y₁ ∈ aux_sym_1908 S.I, ‖y₁‖ ≤ R ∧ (‖eval y₀ Q‖ * Real.exp (-(C * D))) ^ N ≤ ‖eval y₁ Q'‖
def mvpolyEventuallyFilterDef : Prop := auxDef_3007 fun S N => ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ P : S.R, ∀ y₀ ∈ aux_sym_1908 S.I, ‖y₀‖ ≤ R → ∀ a r s, AuxStruct76 S a r s → ∀ᶠ i in atTop, ∃ z ∈ ball a r,
  {y ∈ aux_sym_1908 S.I | S.aux_sym_387^[i] y = s z}.Finite ∧ (∀ y ∈ aux_sym_1908 S.I, S.aux_sym_387^[i] y = s z → ‖y‖ ≤ R) ∧ ∀ T > (0 : ℝ),
    ({y ∈ aux_sym_1908 S.I | S.aux_sym_387^[i] y = s z ∧ ‖eval y P‖ < ‖eval y₀ P‖ * Real.exp (-(T * (P.totalDegree + 1)))}.ncard : ℝ) * T ≤ C * N ^ i
def auxDef_250 (h : S.R) (i : ℕ) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) (g : E S.n → E S.n) : Prop :=
  aux_sym_10665 g a r ∧ ∀ z ∈ ball a r, g z ∈ ball a' (r' / 8) ∧ S.aux_sym_387^[i] (s' (g z)) = s z ∧ ∀ k ≤ i, eval (S.aux_sym_387^[k] (s' (g z))) h ≠ 0
def AuxNs297 (N : ℕ) (h : S.R) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) : Prop :=
  ∀ π > 0, ∃ c : ℕ, ∃ᶠ i in atTop, π ∣ i ∧ ∃ (m : ℕ) (g : Fin m → E S.n → E S.n), N ^ i ≤ c * m ∧ (∀ j, auxDef_250 S h i a r s a' r' s' (g j)) ∧
    ∀ z ∈ ball a r, Injective (g · z)
def nhdsDistDef : Prop := auxDef_3007 fun S N => ∀ h ∉ S.I, ∃ a r s, AuxStruct76 S a r s ∧ (∀ z ∈ ball a r, s z ≠ 0 ∧ map s (𝓝 z) = 𝓝[aux_sym_1908 S.I] s z) ∧ AuxNs297 S N h a r s a r s
def auxDef_9143 : Prop := ∀ n (a : E n) (r : ℝ) (g : E n → E n), 0 < r → aux_sym_10665 g a r → Set.MapsTo g (ball a r) (ball a (r / 8)) →
  (∀ z ∈ ball a (r / 4), ‖fderiv ℂ g z‖ ≤ 1 / 2 ∧ ∀ z' ∈ ball a (r / 4), ‖g z - g z'‖ ≤ ‖z - z'‖ / 2) ∧ ∃ p ∈ ball a (r / 8), g p = p
def auxDef_4243 : Prop := auxDef_3007 fun S N => ∀ h a r s π g₀ p, AuxStruct76 S a r s → AuxNs297 S N h a r s a r s → 0 < π → auxDef_250 S h π a r s a r s g₀ → p ∈ ball a r → g₀ p = p →
  ∀ q : E S.n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, (∃ i g, auxDef_250 S h (π * i) a r s a r s g ∧ g p = x) → q x = 0) → q =ᶠ[𝓝 p] 0
def auxDef_6280 : Prop := auxDef_10081 → nhdsDistDef → auxDef_9143 → auxDef_8735 → auxDef_4243 → aux_sym_10117

end AuxNs3410.aux_sym_5701
