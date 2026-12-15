import Proofs.CoreArithmetic.GenusSmooth2
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticPred8
import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

section
variable {k d : ℕ}

def coeff_tot_deg_le_of_abs_lem {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : CoreArithmeticNs30 k → R) (φ f : S) : S :=
  f ^ k - φ ^ (k + 1) + ∑ p : CoreArithmeticNs30 k, c p • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ))

def CoreArithmeticEchelonNs (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) : Prop :=
  (∀ y ∈ A, y.order ≤ 0) ∧ {j : ℕ | ∀ y ∈ A, y.order ≠ -j}.encard = γ

def SchemesCurvesNs520 (A B : Subalgebra ℂ ℂ⸨X⸩) : Prop := ∀ y, y ∈ B ↔ IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A

variable {A : Subalgebra ℂ ℂ⸨X⸩}

def LinearRecurrenceNs4 (φ : A) (b : Fin k → A) : Prop := ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a

def matrix_linear_nonempty_lem_12 (φ : A) (T : ℂ) : Set (A →ₐ[ℂ] ℂ) := {x | x φ = T}

def matrixMatrixDef_4 (φ : A) (h : Fin k → A) (T : ℂ) : ℂ := (Matrix.of fun a a' => ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x (h a) * x (h a')).det

def CoreArithmeticNs946 (k : ℕ) (φ : A) (D : ℂ[X]) : Prop := ∃ (b : Fin k → A) (c : ℂ), LinearRecurrenceNs4 φ b ∧ c ≠ 0 ∧
  ∀ᶠ T in cofinite, matrixMatrixDef_4 φ b T = c * D.eval T

def MatrixLinearNs1476 (φ f : A) (u : Plane k d) : Prop :=
  CoreArithmeticEchelonNs2 k φ.1 ∧ CoreArithmeticEchelonNs2 (k + 1) f.1 ∧ coeff_tot_deg_le_of_abs_lem u.1 φ f = 0 ∧ CoreArithmeticNs946 k φ (coeff_le_lem_2 u.2)

def shift {R : Type} [CommRing R] {g : ℕ} (C : CoreArithmeticNs2430 R g) (k : ℕ) (a : Fin k → R) : R⸨X⸩ := C.f k + ∑ j, a j • C.f j

end

def LinearRecurrenceNs64 : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (C : CoreArithmeticNs2430 R g), C.CoreArithmeticModelNs →
  (∀ y, y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f)) ∧
  (∀ y ∈ C.ring, ∀ m : ℕ, (∀ n < -(m : ℤ), y.coeff n = 0) → y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) ∧
  (∀ (j : ℕ) (n : ℤ), n < -(j : ℤ) → n ≤ -(2 * g : ℕ) → (C.f j).coeff n = 0) ∧
  (∀ k ≥ 2 * g, ∀ y, (y ∈ C.ring ∧ CoreArithmeticEchelonNs2 k y) ↔ ∃ a, y = shift C k a) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).CoreArithmeticModelNs ∧ ∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring

def IsSubmoduleCoeffIffPred2 : Prop := (∀ (g : ℕ) (C : CoreArithmeticNs2430 ℂ g), C.CoreArithmeticModelNs → CoreArithmeticEchelonNs C.ring g) ∧ ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ),
  CoreArithmeticEchelonNs A γ → (∀ j ≥ 2 * γ, ∃ y ∈ A, CoreArithmeticEchelonNs2 j y) ∧
  (γ = 0 → ∃ T, CoreArithmeticEchelonNs2 1 T ∧ A = Algebra.adjoin ℂ {T}) ∧
  (∀ A' ≤ A, ∀ δ : ℕ, Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ →
    CoreArithmeticEchelonNs A' (γ + δ) ∧ ∀ y ∈ A, ∃ y' ∈ A', ∀ n : ℤ, n ≤ -(2 * (γ + δ) : ℕ) → (y - y').coeff n = 0) ∧
  ∃ B γ', SchemesCurvesNs520 A B ∧ A ≤ B ∧ CoreArithmeticEchelonNs B γ' ∧ IsIntegrallyClosed B ∧ (IsIntegrallyClosed A ↔ B = A)

def IsSeparableNatDegEventuallyPred : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), CoreArithmeticEchelonNs A γ → 0 < k → CoreArithmeticEchelonNs2 k φ.1 →
  CoreArithmeticEchelonNs2 (k + 1) f.1 → (∃ b : Fin k → A, LinearRecurrenceNs4 φ b) ∧ (∃! c : CoreArithmeticNs30 k → ℂ, coeff_tot_deg_le_of_abs_lem c φ f = 0) ∧
  (∀ T, (matrix_linear_nonempty_lem_12 φ T).Finite) ∧ ∀ (d : ℕ) (u : Plane k d), coeff_tot_deg_le_of_abs_lem u.1 φ f = 0 → (∀ᶠ T in cofinite, (u.F T).Separable) ∧
    ∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k ∧ ((u.F T).Separable → BijOn (fun x => x f) (matrix_linear_nonempty_lem_12 φ T) ((u.F T).rootSet ℂ))

def CoreArithmeticNs412 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), CoreArithmeticEchelonNs A γ → 0 < k → CoreArithmeticEchelonNs2 k φ.1 →
  CoreArithmeticEchelonNs2 (k + 1) f.1 → (∃! D : ℂ[X], D.Monic ∧ CoreArithmeticNs946 k φ D) ∧
  (∀ (b h : Fin k → A) (M : Matrix (Fin k) (Fin k) ℂ[X]) (T : ℂ), (∀ a, h a = ∑ a', aeval φ (M a a') * b a') →
    matrixMatrixDef_4 φ h T = M.det.eval T ^ 2 * matrixMatrixDef_4 φ b T) ∧
  (∀ D (b : Fin k → A), CoreArithmeticNs946 k φ D → LinearRecurrenceNs4 φ b → ∃ c ≠ (0 : ℂ), ∀ T, (matrix_linear_nonempty_lem_12 φ T).ncard = k → matrixMatrixDef_4 φ b T = c * D.eval T) ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ' : ℕ) (i : A ≤ B) (D D' : ℂ[X]), CoreArithmeticEchelonNs B γ' → D.Monic → D'.Monic → CoreArithmeticNs946 k φ D →
    CoreArithmeticNs946 k (Subalgebra.inclusion i φ) D' → ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧
      ∀ y ∈ B, aeval φ.1 η * y ∈ A

def CombinatoricsGraphNs40 : Prop := ∀ (g k : ℕ) (R : Type) [CommRing R] (C : CoreArithmeticNs2430 R g) (φ : R⸨X⸩), C.CoreArithmeticModelNs → 0 < k → φ ∈ C.ring →
  CoreArithmeticEchelonNs2 k φ → ∃ χ : R[X], χ.Monic ∧ (∀ y ∈ C.ring, ∃ q : Fin k → R[X],
    aeval φ χ * y = ∑ a, aeval φ (q a) * C.f (2 * g + a)) ∧ ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring)
      (b : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]), φ'.1 = φ.map ρ → LinearRecurrenceNs4 φ' b →
      (∀ a : Fin k, (C.map ρ).f (2 * g + a) = ∑ a', aeval φ'.1 (M a a') * (b a').1) →
        (χ.map ρ).natDegree = g ∧ ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ

def PolynomialRingsWeightedNs : Prop := ∀ k m : ℕ, 0 < k → ∃ c ≠ (0 : ℤ), ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ f : A) (h : Fin k → A),
  CoreArithmeticEchelonNs A γ → CoreArithmeticEchelonNs2 k φ.1 → CoreArithmeticEchelonNs2 (k + 1) f.1 → (∀ a : Fin k, CoreArithmeticEchelonNs2 (m + a) (h a).1) → ∃ D : ℂ[X], D.Monic ∧
    D.natDegree + 1 = 2 * m + k ∧ ∀ T, (matrix_linear_nonempty_lem_12 φ T).ncard = k → matrixMatrixDef_4 φ h T = c * D.eval T

def IsPolyExistsPred22 : Prop := ∀ g k d : ℕ, 0 < k → d + 1 = 2 * g + k → ∃ c ≠ (0 : ℤ), ∀ (R : Type) [CommRing R] (C : CoreArithmeticNs2430 R g)
  (φ f : R⸨X⸩), C.CoreArithmeticModelNs → φ ∈ C.ring → f ∈ C.ring → CoreArithmeticEchelonNs2 k φ → CoreArithmeticEchelonNs2 (k + 1) f → ∃ (e : CoreArithmeticNs30 k → R) (D : R[X]),
    ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring), φ'.1 = φ.map ρ → f'.1 = f.map ρ → ∃ u : Plane k d, MatrixLinearNs1476 φ' f' u ∧
      u.1 = ρ ∘ e ∧ D.map ρ = Polynomial.C (c : ℂ) * coeff_le_lem_2 u.2

def IsSeparableExistsPred8 : Prop := ∀ g k d : ℕ, 0 < k → ∃ c ≠ (0 : ℂ), ∀ (R : Type) [CommRing R] (C : CoreArithmeticNs2430 R g) (φ f : R⸨X⸩)
  (h : Fin k → R⸨X⸩), C.CoreArithmeticModelNs → φ ∈ C.ring → f ∈ C.ring → CoreArithmeticEchelonNs2 k φ → CoreArithmeticEchelonNs2 (k + 1) f → (∀ a, h a ∈ C.ring) →
  ∃ (I E : R[X]) (P : Fin k → Fin k → R[X]), ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring) (h' : Fin k → (C.map ρ).ring)
    (u : Plane k d), φ'.1 = φ.map ρ → f'.1 = f.map ρ → (∀ a, (h' a).1 = (h a).map ρ) → MatrixLinearNs1476 φ' f' u → ∀ T,
      (u.F T).Separable → matrixMatrixDef_4 φ' h' T = (coeff_le_lem_2 u.2).eval T * (c * I.eval₂ ρ T) ^ 2 ∧ E.eval₂ ρ T ≠ 0 ∧
        ∀ x ∈ matrix_linear_nonempty_lem_12 φ' T, ∀ a, E.eval₂ ρ T * x (h' a) = ∑ i, (P a i).eval₂ ρ T * x f' ^ (i : ℕ)

def AbelianHeightsStateNs : Prop := ∀ (g : ℕ) (P : Type) [Nonempty P] (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → CoreArithmeticNs2430 ℂ g),
  (∀ p, (C p).CoreArithmeticModelNs ∧ (C p).card_le_of_prime_lem_16 = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → ∃ C₀ : CoreArithmeticNs2430 S g, C₀.CoreArithmeticModelNs ∧
    ∀ p, C₀.map ((Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom) = C p

def LinearRecurrenceNs78 : Prop := ∀ (g k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → CoreArithmeticNs2430 ℂ g)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (C p).CoreArithmeticModelNs ∧ (C p).card_le_of_prime_lem_16 = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ u : P → Plane k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
    (fun p => (coeff_le_lem_2 (u p).2).discr) ∈ S ∧ ∀ p (φ f : (C p).ring), φ.1 = shift (C p) k (a p) →
      f.1 = shift (C p) (k + 1) (a' p) → ∀ v, MatrixLinearNs1476 φ f v ↔ v = u p

def MatrixLinearNs2736 : Prop := ∀ (k d : ℕ) (κ : ℂ) (u : Plane k d), κ ≠ 0 → 0 < k →
  ((coeff_le_lem_2 (u.tensorLiouvilleDef_6 κ).2).Separable ↔ (coeff_le_lem_2 u.2).Separable) ∧ ((u.tensorLiouvilleDef_6 κ).PolynomialRingsNs74 ↔ u.PolynomialRingsNs74) ∧
  ∀ (A A' : Subalgebra ℂ ℂ⸨X⸩) (Φ : A ≃ₐ[ℂ] A') (φ f : A) (φ' f' : A'), CoreArithmeticEchelonNs2 k φ.1 → CoreArithmeticEchelonNs2 (k + 1) f.1 →
    Φ φ = κ ^ k • φ' → Φ f = κ ^ (k + 1) • f' → MatrixLinearNs1476 φ' f' u → MatrixLinearNs1476 φ f (u.tensorLiouvilleDef_6 κ)

def tensorLiouvilleDef_92 {k d : ℕ} (u : Plane k d) (Δ : MvPolynomial (Fin 1) ℂ) : MatrixLinearNs626 (ℂ × ℂ) 1 := ⟨u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, fun z _ => z.1, Δ⟩

def IsCoeffNeZeroPred : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : Plane k d), CoreArithmeticEchelonNs B γ → 0 < k →
  CoreArithmeticEchelonNs2 k φ.1 → CoreArithmeticEchelonNs2 (k + 1) f.1 → coeff_tot_deg_le_of_abs_lem u.1 φ f = 0 → IsIntegrallyClosed B →
  ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), (tensorLiouvilleDef_92 u Δ).IsMvpolyPolyAbsNeZeroPred2 ∧ (tensorLiouvilleDef_92 u Δ).deg_ne_lem = k ∧
    (∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z φ = z.1 ∧ x z f = z.2) ∧ (∀ y, (∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z y = 0) → y = 0) ∧
    ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, h z = x z y) ↔
      (tensorLiouvilleDef_92 u Δ).MatrixLinearNs1264 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r), ‖h z‖ ≤ M

def IsNcardEventuallyPred : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : Plane k d) (D : ℂ[X]) (β : ℂ), CoreArithmeticEchelonNs B γ →
  0 < k → CoreArithmeticEchelonNs2 k φ.1 → CoreArithmeticEchelonNs2 (k + 1) f.1 → coeff_tot_deg_le_of_abs_lem u.1 φ f = 0 → IsIntegrallyClosed B → CoreArithmeticNs946 k φ D →
  u.IsCardEventuallyPred2 β (matrix_linear_nonempty_lem_12 φ β).ncard ∧ D.rootMultiplicity β + (matrix_linear_nonempty_lem_12 φ β).ncard = k ∧ ∀ x ∈ matrix_linear_nonempty_lem_12 φ β, ∀ x' ∈ matrix_linear_nonempty_lem_12 φ β, x ≠ x' →
    ∀ (h : Fin k → B), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - x (h a)‖ < ε ∧ ‖w' (h a) - x' (h a)‖ < ε

def IsSeparableNcardIffPred : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : A) (u : Plane k d), CoreArithmeticEchelonNs A γ → 0 < k →
  MatrixLinearNs1476 φ f u → (u.PolynomialRingsNs74 ↔ IsIntegrallyClosed A) ∧ ((coeff_le_lem_2 u.2).Separable → u.CoreArithmeticNs3170) ∧
    (IsIntegrallyClosed A → (∀ β, k ≤ (matrix_linear_nonempty_lem_12 φ β).ncard + 1) → u.CoreArithmeticNs3170)

def MvpolyPolyCoeffStruct46 : Prop := ∀ (ι V : Type) [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (K₀ : Subfield ℂ)
  (K₁ : IntermediateField K₀ ℂ) (W : Set V) (s : Finset ι) (i₀ : ι) (a : s → ℂ) (c : ℕ), AlgebraicIndependent K₀ a →
  (∀ w ∈ W, ∀ i, e.repr w i ∈ K₁) → Algebra.trdeg K₀ K₁ < c → c ≤ Module.rank ℂ (V ⧸ Submodule.span ℂ W) →
  Submodule.span ℂ W ⊔ Submodule.span ℂ (e '' s) = ⊤ → e i₀ + ∑ i : s, a i • e i ∉ Submodule.span ℂ W

def CoreArithmeticNs126 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A) (β : ℂ), LinearRecurrenceNs4 φ b →
  IsIntegrallyClosed A → (∀ x x' : A →ₐ[ℂ] ℂ, Module.rank ℂ (A ⧸ RingHom.ker x ^ 3) = 3 ∧
    Module.rank ℂ (A ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = 4) ∧ ((matrix_linear_nonempty_lem_12 φ β).ncard + 1 < k → ∃ x x' : A →ₐ[ℂ] ℂ,
      φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 3 ∨ φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2)

def IsNcardExistsPred32 : Prop := ∀ (g k : ℕ) (C : CoreArithmeticNs2430 ℂ g), C.CoreArithmeticModelNs → IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k →
  ∃ φ : C.ring, CoreArithmeticEchelonNs2 k φ.1 ∧ ∀ β, k ≤ (matrix_linear_nonempty_lem_12 φ β).ncard + 1

def IsSubmoduleAbsExistsPred10 : Prop := ∀ (g : ℕ) (A : Subalgebra ℂ ℂ[X]), Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g →
  {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton → ∃ t : ℂ, ∀ j ≥ 2 * g, (X - C t) ^ j ∈ A

def IsAbsEqZeroPred18 (A B : Subalgebra ℂ ℂ⸨X⸩) : Set (A →ₐ[ℂ] ℂ) := {x | ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → x y = 0}

def SchemesCurvesNs322 : Prop := ∀ (g k : ℕ) (C : CoreArithmeticNs2430 ℂ g) (B : Subalgebra ℂ ℂ⸨X⸩), C.CoreArithmeticModelNs → SchemesCurvesNs520 C.ring B →
  2 * g + 2 ≤ k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
    φ.1 = shift C k a → InjOn (fun x => x φ) (IsAbsEqZeroPred18 C.ring B)

def ComplexAnalyticStruct8 {g k d : ℕ} (C : ℂ → CoreArithmeticNs2430 ℂ g) (a : Fin k → ℂ) (u : ℂ → Plane k d) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧
    (C s).CoreArithmeticModelNs ∧ ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → MatrixLinearNs1476 φ f (u s)

def Frames2 : Prop := ∀ (g k d : ℕ) (C : ℂ → CoreArithmeticNs2430 ℂ g) (a : Fin k → ℂ) (u : ℂ → Plane k d) (β : ℂ) (φ f : (C 0).ring),
  0 < k → 2 * g ≤ k → ComplexAnalyticStruct8 C a u → φ.1 = shift (C 0) k a → f.1 = (C 0).f (k + 1) →
  ∃ (b : ℂ × ℂ × ℂ → Fin k → ℂ) (h : Fin k → (C 0).ring), Plane.IsFrame u β b ∧
    ∀ w : (C 0).ring →ₐ[ℂ] ℂ, ((u 0).F (w φ)).Separable → ∀ i, b (0, w φ, w f) i = w (h i)

def MatrixLinearNs1498 : Prop := ∀ (g k d : ℕ) (C : ℂ → CoreArithmeticNs2430 ℂ g) (a : Fin k → ℂ) (u : ℂ → Plane k d) (B : Subalgebra ℂ ℂ⸨X⸩), 0 < k →
  2 * g ≤ k → d + 1 = 2 * g + k → ComplexAnalyticStruct8 C a u → SchemesCurvesNs520 (C 0).ring B →
  (∀ φ : (C 0).ring, φ.1 = shift (C 0) k a → InjOn (fun x => x φ) (IsAbsEqZeroPred18 (C 0).ring B)) → Plane.IsLinearRecurrenceEqPred132 u → (C 0).ArtinGaloisNs2700

def IsArtinGaloisIffPred84 : Prop := ∀ (g k d N : ℕ) (e : ℤ) (C C' : ℂ → CoreArithmeticNs2430 ℂ g) (a : Fin k → ℂ) (y : ℂ → Plane k d),
  2 * g + 2 ≤ k → d + 1 = 2 * g + k → IsModel C N e C' → ¬ (C' 0).ArtinGaloisNs2700 → (∀ s, (C s).CoreArithmeticModelNs ∧ (y s).CoreArithmeticNs3170 ∧
    ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → MatrixLinearNs1476 φ f (y s)) →
  ∃ u, Plane.IsModel y N (-e) u ∧ ¬ Plane.IsLinearRecurrenceEqPred132 u ∧ ((u 0).PolynomialRingsNs74 ↔ IsIntegrallyClosed (C' 0).ring)

def IsArtinGaloisExistsPred518 : Prop := ∀ (g k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : CoreArithmeticNs2430 R g),
  C.CoreArithmeticModelNs → C.Smooth2 → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → ∃ (a : Fin k → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ)
    (φ f : (C.map ρ).ring) (u : Plane k d), ρ h ≠ 0 → φ.1 = shift (C.map ρ) k (fun j => a j) → MatrixLinearNs1476 φ f u → u.CoreArithmeticNs3170

structure IsMvpolyPolyDegLtPred4 : Prop where
  val_fld_138 : Count2.MvpolyPolySumStruct14
  val_fld_738 : Count2.DiffMatrixDetStruct

def IsArtinGaloisEqPred1666 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2

def IsArtinGaloisEqPred146 : Prop := IsSubmoduleCoeffIffPred2 → IsSeparableNatDegEventuallyPred → CoreArithmeticNs412

def IsArtinGaloisEqPred548 : Prop := LinearRecurrenceNs64 → CombinatoricsGraphNs40

def IsArtinGaloisEqPred798 : Prop := IsSeparableNatDegEventuallyPred → CoreArithmeticNs412 → PolynomialRingsWeightedNs

def IsArtinGaloisEqPred1718 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → IsSeparableNatDegEventuallyPred → CoreArithmeticNs412 → CombinatoricsGraphNs40 → PolynomialRingsWeightedNs → IsPolyExistsPred22

def IsArtinGaloisEqPred1380 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → IsSeparableNatDegEventuallyPred → CoreArithmeticNs412 → CombinatoricsGraphNs40 → PolynomialRingsWeightedNs → IsSeparableExistsPred8

def IsWittSubspaceEqPred462 : Prop := LinearRecurrenceNs64 → AbelianHeightsStateNs

def IsArtinGaloisEqPred1262 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → IsSeparableNatDegEventuallyPred → CoreArithmeticNs412 → IsPolyExistsPred22 → AbelianHeightsStateNs → LinearRecurrenceNs78

def IsWittSubspaceEqPred522 : Prop := CoreArithmeticNs134 → IsSeparableNatDegEventuallyPred → IsCoeffNeZeroPred

def IsArtinGaloisEqPred690 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsMvpolyPolyContEventuallyPred2 → IsSeparableNatDegEventuallyPred → CoreArithmeticNs412 → IsCoeffNeZeroPred → IsNcardEventuallyPred

def IsArtinGaloisEqPred1932 : Prop := IsSubmoduleCoeffIffPred2 → CoreArithmeticNs412 → IsNcardEventuallyPred → IsSeparableNcardIffPred

def IsArtinGaloisEqPred1010 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → IsSeparableNatDegEventuallyPred → MvpolyPolyCoeffStruct46 → CoreArithmeticNs126 → IsNcardExistsPred32

def IsArtinGaloisEqPred2004 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → IsSeparableNatDegEventuallyPred → CoreArithmeticNs412 → SchemesCurvesNs322

def AbelianHeightsNs200 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → IsSeparableNatDegEventuallyPred → CoreArithmeticNs412 → IsSeparableExistsPred8 → AbelianHeightsStateNs → Frames2

def IsArtinGaloisEqPred1094 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → CoreArithmeticNs412 → IsNcardEventuallyPred → IsSubmoduleAbsExistsPred10 → Frames2 → MatrixLinearNs1498

def IsArtinGaloisEqPred394 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → LinearRecurrenceNs78 → MatrixLinearNs2736 → IsSeparableNcardIffPred → SchemesCurvesNs322 → MatrixLinearNs1498 → IsArtinGaloisIffPred84

def IsArtinGaloisEqPred60 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → CoreArithmeticNs412 → IsPolyExistsPred22 → LinearRecurrenceNs78 → IsSeparableNcardIffPred →
    IsNcardExistsPred32 → IsArtinGaloisExistsPred518

def IsArtinGaloisEqPred1200 : Prop := LinearRecurrenceNs64 → IsSubmoduleCoeffIffPred2 → LinearRecurrenceNs78 → IsArtinGaloisIffPred84 → IsArtinGaloisExistsPred518 → IsContExistsPred8 →
    IsContExistsPred20

structure WittSubspaceNs1034 : Prop where
  val_fld_2524 : LinearRecurrenceNs64
  val_fld_3280 : IsSeparableNatDegEventuallyPred
  matrixLinearDef_136 : MatrixLinearNs2736
  avoid : MvpolyPolyCoeffStruct46
  degenerate : CoreArithmeticNs126
  val_fld_1642 : IsSubmoduleAbsExistsPred10
  val_fld_2382 : IsArtinGaloisEqPred1666
  val_fld_4598 : IsArtinGaloisEqPred146
  lattice : IsArtinGaloisEqPred548
  leading : IsArtinGaloisEqPred798
  val_fld_3776 : IsArtinGaloisEqPred1718
  val_fld_5672 : IsArtinGaloisEqPred1380
  family : IsWittSubspaceEqPred462
  val_fld_3800 : IsArtinGaloisEqPred1262
  wittSubspaceDef_970 : IsWittSubspaceEqPred522
  val_fld_442 : IsArtinGaloisEqPred690
  val_fld_1196 : IsArtinGaloisEqPred1932
  val_fld_4252 : IsArtinGaloisEqPred1010
  IsMvpolyPolyExistsPred114 : IsArtinGaloisEqPred2004
  frames : AbelianHeightsNs200
  matrix_linear_le_of_mvpoly_poly_lem_2 : IsArtinGaloisEqPred1094
  val_fld_2544 : IsArtinGaloisEqPred394
  val_fld_3108 : IsArtinGaloisEqPred60
  core_arithmetic_eq_lem_1516 : IsArtinGaloisEqPred1200

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (l : CoreArithmeticNs134) (e : IsMvpolyPolyDegLtPred4) (b : IsMvpolyPolyContEventuallyPred2) (t : IsContExistsPred8) :
    IsContExistsPred20 := by
  have val_fld_2382 := s.val_fld_2382 s.val_fld_2524
  have val_fld_4598 := s.val_fld_4598 val_fld_2382 s.val_fld_3280
  have lattice := s.lattice s.val_fld_2524
  have leading := s.leading s.val_fld_3280 val_fld_4598
  have val_fld_3776 := s.val_fld_3776 s.val_fld_2524 val_fld_2382 s.val_fld_3280 val_fld_4598 lattice leading
  have val_fld_5672 := s.val_fld_5672 s.val_fld_2524 val_fld_2382 s.val_fld_3280 val_fld_4598 lattice leading
  have family := s.family s.val_fld_2524
  have val_fld_3800 := s.val_fld_3800 s.val_fld_2524 val_fld_2382 s.val_fld_3280 val_fld_4598 val_fld_3776 family
  have wittSubspaceDef_970 := s.wittSubspaceDef_970 l s.val_fld_3280
  have val_fld_442 := s.val_fld_442 l e b s.val_fld_3280 val_fld_4598 wittSubspaceDef_970
  have val_fld_1196 := s.val_fld_1196 val_fld_2382 val_fld_4598 val_fld_442
  have val_fld_4252 := s.val_fld_4252 s.val_fld_2524 val_fld_2382 s.val_fld_3280 s.avoid s.degenerate
  have IsMvpolyPolyExistsPred114 := s.IsMvpolyPolyExistsPred114 s.val_fld_2524 val_fld_2382 s.val_fld_3280 val_fld_4598
  have frames := s.frames s.val_fld_2524 val_fld_2382 s.val_fld_3280 val_fld_4598 val_fld_5672 family
  have matrix_linear_le_of_mvpoly_poly_lem_2 := s.matrix_linear_le_of_mvpoly_poly_lem_2 s.val_fld_2524 val_fld_2382 val_fld_4598 val_fld_442 s.val_fld_1642 frames
  have val_fld_2544 := s.val_fld_2544 s.val_fld_2524 val_fld_2382 val_fld_3800 s.matrixLinearDef_136 val_fld_1196 IsMvpolyPolyExistsPred114 matrix_linear_le_of_mvpoly_poly_lem_2
  have val_fld_3108 := s.val_fld_3108 s.val_fld_2524 val_fld_2382 val_fld_4598 val_fld_3776 val_fld_3800 val_fld_1196 val_fld_4252
  have core_arithmetic_eq_lem_1516 := s.core_arithmetic_eq_lem_1516 s.val_fld_2524 val_fld_2382 val_fld_3800 val_fld_2544 val_fld_3108 t
  exact core_arithmetic_eq_lem_1516

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
