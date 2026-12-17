import Proofs.LaurentSeries.LaurentRingHomAlgHom
import Proofs.Topology.Continuous3
import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

section
variable {k d : ℕ}

def aux_decl_124 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : AuxStruct7 k → R) (φ f : S) : S :=
  f ^ k - φ ^ (k + 1) + ∑ p : AuxStruct7 k, c p • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ))

def AuxNs923 (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) : Prop :=
  (∀ y ∈ A, y.order ≤ 0) ∧ {j : ℕ | ∀ y ∈ A, y.order ≠ -j}.encard = γ

def AuxNs3603 (A B : Subalgebra ℂ ℂ⸨X⸩) : Prop := ∀ y, y ∈ B ↔ IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A

variable {A : Subalgebra ℂ ℂ⸨X⸩}

def AuxNs146 (φ : A) (b : Fin k → A) : Prop := ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a

def aux_sym_8060 (φ : A) (T : ℂ) : Set (A →ₐ[ℂ] ℂ) := {x | x φ = T}

def aux_decl_156 (φ : A) (h : Fin k → A) (T : ℂ) : ℂ := (Matrix.of fun a a' => ∑ᶠ x ∈ aux_sym_8060 φ T, x (h a) * x (h a')).det

def AuxNs1743 (k : ℕ) (φ : A) (D : ℂ[X]) : Prop := ∃ (b : Fin k → A) (c : ℂ), AuxNs146 φ b ∧ c ≠ 0 ∧
  ∀ᶠ T in cofinite, aux_decl_156 φ b T = c * D.eval T

def AuxNs3650 (φ f : A) (u : AuxNs1909 k d) : Prop :=
  AuxNs2916 k φ.1 ∧ AuxNs2916 (k + 1) f.1 ∧ aux_decl_124 u.1 φ f = 0 ∧ AuxNs1743 k φ (aux_decl_332 u.2)

def shift {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g) (k : ℕ) (a : Fin k → R) : R⸨X⸩ := C.f k + ∑ j, a j • C.f j

end

def AuxNs2638 : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (C : AuxStruct209 R g), C.AuxNs91 →
  (∀ y, y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f)) ∧
  (∀ y ∈ C.ring, ∀ m : ℕ, (∀ n < -(m : ℤ), y.coeff n = 0) → y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) ∧
  (∀ (j : ℕ) (n : ℤ), n < -(j : ℤ) → n ≤ -(2 * g : ℕ) → (C.f j).coeff n = 0) ∧
  (∀ k ≥ 2 * g, ∀ y, (y ∈ C.ring ∧ AuxNs2916 k y) ↔ ∃ a, y = shift C k a) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).AuxNs91 ∧ ∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring

def laurentSubalgebraComplexDef_3 : Prop := (∀ (g : ℕ) (C : AuxStruct209 ℂ g), C.AuxNs91 → AuxNs923 C.ring g) ∧ ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ),
  AuxNs923 A γ → (∀ j ≥ 2 * γ, ∃ y ∈ A, AuxNs2916 j y) ∧
  (γ = 0 → ∃ T, AuxNs2916 1 T ∧ A = Algebra.adjoin ℂ {T}) ∧
  (∀ A' ≤ A, ∀ δ : ℕ, Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ →
    AuxNs923 A' (γ + δ) ∧ ∀ y ∈ A, ∃ y' ∈ A', ∀ n : ℤ, n ≤ -(2 * (γ + δ) : ℕ) → (y - y').coeff n = 0) ∧
  ∃ B γ', AuxNs3603 A B ∧ A ≤ B ∧ AuxNs923 B γ' ∧ IsIntegrallyClosed B ∧ (IsIntegrallyClosed A ↔ B = A)

def polyLaurentSubalgebraDef_2 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), AuxNs923 A γ → 0 < k → AuxNs2916 k φ.1 →
  AuxNs2916 (k + 1) f.1 → (∃ b : Fin k → A, AuxNs146 φ b) ∧ (∃! c : AuxStruct7 k → ℂ, aux_decl_124 c φ f = 0) ∧
  (∀ T, (aux_sym_8060 φ T).Finite) ∧ ∀ (d : ℕ) (u : AuxNs1909 k d), aux_decl_124 u.1 φ f = 0 → (∀ᶠ T in cofinite, (u.F T).Separable) ∧
    ∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k ∧ ((u.F T).Separable → BijOn (fun x => x f) (aux_sym_8060 φ T) ((u.F T).rootSet ℂ))

def AuxNs782 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), AuxNs923 A γ → 0 < k → AuxNs2916 k φ.1 →
  AuxNs2916 (k + 1) f.1 → (∃! D : ℂ[X], D.Monic ∧ AuxNs1743 k φ D) ∧
  (∀ (b h : Fin k → A) (M : Matrix (Fin k) (Fin k) ℂ[X]) (T : ℂ), (∀ a, h a = ∑ a', aeval φ (M a a') * b a') →
    aux_decl_156 φ h T = M.det.eval T ^ 2 * aux_decl_156 φ b T) ∧
  (∀ D (b : Fin k → A), AuxNs1743 k φ D → AuxNs146 φ b → ∃ c ≠ (0 : ℂ), ∀ T, (aux_sym_8060 φ T).ncard = k → aux_decl_156 φ b T = c * D.eval T) ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ' : ℕ) (i : A ≤ B) (D D' : ℂ[X]), AuxNs923 B γ' → D.Monic → D'.Monic → AuxNs1743 k φ D →
    AuxNs1743 k (Subalgebra.inclusion i φ) D' → ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧
      ∀ y ∈ B, aeval φ.1 η * y ∈ A

def AuxNs460 : Prop := ∀ (g k : ℕ) (R : Type) [CommRing R] (C : AuxStruct209 R g) (φ : R⸨X⸩), C.AuxNs91 → 0 < k → φ ∈ C.ring →
  AuxNs2916 k φ → ∃ χ : R[X], χ.Monic ∧ (∀ y ∈ C.ring, ∃ q : Fin k → R[X],
    aeval φ χ * y = ∑ a, aeval φ (q a) * C.f (2 * g + a)) ∧ ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring)
      (b : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]), φ'.1 = φ.map ρ → AuxNs146 φ' b →
      (∀ a : Fin k, (C.map ρ).f (2 * g + a) = ∑ a', aeval φ'.1 (M a a') * (b a').1) →
        (χ.map ρ).natDegree = g ∧ ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ

def AuxNs6717 : Prop := ∀ k m : ℕ, 0 < k → ∃ c ≠ (0 : ℤ), ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ f : A) (h : Fin k → A),
  AuxNs923 A γ → AuxNs2916 k φ.1 → AuxNs2916 (k + 1) f.1 → (∀ a : Fin k, AuxNs2916 (m + a) (h a).1) → ∃ D : ℂ[X], D.Monic ∧
    D.natDegree + 1 = 2 * m + k ∧ ∀ T, (aux_sym_8060 φ T).ncard = k → aux_decl_156 φ h T = c * D.eval T

def polyLaurentRingHomDef_2 : Prop := ∀ g k d : ℕ, 0 < k → d + 1 = 2 * g + k → ∃ c ≠ (0 : ℤ), ∀ (R : Type) [CommRing R] (C : AuxStruct209 R g)
  (φ f : R⸨X⸩), C.AuxNs91 → φ ∈ C.ring → f ∈ C.ring → AuxNs2916 k φ → AuxNs2916 (k + 1) f → ∃ (e : AuxStruct7 k → R) (D : R[X]),
    ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring), φ'.1 = φ.map ρ → f'.1 = f.map ρ → ∃ u : AuxNs1909 k d, AuxNs3650 φ' f' u ∧
      u.1 = ρ ∘ e ∧ D.map ρ = Polynomial.C (c : ℂ) * aux_decl_332 u.2

def polyLaurentRingHomDef : Prop := ∀ g k d : ℕ, 0 < k → ∃ c ≠ (0 : ℂ), ∀ (R : Type) [CommRing R] (C : AuxStruct209 R g) (φ f : R⸨X⸩)
  (h : Fin k → R⸨X⸩), C.AuxNs91 → φ ∈ C.ring → f ∈ C.ring → AuxNs2916 k φ → AuxNs2916 (k + 1) f → (∀ a, h a ∈ C.ring) →
  ∃ (I E : R[X]) (P : Fin k → Fin k → R[X]), ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring) (h' : Fin k → (C.map ρ).ring)
    (u : AuxNs1909 k d), φ'.1 = φ.map ρ → f'.1 = f.map ρ → (∀ a, (h' a).1 = (h a).map ρ) → AuxNs3650 φ' f' u → ∀ T,
      (u.F T).Separable → aux_decl_156 φ' h' T = (aux_decl_332 u.2).eval T * (c * I.eval₂ ρ T) ^ 2 ∧ E.eval₂ ρ T ≠ 0 ∧
        ∀ x ∈ aux_sym_8060 φ' T, ∀ a, E.eval₂ ρ T * x (h' a) = ∑ i, (P a i).eval₂ ρ T * x f' ^ (i : ℕ)

def AuxNs409 : Prop := ∀ (g : ℕ) (P : Type) [Nonempty P] (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → AuxStruct209 ℂ g),
  (∀ p, (C p).AuxNs91 ∧ (C p).aux_sym_7455 = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → ∃ C₀ : AuxStruct209 S g, C₀.AuxNs91 ∧
    ∀ p, C₀.map ((Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom) = C p

def AuxNs3069 : Prop := ∀ (g k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → AuxStruct209 ℂ g)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (C p).AuxNs91 ∧ (C p).aux_sym_7455 = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ u : P → AuxNs1909 k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
    (fun p => (aux_decl_332 (u p).2).discr) ∈ S ∧ ∀ p (φ f : (C p).ring), φ.1 = shift (C p) k (a p) →
      f.1 = shift (C p) (k + 1) (a' p) → ∀ v, AuxNs3650 φ f v ↔ v = u p

def AuxNs6431 : Prop := ∀ (k d : ℕ) (κ : ℂ) (u : AuxNs1909 k d), κ ≠ 0 → 0 < k →
  ((aux_decl_332 (u.aux_sym_226 κ).2).Separable ↔ (aux_decl_332 u.2).Separable) ∧ ((u.aux_sym_226 κ).AuxNs285 ↔ u.AuxNs285) ∧
  ∀ (A A' : Subalgebra ℂ ℂ⸨X⸩) (Φ : A ≃ₐ[ℂ] A') (φ f : A) (φ' f' : A'), AuxNs2916 k φ.1 → AuxNs2916 (k + 1) f.1 →
    Φ φ = κ ^ k • φ' → Φ f = κ ^ (k + 1) • f' → AuxNs3650 φ' f' u → AuxNs3650 φ f (u.aux_sym_226 κ)

def aux_decl_649 {k d : ℕ} (u : AuxNs1909 k d) (Δ : MvPolynomial (Fin 1) ℂ) : aux_sym_2191 (ℂ × ℂ) 1 := ⟨u.aux_sym_5632 univ, fun z _ => z.1, Δ⟩

def auxDef_42 : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : AuxNs1909 k d), AuxNs923 B γ → 0 < k →
  AuxNs2916 k φ.1 → AuxNs2916 (k + 1) f.1 → aux_decl_124 u.1 φ f = 0 → IsIntegrallyClosed B →
  ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), (aux_decl_649 u Δ).mvpolyEvalDef_9 ∧ (aux_decl_649 u Δ).aux_sym_377 = k ∧
    (∀ z ∈ u.aux_sym_5632 univ, x z φ = z.1 ∧ x z f = z.2) ∧ (∀ y, (∀ z ∈ u.aux_sym_5632 univ, x z y = 0) → y = 0) ∧
    ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.aux_sym_5632 univ, h z = x z y) ↔
      (aux_decl_649 u Δ).AuxNs3221 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.aux_sym_5632 (ball β r), ‖h z‖ ≤ M

def eventuallyDef_17 : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : AuxNs1909 k d) (D : ℂ[X]) (β : ℂ), AuxNs923 B γ →
  0 < k → AuxNs2916 k φ.1 → AuxNs2916 (k + 1) f.1 → aux_decl_124 u.1 φ f = 0 → IsIntegrallyClosed B → AuxNs1743 k φ D →
  u.complexEventuallyNhdsDef_29 β (aux_sym_8060 φ β).ncard ∧ D.rootMultiplicity β + (aux_sym_8060 φ β).ncard = k ∧ ∀ x ∈ aux_sym_8060 φ β, ∀ x' ∈ aux_sym_8060 φ β, x ≠ x' →
    ∀ (h : Fin k → B), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.aux_sym_5632 (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.aux_sym_5632 (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - x (h a)‖ < ε ∧ ‖w' (h a) - x' (h a)‖ < ε

def laurentSubalgebraComplexDef_2 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : A) (u : AuxNs1909 k d), AuxNs923 A γ → 0 < k →
  AuxNs3650 φ f u → (u.AuxNs285 ↔ IsIntegrallyClosed A) ∧ ((aux_decl_332 u.2).Separable → u.aux_sym_8606) ∧
    (IsIntegrallyClosed A → (∀ β, k ≤ (aux_sym_8060 φ β).ncard + 1) → u.aux_sym_8606)

def auxDef_8943 : Prop := ∀ (ι V : Type) [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (K₀ : Subfield ℂ)
  (K₁ : IntermediateField K₀ ℂ) (W : Set V) (s : Finset ι) (i₀ : ι) (a : s → ℂ) (c : ℕ), AlgebraicIndependent K₀ a →
  (∀ w ∈ W, ∀ i, e.repr w i ∈ K₁) → Algebra.trdeg K₀ K₁ < c → c ≤ Module.rank ℂ (V ⧸ Submodule.span ℂ W) →
  Submodule.span ℂ W ⊔ Submodule.span ℂ (e '' s) = ⊤ → e i₀ + ∑ i : s, a i • e i ∉ Submodule.span ℂ W

def AuxNs252 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A) (β : ℂ), AuxNs146 φ b →
  IsIntegrallyClosed A → (∀ x x' : A →ₐ[ℂ] ℂ, Module.rank ℂ (A ⧸ RingHom.ker x ^ 3) = 3 ∧
    Module.rank ℂ (A ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = 4) ∧ ((aux_sym_8060 φ β).ncard + 1 < k → ∃ x x' : A →ₐ[ℂ] ℂ,
      φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 3 ∨ φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2)

def complexDef_370 : Prop := ∀ (g k : ℕ) (C : AuxStruct209 ℂ g), C.AuxNs91 → IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k →
  ∃ φ : C.ring, AuxNs2916 k φ.1 ∧ ∀ β, k ≤ (aux_sym_8060 φ β).ncard + 1

def polySubalgebraComplexDef : Prop := ∀ (g : ℕ) (A : Subalgebra ℂ ℂ[X]), Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g →
  {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton → ∃ t : ℂ, ∀ j ≥ 2 * g, (X - C t) ^ j ∈ A

def aux_sym_6131 (A B : Subalgebra ℂ ℂ⸨X⸩) : Set (A →ₐ[ℂ] ℂ) := {x | ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → x y = 0}

def AuxNs2341 : Prop := ∀ (g k : ℕ) (C : AuxStruct209 ℂ g) (B : Subalgebra ℂ ℂ⸨X⸩), C.AuxNs91 → AuxNs3603 C.ring B →
  2 * g + 2 ≤ k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
    φ.1 = shift C k a → InjOn (fun x => x φ) (aux_sym_6131 C.ring B)

def aux_decl_738 {g k d : ℕ} (C : ℂ → AuxStruct209 ℂ g) (a : Fin k → ℂ) (u : ℂ → AuxNs1909 k d) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧
    (C s).AuxNs91 ∧ ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → AuxNs3650 φ f (u s)

def AuxNs100 : Prop := ∀ (g k d : ℕ) (C : ℂ → AuxStruct209 ℂ g) (a : Fin k → ℂ) (u : ℂ → AuxNs1909 k d) (β : ℂ) (φ f : (C 0).ring),
  0 < k → 2 * g ≤ k → aux_decl_738 C a u → φ.1 = shift (C 0) k a → f.1 = (C 0).f (k + 1) →
  ∃ (b : ℂ × ℂ × ℂ → Fin k → ℂ) (h : Fin k → (C 0).ring), AuxNs1909.AuxNs564 u β b ∧
    ∀ w : (C 0).ring →ₐ[ℂ] ℂ, ((u 0).F (w φ)).Separable → ∀ i, b (0, w φ, w f) i = w (h i)

def AuxNs3719 : Prop := ∀ (g k d : ℕ) (C : ℂ → AuxStruct209 ℂ g) (a : Fin k → ℂ) (u : ℂ → AuxNs1909 k d) (B : Subalgebra ℂ ℂ⸨X⸩), 0 < k →
  2 * g ≤ k → d + 1 = 2 * g + k → aux_decl_738 C a u → AuxNs3603 (C 0).ring B →
  (∀ φ : (C 0).ring, φ.1 = shift (C 0) k a → InjOn (fun x => x φ) (aux_sym_6131 (C 0).ring B)) → AuxNs1909.complexDef_341 u → (C 0).aux_sym_9380

def complexDef_389 : Prop := ∀ (g k d N : ℕ) (e : ℤ) (C C' : ℂ → AuxStruct209 ℂ g) (a : Fin k → ℂ) (y : ℂ → AuxNs1909 k d),
  2 * g + 2 ≤ k → d + 1 = 2 * g + k → AuxNs6188 C N e C' → ¬ (C' 0).aux_sym_9380 → (∀ s, (C s).AuxNs91 ∧ (y s).aux_sym_8606 ∧
    ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → AuxNs3650 φ f (y s)) →
  ∃ u, AuxNs1909.AuxNs6188 y N (-e) u ∧ ¬ AuxNs1909.complexDef_341 u ∧ ((u 0).AuxNs285 ↔ IsIntegrallyClosed (C' 0).ring)

def ringHomComplexDef_58 : Prop := ∀ (g k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : AuxStruct209 R g),
  C.AuxNs91 → C.auxDef_101 → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → ∃ (a : Fin k → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ)
    (φ f : (C.map ρ).ring) (u : AuxNs1909 k d), ρ h ≠ 0 → φ.1 = shift (C.map ρ) k (fun j => a j) → AuxNs3650 φ f u → u.aux_sym_8606

structure AuxStruct306 : Prop where
  aux_sym_614 : AuxNs20.mvpolyComplexEventuallyDef_15
  fld_343 : AuxNs20.matrixDetComplexDef_2

def auxDef_10691 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3

def auxDef_1170 : Prop := laurentSubalgebraComplexDef_3 → polyLaurentSubalgebraDef_2 → AuxNs782

def auxDef_3374 : Prop := AuxNs2638 → AuxNs460

def auxDef_4923 : Prop := polyLaurentSubalgebraDef_2 → AuxNs782 → AuxNs6717

def auxDef_11069 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → polyLaurentSubalgebraDef_2 → AuxNs782 → AuxNs460 → AuxNs6717 → polyLaurentRingHomDef_2

def auxDef_9019 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → polyLaurentSubalgebraDef_2 → AuxNs782 → AuxNs460 → AuxNs6717 → polyLaurentRingHomDef

def auxDef_3998 : Prop := AuxNs2638 → AuxNs409

def auxDef_8274 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → polyLaurentSubalgebraDef_2 → AuxNs782 → polyLaurentRingHomDef_2 → AuxNs409 → AuxNs3069

def auxDef_4399 : Prop := AuxNs263 → polyLaurentSubalgebraDef_2 → auxDef_42

def auxDef_4310 : Prop := AuxNs263 → AuxStruct306 → mvpolyComplexEventuallyDef_5 → polyLaurentSubalgebraDef_2 → AuxNs782 → auxDef_42 → eventuallyDef_17

def auxDef_12231 : Prop := laurentSubalgebraComplexDef_3 → AuxNs782 → eventuallyDef_17 → laurentSubalgebraComplexDef_2

def auxDef_6367 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → polyLaurentSubalgebraDef_2 → auxDef_8943 → AuxNs252 → complexDef_370

def auxDef_12611 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → polyLaurentSubalgebraDef_2 → AuxNs782 → AuxNs2341

def AuxNs2438 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → polyLaurentSubalgebraDef_2 → AuxNs782 → polyLaurentRingHomDef → AuxNs409 → AuxNs100

def auxDef_6990 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → AuxNs782 → eventuallyDef_17 → polySubalgebraComplexDef → AuxNs100 → AuxNs3719

def auxDef_2592 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → AuxNs3069 → AuxNs6431 → laurentSubalgebraComplexDef_2 → AuxNs2341 → AuxNs3719 → complexDef_389

def auxDef_644 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → AuxNs782 → polyLaurentRingHomDef_2 → AuxNs3069 → laurentSubalgebraComplexDef_2 →
    complexDef_370 → ringHomComplexDef_58

def auxDef_7776 : Prop := AuxNs2638 → laurentSubalgebraComplexDef_3 → AuxNs3069 → complexDef_389 → ringHomComplexDef_58 → continuousDef_8 →
    ringHomComplexContinuousDef

structure AuxNs5867 : Prop where
  fld_1119 : AuxNs2638
  fld_1465 : polyLaurentSubalgebraDef_2
  aux_sym_930 : AuxNs6431
  avoid : auxDef_8943
  degenerate : AuxNs252
  fld_729 : polySubalgebraComplexDef
  aux_sym_4016 : auxDef_10691
  aux_sym_7593 : auxDef_1170
  lattice : auxDef_3374
  leading : auxDef_4923
  aux_sym_6295 : auxDef_11069
  aux_sym_9313 : auxDef_9019
  family : auxDef_3998
  aux_sym_6335 : auxDef_8274
  aux_sym_10183 : auxDef_4399
  aux_sym_1088 : auxDef_4310
  aux_sym_2261 : auxDef_12231
  aux_sym_7074 : auxDef_6367
  aux_sym_4098 : auxDef_12611
  frames : AuxNs2438
  aux_sym_554 : auxDef_6990
  aux_sym_4287 : auxDef_2592
  aux_sym_5240 : auxDef_644
  aux_sym_916 : auxDef_7776

theorem AuxNs5867.top (s : AuxNs5867) (l : AuxNs263) (e : AuxStruct306) (b : mvpolyComplexEventuallyDef_5) (t : continuousDef_8) :
    ringHomComplexContinuousDef := by
  have aux_sym_4016 := s.aux_sym_4016 s.fld_1119
  have aux_sym_7593 := s.aux_sym_7593 aux_sym_4016 s.fld_1465
  have lattice := s.lattice s.fld_1119
  have leading := s.leading s.fld_1465 aux_sym_7593
  have aux_sym_6295 := s.aux_sym_6295 s.fld_1119 aux_sym_4016 s.fld_1465 aux_sym_7593 lattice leading
  have aux_sym_9313 := s.aux_sym_9313 s.fld_1119 aux_sym_4016 s.fld_1465 aux_sym_7593 lattice leading
  have family := s.family s.fld_1119
  have aux_sym_6335 := s.aux_sym_6335 s.fld_1119 aux_sym_4016 s.fld_1465 aux_sym_7593 aux_sym_6295 family
  have aux_sym_10183 := s.aux_sym_10183 l s.fld_1465
  have aux_sym_1088 := s.aux_sym_1088 l e b s.fld_1465 aux_sym_7593 aux_sym_10183
  have aux_sym_2261 := s.aux_sym_2261 aux_sym_4016 aux_sym_7593 aux_sym_1088
  have aux_sym_7074 := s.aux_sym_7074 s.fld_1119 aux_sym_4016 s.fld_1465 s.avoid s.degenerate
  have aux_sym_4098 := s.aux_sym_4098 s.fld_1119 aux_sym_4016 s.fld_1465 aux_sym_7593
  have frames := s.frames s.fld_1119 aux_sym_4016 s.fld_1465 aux_sym_7593 aux_sym_9313 family
  have aux_sym_554 := s.aux_sym_554 s.fld_1119 aux_sym_4016 aux_sym_7593 aux_sym_1088 s.fld_729 frames
  have aux_sym_4287 := s.aux_sym_4287 s.fld_1119 aux_sym_4016 aux_sym_6335 s.aux_sym_930 aux_sym_2261 aux_sym_4098 aux_sym_554
  have aux_sym_5240 := s.aux_sym_5240 s.fld_1119 aux_sym_4016 aux_sym_7593 aux_sym_6295 aux_sym_6335 aux_sym_2261 aux_sym_7074
  have aux_sym_916 := s.aux_sym_916 s.fld_1119 aux_sym_4016 aux_sym_6335 aux_sym_4287 aux_sym_5240 t
  exact aux_sym_916

end aux_sym_5167.aux_sym_7962.AuxNs5282
