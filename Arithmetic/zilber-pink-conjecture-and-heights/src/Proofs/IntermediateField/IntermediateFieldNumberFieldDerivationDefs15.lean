import Proofs.Matrix.MatrixComplexNorm39
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.MvPolynomial.MvpolyPolyMatrix196
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix MvPolynomial

structure aux_sym_360 (p : ℕ) where
  V : ValuationSubring ℂ
  lt : V.valuation p < 1
variable {p : ℕ} (v : aux_sym_360 p) {D : AuxStruct54} (C : D.AuxNs171)
def aux_sym_360.auxDef_8896 (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x ^ p) < 1
def aux_sym_360.AuxNs3849 (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x) < 1
abbrev aux_sym_3395 {n : ℕ} (A : aux_sym_5046 n ℤ) : aux_sym_5046 n ℚ := A.map Int.cast
abbrev aux_decl_38 {n : ℕ} (A : aux_sym_5046 n ℚ) : aux_sym_5046 n ℂ := A.map Rat.cast
def aux_sym_79 {D' : AuxStruct54} (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D'.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def aux_sym_10430 (D D' : AuxStruct54) (d : ℕ) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := 0 < d ∧ D.Hom D' α ∧ ∃ β, D'.Hom D β ∧
  β * α = 1 ∧ α * β = 1 ∧ ∀ i j, (d * α i j).den = 1 ∧ (d * β j i).den = 1
def Eqv {n : ℕ} (l M : ℕ) (α β : aux_sym_5046 n ℚ) : Prop := ∃ (k : ℕ) (A : aux_sym_5046 n ℤ), (l : ℚ) ^ k • (α - β) = (M : ℚ) • aux_sym_3395 A
def aux_sym_10349 (D : AuxStruct54) (j : ℕ) (α β : aux_sym_5046 D.n ℚ) : Prop := ∀ x : aux_sym_3583 D.n ℂ, (∀ i, x i ∈ v.V) → (∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) →
  ∀ i, ∃ w ∈ v.V, (aux_decl_38 (α - β) *ᵥ x) i = p ^ j * w
def aux_sym_326 (D : AuxStruct54) (M j : ℕ) : Set (aux_sym_5527 D.n) := {γ | γ ∈ D.aux_sym_5807 M ∧ aux_sym_10349 v D j (aux_sym_3395 γ.1) 1}
def AuxStruct76 (i : Fin (C.r 3)) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ C.θ 3 y i ≠ 0 ∧ (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧
  ∃ T ∈ C.𝒯 3, ∀ j ∈ T, v.V.valuation (C.θ 3 y j / C.θ 3 y i) = 1
def auxDef_8790 (y : aux_sym_3583 D.n ℝ) : Prop := ∃ i, AuxStruct76 v C i y
def aux_sym_5701 (M : ℕ) (i : Fin (C.r 3)) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := (∀ y, AuxStruct76 v C i y → f y ∈ v.V) ∧
  ∀ y₀ ∈ D.X, C.θ 3 y₀ i ≠ 0 → ∃ (k : ℕ) (P Q : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧
    eval (C.θ M y₀) Q ≠ 0 ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → f y * eval (C.θ M y) Q = eval (C.θ M y) P
def aux_sym_5458 (M j : ℕ) (y y' : aux_sym_3583 D.n ℝ) : Prop := ∃ i, AuxStruct76 v C i y ∧ AuxStruct76 v C i y' ∧ ∀ f, aux_sym_5701 v C (M * p ^ j) i f →
  (∀ γ ∈ aux_sym_326 v D M j, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → f (aux_sym_47 γ x) = f x) → v.V.valuation (f y - f y') < 1
def aux_sym_3254 (h : MvPolynomial (Fin (C.r 3)) v.V) (y : aux_sym_3583 D.n ℝ) : Prop :=
  ∃ i, AuxStruct76 v C i y ∧ v.V.valuation (aeval (fun j => C.θ 3 y j / C.θ 3 y i) h) = 1
def AuxNs5212 (M j : ℕ) : Prop := ∀ y y', aux_sym_5458 v C 3 0 y y' → (∃ γ ∈ D.aux_sym_5807 3, aux_sym_5458 v C M j (aux_sym_47 γ y) y') ∧
  ∀ γ ∈ D.aux_sym_5807 3, aux_sym_5458 v C M j (aux_sym_47 γ y) y → γ ∈ aux_sym_326 v D M j
def aux_sym_9369 {D' : AuxStruct54} (C' : D'.AuxNs171) (M j d : ℕ) : Prop :=
  ∀ α y y', aux_sym_10430 D D' d α → aux_sym_5458 v C (M * d ^ 2) j y y' → aux_sym_5458 v C' M j (aux_sym_79 α y) (aux_sym_79 α y')
def AuxNs4222 (M j : ℕ) : Prop := ∀ (k : IntermediateField ℚ ℂ) σ y u, (∀ i i', C.θ 3 y i / C.θ 3 y i' ∈ k) →
  (∀ x ∈ v.V, IsAlgebraic k x → v.V.valuation (σ x - x) < 1) → auxDef_8790 v C y → C.AuxNs1714 σ y y u →
  aux_sym_2711 M (u M) 1 ∧ aux_sym_10349 v D j (aux_sym_3395 (u (p ^ j))) 1
def auxDef_501 (n p : ℕ) : Set ℕ := {M | 0 < M ∧ ∀ l, l.Prime → l ∣ M → ¬ p ∣ l * Nat.card (GL (Fin n) (ZMod l))}
def auxDef_8567 (S : aux_sym_10109) : Prop := ∀ D D' : AuxStruct54, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ → ∀ v : aux_sym_360 p,
  (∀ M ∈ auxDef_501 D.n p, AuxNs5212 v (S.C D) (3 * M) 0 ∧ ∀ d ∈ auxDef_501 D.n p, aux_sym_9369 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, aux_sym_10430 D D' d α → auxDef_8790 v (S.C D) y → auxDef_8790 v (S.C D') (aux_sym_79 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → auxDef_8790 v (S.C D) y

def finrankDef_2 (c : aux_sym_3583 D.n ℝ) (𝔱 U : aux_sym_5898 D.n) : Prop := D.AuxNs458 U c ∧ (∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) ∧
  Module.finrank ℚ U = 3 * Module.finrank ℚ ↥(U ⊓ 𝔱) ∧ ∀ x ∈ U, IsNilpotent (ad D.L ℚ x) → x = 0
def aux_sym_6058 (D : AuxStruct54) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) : Prop := D.aux_sym_7570 𝔱 c ∧ (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧
  D.pp c ≤ ⨆ U, ⨆ _ : finrankDef_2 c 𝔱 U, aux_sym_4713 U
def auxDef_10264 : Prop := ∀ D, Top.auxDef_13952 D → ∃ 𝔱, aux_sym_6058 D D.y₀ 𝔱
def auxDef_8298 : Prop := ∀ (L : Type) [Field L] [NumberField L] (ι : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L),
  (∀ (τ : L →+* ℂ) a, τ (ι a : L) = starRingEnd ℂ (τ a)) → (∃ a, ι a ≠ a) → ∀ m : ℕ, 0 < m →
  ∃ (N₀ : ℕ) (f : Polynomial ℤ), 0 < N₀ ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (f.map (Int.castRingHom (ZMod p))).Splits →
    ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal → (p : NumberField.RingOfIntegers L) ∈ P →
      ∃ a, a * ι a = p ^ 2 ∧ (m : NumberField.RingOfIntegers L) ∣ a - p ∧
        Ideal.span {a} * P.map ι = Ideal.span {(p : NumberField.RingOfIntegers L)} * P
def AuxNs104 (𝔱 : aux_sym_5898 D.n) (m : ℕ) (h : aux_sym_3583 D.n ℂ) (δ : aux_sym_5046 D.n ℚ) : Prop := (∃ j, aux_sym_10430 D D (p ^ j) δ) ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧
  Eqv p m δ 1 ∧ ∀ (x : aux_sym_3583 D.n ℂ) (k : ℤ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = (k : ℂ) • x → aux_decl_38 δ *ᵥ x = l • x →
    v.V.valuation l = v.V.valuation p ^ k
def AuxNs235 (r m : ℕ) (c : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) : Prop := ∀ (k : ℕ) (h h' : MvPolynomial (Fin (C.r 3)) v.V),
  h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y ∈ D.aux_sym_179 U c, aux_sym_3254 v C h y) → (∃ y ∈ D.aux_sym_179 U c, aux_sym_3254 v C h' y) →
  ∃ j α, aux_sym_10430 D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
    (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ aux_sym_3254 v C (h * h') (aux_sym_79 α c)
def aux_sym_2504 (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) : Prop := ∀ σ y' u, v.auxDef_8896 σ → C.AuxNs1714 σ y y' u → ∀ M j : ℕ, M.Coprime p →
  ∃ γ ∈ D.aux_sym_5807 3, aux_sym_5458 v C (3 * M) j (aux_sym_47 γ (aux_sym_79 α y)) y' ∧ Eqv p (3 * M) (aux_sym_3395 γ.1 * α) (aux_sym_3395 (u (3 * M))) ∧
    aux_sym_10349 v D j (aux_sym_3395 γ.1 * α) (aux_sym_3395 (u (p ^ j)))
structure AuxStruct11 (r m : ℕ) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) (δ : aux_sym_5046 D.n ℚ) : Prop where
  aux_sym_7902 : AuxNs104 v 𝔱 m (Complex.I • aux_sym_135 c) δ
  aux_sym_7026 : ∀ h ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ))),
    (∀ (x : aux_sym_3583 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', AuxNs104 v 𝔱 m h δ'
  fix : ∀ σ, v.auxDef_8896 σ ∨ v.AuxNs3849 σ → σ (C.ζ 3) = C.ζ 3 ∧ ∃ u, C.AuxNs1714 σ c c u
  dense : AuxNs235 v C r m c ⊤ ∧ ∀ U, finrankDef_2 c 𝔱 U → AuxNs235 v C r m c U ∧ ∀ y ∈ D.aux_sym_179 U c, auxDef_8790 v C y
  aux_sym_8097 : ∀ M j : ℕ, M.Coprime p → AuxNs5212 v C (3 * M) j ∧ AuxNs4222 v C M j ∧ ∀ d : ℕ, d.Coprime p → aux_sym_9369 v C C (3 * M) j d
  aux_sym_6874 : aux_sym_2504 v C δ c ∧ ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ aux_sym_3254 v C h c ∧
    ∀ y, aux_sym_3254 v C h y → ∃ γ ∈ D.aux_sym_5807 3, aux_sym_2504 v C (δ * aux_sym_3395 γ.1) y
  aux_sym_606 : ∀ σ u (π : ℂ), v.AuxNs3849 σ → C.AuxNs1714 σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
    ((aux_decl_38 (aux_sym_3395 (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.aux_sym_68 c)) i j) < 1

structure AuxNs38 where
  N : ℕ
  L : MatrixSumStruct N
  w : Fin N → Fin 3
  aux_sym_8744 : ∀ a b c, L.c a c b ≠ 0 → (w c : ℕ) + 1 = w a + w b
  m : ℕ
  low : Fin m ≃ {a // w a = 0}
variable [Fact p.Prime] (s : AuxNs38)
def auxDef_9587 {R : Type} [CommRing R] (k : R) (G : aux_sym_5046 s.N R) : Prop := ∀ x, k • (G * ad s.L R x) = ad s.L R (G *ᵥ x) * G
def Frame (y : aux_sym_3583 D.n ℝ) (E : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := E.rank = s.N ∧
  (∀ x, E * ad D.L ℂ x = ad s.L ℂ (E *ᵥ x) * E) ∧ (∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.aux_sym_905 y' *ᵥ x = 0) ∧
    (E * D.aux_sym_68 y).rank = s.m ∧ ∀ a, (s.w a ≠ 2 → E a ᵥ* D.aux_sym_68 y = 0) ∧ (s.w a = 0 → E a ᵥ* D.pm y = E a)
structure AuxStruct121 (M : ℕ) where
  R : Type
  [ring : CommRing R]
  aux_sym_7045 : IsAdicComplete (Ideal.span {(p : R)}) R
  aux_sym_6746 : IsRegular (p : R)
  t : Fin s.m → R
  aux_sym_4369 : ∃ f : MvPolynomial (Fin s.m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → aux_sym_3583 s.N R
  aux_sym_7285 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  aux_sym_1211 : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  aux_sym_7508 : (R →+* v.V) → aux_sym_3583 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  ex : ∀ x x' y E, aux_sym_7508 x y E → (∀ c, (∀ i, d i c = 0) → x' c = x c) → ∃ y' E', aux_sym_7508 x' y' E'
  fr : ∀ x y E, aux_sym_7508 x y E → auxDef_8790 v C y ∧ Frame s y E ∧ ∀ y' E', aux_sym_7508 x y' E' ↔
    ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  aux_sym_8326 : ∀ x y E, aux_sym_7508 x y E → ∀ y', aux_sym_5458 v C M 0 y y' ↔
    ∃! x', (∃ E', aux_sym_7508 x' y' E') ∧ ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
attribute [instance] AuxStruct121.ring
variable {v C s} {M M' : ℕ} (a : AuxStruct121 v C s M) (b : AuxStruct121 v C s M')
def Flat (η : b.R →+* a.R) (G : aux_sym_5046 s.N a.R) : Prop := ∀ i,
  G.map (a.d i) + G * ad s.L a.R (a.A i) = ad s.L a.R (∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) * G
def aux_sym_6738 (k : ℕ) (η : b.R →+* a.R) (G : aux_sym_5046 s.N a.R) (α : aux_sym_5046 D.n ℚ) (x : a.R →+* v.V) (y : aux_sym_3583 D.n ℝ) : Prop :=
  ∃ E E', a.aux_sym_7508 x y E ∧ b.aux_sym_7508 (x.comp η) (aux_sym_79 α y) E' ∧ (k : ℂ) • (E' * aux_decl_38 α) = G.map (fun f => (x f : ℂ)) * E
def Lift (φ : a.R →+* a.R) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : a.R)}
def AuxNs3026 (φ : a.R →+* a.R) (G : aux_sym_5046 s.N a.R) : Prop := Flat a a φ G ∧ auxDef_9587 s (p : a.R) G ∧
  ∃ g : GL (Fin s.N) a.R, G = diagonal (fun c => (p : a.R) ^ (2 - s.w c : ℕ)) * g.1
def AuxNs6441 {R : Type} [CommRing R] (G : aux_sym_5046 s.N R) : Prop := ∀ c c', s.w c < s.w c' → G c c' = 0
def Over (η : b.R →+* a.R) (c : GL (Fin s.N) a.R) (α : aux_sym_5046 D.n ℚ) : Prop := Flat a b η c.1 ∧ AuxNs6441 c.1 ∧ auxDef_9587 s 1 c.1 ∧
  ∀ x y E, a.aux_sym_7508 x y E → aux_sym_6738 a b 1 η c.1 α x y
def aux_sym_3864 : List (Fin s.m) → aux_sym_5046 s.N a.R
  | [] => 1
  | i :: l => (aux_sym_3864 l).map (a.d i) + aux_sym_3864 l * ad s.L a.R (a.A i)
def aux_sym_133 (I : Fin s.m → ℕ) : List (Fin s.m) := (List.finRange s.m).flatMap fun i => List.replicate (I i) i
def AuxStruct9 (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x y E, a.aux_sym_7508 x y E → AuxStruct76 v C i y ∧ ∀ j, (x (f j) : ℂ) = C.θ 3 y j / C.θ 3 y i
def AuxNs3480 (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop := ∃ R₀ : Subring a.R, (∀ j, f j ∈ R₀) ∧
  (∀ j, a.t j ∈ R₀ ∧ ∀ c, a.A j c ∈ R₀) ∧ (∀ h, ∃ h₀ ∈ R₀, (p : a.R) ∣ h - h₀) ∧ ∀ x y E w, a.aux_sym_7508 x y E → D.AuxNs4853 w → w 0 = y →
    ∃ (ξ : ℂ → a.R → ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), (∀ h, ξ 0 h = x h) ∧ F 0 = E ∧ ∀ᶠ z in nhds (0 : ℂ),
      Frame s (w z) (F z) ∧ (∀ j, ξ z (f j) = C.θ 3 (w z) j / C.θ 3 (w z) i) ∧
      (∀ h ∈ R₀, (∀ j, a.d j h ∈ R₀) ∧ HasDerivAt (ξ · h) (∑ j, deriv (ξ · (a.t j)) z * ξ z (a.d j h)) z ∧
        ∀ h' ∈ R₀, ξ z (h + h') = ξ z h + ξ z h' ∧ ξ z (h * h') = ξ z h * ξ z h') ∧ ∀ c k, HasDerivAt (F · c k)
          ((ad s.L ℂ (∑ j, deriv (ξ · (a.t j)) z • fun c' => ξ z (a.A j c')) * F z) c k) z
variable (v C s)
structure PowerSeriesLaurentMatrixStruct (δ : aux_sym_5046 D.n ℚ) (𝒜 : ∀ M, Set (AuxStruct121 v C s M))
    (Φ : ∀ {M} (a : AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.aux_sym_7508 x y E
  cover : ∀ M y, M.Coprime p → auxDef_8790 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.aux_sym_7508 x y E
  aux_sym_6318 : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → aux_sym_10430 D D d α → y ∈ D.X → b.aux_sym_7508 x' (aux_sym_79 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.aux_sym_7508 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → aux_sym_10430 D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.aux_sym_7508 x y E) ∧ ∀ φ, Lift a φ → AuxNs3026 a φ (Φ a φ)
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → AuxNs6441 (Φ a φ) → ∀ x y E, a.aux_sym_7508 x y E →
    ∃ γ ∈ D.aux_sym_5807 3, aux_sym_2504 v C (δ * aux_sym_3395 γ.1) y ∧ aux_sym_6738 a a p φ (Φ a φ) (δ * aux_sym_3395 γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.aux_sym_7508 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.aux_sym_7508 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ AuxNs6441 (Φ b φ')
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ h_step_55628 u₀, v.auxDef_8896 σ ∨ v.AuxNs3849 σ → (∀ x, (σ' x : ℂ) = σ x) → C.AuxNs1714 σ y₀ h_step_55628 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.aux_sym_7508 x y E → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) (u₀ M) → ∃ E', b.aux_sym_7508 ((σ'.comp x).comp ι.toRingHom) y' E'
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, AuxStruct9 a i f ∧ AuxNs3480 a i f ∧ ∀ g, aux_sym_5701 v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.aux_sym_7508 x y E → g y = (∑ l, c l * x (h l) : v.V)
  aux_sym_8474 : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' aux_sym_444, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp aux_sym_444 η = ξ ∧ RingHom.comp aux_sym_444 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  aux_sym_4125 : ∃ k : ℕ, ∀ M j α, aux_sym_10430 D D (p ^ j) α → ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f →
    ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B) (aux_sym_7508 : (B →+* v.V) → aux_sym_3583 D.n ℝ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧
      (∀ x y E, a.aux_sym_7508 x y E → ∃ x', RingHom.comp x' ι = x ∧ aux_sym_7508 x' y) ∧
      (∀ x' y, aux_sym_7508 x' y → ∀ l, (x' (g l) : ℂ) * (D.aux_sym_9256 (aux_decl_38 α) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (aux_sym_79 α y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  aux_sym_6549 : ∀ M, ∀ a ∈ 𝒜 M, ∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : aux_sym_5046 s.N a.R,
    p ^ (c + (∑ i, I i) / e) • aux_sym_3864 a (aux_sym_133 I) = (∏ i, (I i).factorial) • Q
  aux_sym_8814 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : aux_sym_5046 s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (aux_sym_3864 a (aux_sym_133 I)).map φ) * Φ a φ =
        p ^ k • Q
def auxDef_229 (S : aux_sym_10109) : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : AuxNs38) (r N₀ : ℕ) (f : Polynomial ℤ), r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, AuxStruct11 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, PowerSeriesLaurentMatrixStruct v (S.C D) s δ 𝒜 Φ))
def auxDef_7272 (S : aux_sym_10109) : Prop := ∀ D D' α z c 𝔱, Top.aux_sym_10258 D D' α z → aux_sym_6058 D' c 𝔱 → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ →
  ∀ v : aux_sym_360 p, ∀ M ∈ auxDef_501 D'.n p, AuxNs4222 v (S.C D) M 0
def auxDef_1143 : Prop := auxDef_4396 ∧ aux_sym_122 ∧ auxDef_9491 ∧ finrankDef_51 ∧ auxDef_5492 ∧ auxDef_10135 ∧ auxDef_10148 ∧ H.auxDef_5346 ∧ H.AuxNs6120 ∧
  aux_sym_2902.AuxNs217 ∧ aux_sym_2902.aux_sym_5976 ∧ aux_sym_2902.finrankDef_25 ∧ aux_sym_2902.auxDef_5371 ∧ aux_sym_2902.auxDef_11408 ∧ aux_sym_2902.normExpDef_9 ∧ aux_sym_2902.auxDef_3783 ∧ aux_sym_10665.mvpolyPolyIdealDef_24
def auxDef_4636 : Prop := auxDef_1143 → ∀ S, auxDef_8567 S
def auxDef_13988 : Prop := auxDef_1143 → ∀ S, auxDef_8567 S → auxDef_8298
def aux_decl_675 : Prop := auxDef_1143 → auxDef_8298 → ∀ S, auxDef_8567 S → auxDef_229 S
def auxDef_3413 : Prop := auxDef_1143 → ∀ S, auxDef_8567 S → auxDef_229 S → auxDef_7272 S

end aux_sym_6671.AuxNs6498
