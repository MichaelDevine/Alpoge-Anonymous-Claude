import Proofs.Matrix.MatrixFinrankSubmoduleDefs

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701

abbrev E (n : ℕ) : Type := Fin n → ℂ
abbrev aux_sym_5046 (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def aux_sym_9322 (j : Fin n) : E n →L[ℝ] ℂ := ContinuousLinearMap.proj j
def aux_sym_4629 (ξ : E n →L[ℝ] ℂ) : E n →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ξ
def aux_sym_5531 (n : ℕ) : E n →L[ℝ] E n := I • ContinuousLinearMap.id ℝ (E n)

def auxDef_5531 (A : E n →L[ℝ] E n) : Prop := ∀ y, A (I • y) = I • A y
def aux_sym_211 (A : E n →L[ℝ] E n) : aux_sym_5046 n := Matrix.of fun i j => A (Pi.single j 1) i
def aux_sym_19 (X : E n →L[ℝ] E n) : E n →L[ℝ] E n := (1 / 2 : ℝ) • (X + aux_sym_5531 n ∘L X ∘L aux_sym_5531 n)

def pull (A : E n →L[ℝ] E n) (g : aux_sym_5046 n) : aux_sym_5046 n := (aux_sym_211 A)ᵀ * g * (aux_sym_211 A).map (starRingEnd ℂ)

def aux_sym_874 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))
def aux_decl_11 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))

structure AuxNs3443 (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V
  i : E n →L[ℝ] V →L[ℂ] V
  aux_sym_9180 : V
  Γ : (E n →L[ℝ] E n) → V →L[ℂ] V
  q : V →L⋆[ℂ] V →L[ℂ] ℂ
  aux_sym_2758 : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0
  ii : ∀ X Y, i X * i Y + i Y * i X = 0
  aux_sym_1143 : ∀ ξ X, e ξ * i X + i X * e ξ = ξ X • 1
  fld_1982 : ∀ X, i X aux_sym_9180 = 0
  cyc : ∀ W : Submodule ℂ V, aux_sym_9180 ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
  fld_1771 : ∀ A, Γ A aux_sym_9180 = aux_sym_9180
  fld_249 : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A
  aux_sym_8398 : ∀ ξ u v, q (e ξ u) v = q u (e (aux_sym_4629 ξ) v)
  aux_sym_2212 : ∀ X u v, q (i X u) v = q u (i X v)
  complex_fld_2 : ∀ u v, starRingEnd ℂ (q u v) = q v u
  aux_sym_2998 : q ((List.ofFn fun j => e (aux_sym_9322 j)).prod aux_sym_9180) ((List.ofFn fun j => e (aux_sym_9322 j)).prod aux_sym_9180) = 1

namespace AuxNs3443
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

def top : V := (List.ofFn fun j => G.e (aux_sym_9322 j)).prod G.aux_sym_9180
def a (j : Fin n) : V →L[ℂ] V := G.e (aux_sym_9322 j)
def b (j : Fin n) : V →L[ℂ] V := G.e (aux_sym_4629 (aux_sym_9322 j))
def aux_sym_1850 (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w - I • G.i (I • w))
def aux_sym_795 (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w + I • G.i (I • w))
def a' (j : Fin n) : V →L[ℂ] V := G.aux_sym_1850 (Pi.single j 1)
def b' (j : Fin n) : V →L[ℂ] V := G.aux_sym_795 (Pi.single j 1)
def aux_sym_1508 (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, (G.e (aux_sym_9322 j ∘L X) * G.a' j + G.e (aux_sym_4629 (aux_sym_9322 j) ∘L X) * G.b' j)
def aux_sym_1211 (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, G.e (aux_sym_9322 j ∘L aux_sym_19 X) * G.a' j
def complexDef_100 (X : E n →L[ℝ] E n) : V →L[ℂ] V := -∑ j, G.e (aux_sym_4629 (aux_sym_9322 j) ∘L aux_sym_19 X) * G.b' j
def N : V →L[ℂ] V := ∑ j, (G.a j * G.a' j - G.b j * G.b' j)
def h : V →L[ℂ] V := ∑ j, (G.a j * G.a' j + G.b j * G.b' j - 1)
def L (g : aux_sym_5046 n) : V →L[ℂ] V := I • ∑ j, ∑ k, g j k • (G.a j * G.b k)
def Λ (g : aux_sym_5046 n) : V →L[ℂ] V := -I • ∑ j, ∑ k, g⁻¹ k j • (G.b' k * G.a' j)
def T (g : aux_sym_5046 n) : V →L[ℂ] V := G.N + I • (G.L g - G.Λ g)
def σ (g : aux_sym_5046 n) : V →L[ℂ] V := aux_sym_178 n (G.T g)
def complexDef_106 (X Y : V →L[ℂ] V) : Prop := ∀ u v, G.q (X u) v = G.q u (Y v)
def sumDef_89 (f : E n → V) (y : E n) : V := ∑ j, G.a j (aux_sym_874 j f y)
def auxDef_4781 (f : E n → V) (y : E n) : V := ∑ j, G.b j (aux_decl_11 j f y)
def aux_sym_6275 (f : E n → V) (y : E n) : V := G.sumDef_89 f y + G.auxDef_4781 f y

end AuxNs3443

def complexNormDef_8 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : AuxNs3443 n V), Prop) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : AuxNs3443 n V), p n V G

def complexDef_411 : Prop := ∀ n : ℕ, ∃ m : ℕ, Nonempty (AuxNs3443 n (Fin m → ℂ))

def detNormDef : Prop := complexNormDef_8 fun n _ _ _ _ G => G.Γ (ContinuousLinearMap.id ℝ (E n)) = 1 ∧
  (∀ A B, G.Γ (A ∘L B) = G.Γ B * G.Γ A) ∧ ContDiff ℝ ∞ G.Γ ∧ (∀ A X, G.Γ A * G.i (A X) = G.i X * G.Γ A) ∧
  (∀ A u v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) ∧
  ∀ A, auxDef_5531 A → G.Γ A G.top = (aux_sym_211 A).det • G.top ∧ A.det = ‖(aux_sym_211 A).det‖ ^ 2 ∧
    (∀ w, G.Γ A * G.aux_sym_1850 (A w) = G.aux_sym_1850 w * G.Γ A) ∧ ∀ B g, auxDef_5531 B → pull (A ∘L B) g = pull B (pull A g)

def complexSumDef_33 : Prop := complexNormDef_8 fun n _ _ _ _ G =>
  (∀ ξ w, G.e ξ * G.aux_sym_1850 w + G.aux_sym_1850 w * G.e ξ = ((1 / 2 : ℂ) * (ξ w - I * ξ (I • w))) • 1 ∧
    G.e ξ * G.aux_sym_795 w + G.aux_sym_795 w * G.e ξ = ((1 / 2 : ℂ) * (ξ w + I * ξ (I • w))) • 1 ∧ G.complexDef_106 (G.aux_sym_1850 w) (G.aux_sym_795 w) ∧
    G.aux_sym_1850 w = ∑ j, w j • G.a' j) ∧
  (∀ X ξ, G.aux_sym_1508 X * G.e ξ - G.e ξ * G.aux_sym_1508 X = G.e (ξ ∘L X)) ∧ (∀ X, G.aux_sym_1508 X G.aux_sym_9180 = 0) ∧
  (∀ A X X', X ∘L A = A ∘L X' → G.Γ A * G.aux_sym_1508 X = G.aux_sym_1508 X' * G.Γ A ∧
    (auxDef_5531 A → G.Γ A * G.aux_sym_1211 X = G.aux_sym_1211 X' * G.Γ A ∧ G.Γ A * G.complexDef_100 X = G.complexDef_100 X' * G.Γ A)) ∧
  G.N = -I • G.aux_sym_1508 (aux_sym_5531 n) ∧ G.h = G.aux_sym_1508 (ContinuousLinearMap.id ℝ (E n)) - (n : ℂ) • 1 ∧
  (∀ j, aux_sym_7418 G.N (G.a j) 1 ∧ aux_sym_7418 G.N (G.b j) (-1) ∧ aux_sym_7418 G.N (G.a' j) (-1) ∧ aux_sym_7418 G.N (G.b' j) 1 ∧
    aux_sym_7418 G.h (G.a j) 1 ∧ aux_sym_7418 G.h (G.b j) 1 ∧ aux_sym_7418 G.h (G.a' j) (-1) ∧ aux_sym_7418 G.h (G.b' j) (-1)) ∧
  G.complexDef_106 G.N G.N ∧ G.N G.top = (n : ℂ) • G.top ∧ G.h G.top = 0 ∧ (∀ j, G.a j G.top = 0 ∧ G.b' j G.top = 0) ∧
  (∀ u, (∀ j, G.a j u = 0 ∧ G.b' j u = 0) → ∃ c : ℂ, u = c • G.top) ∧
  ∀ X, aux_sym_7418 G.N (G.aux_sym_1211 X) (-2) ∧ G.complexDef_106 (G.aux_sym_1211 X) (G.complexDef_100 X) ∧
    -I • G.aux_sym_1508 (aux_sym_5531 n ∘L X - X ∘L aux_sym_5531 n) = (2 : ℂ) • (G.aux_sym_1211 X + G.complexDef_100 X)

def detComplexDef_5 : Prop := complexNormDef_8 fun n _ _ _ _ G => ∀ g : aux_sym_5046 n, g.PosDef → AuxStruct301 (G.L g) (G.Λ g) G.h ∧ Commute G.N (G.L g) ∧
  Commute G.N (G.Λ g) ∧ (∀ ξ, Commute (G.L g) (G.e ξ)) ∧ G.complexDef_106 (G.L g) (-G.L g) ∧ G.complexDef_106 (G.Λ g) (-G.Λ g) ∧
  G.T g G.top = (n : ℂ) • G.top ∧ ∀ A, auxDef_5531 A → A.det ≠ 0 → (pull A g).PosDef ∧ (pull A g).det = (A.det : ℝ) * g.det ∧
    G.Γ A * G.L g = G.L (pull A g) * G.Γ A ∧ G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A ∧
      G.Γ A * G.σ g = G.σ (pull A g) * G.Γ A

def auxDef_9734 (g : aux_sym_5046 n) (w : E n) : ℝ := (w ⬝ᵥ g *ᵥ star w).re

def detComplexNormDef : Prop := ∀ n : ℕ, (∀ A : E n →L[ℝ] E n, auxDef_5531 A → A.det = ‖(aux_sym_211 A).det‖ ^ 2 ∧ (∀ w, A w = aux_sym_211 A *ᵥ w) ∧
    (∀ B, aux_sym_211 (A ∘L B) = aux_sym_211 A * aux_sym_211 B) ∧ (∀ X, aux_sym_19 (A ∘L X) = A ∘L aux_sym_19 X ∧ aux_sym_19 (X ∘L A) = aux_sym_19 X ∘L A) ∧ aux_sym_19 A = 0 ∧
    ∀ g : aux_sym_5046 n, (∀ B, pull (A ∘L B) g = pull B (pull A g)) ∧ (∀ w, auxDef_9734 (pull A g) w = auxDef_9734 g (A w)) ∧
      (pull A g).det = (A.det : ℝ) * g.det ∧ (g.PosDef → A.det ≠ 0 → (pull A g).PosDef)) ∧
  (∀ g : aux_sym_5046 n, g.PosDef → 0 < g.det.re ∧ g.det = (g.det.re : ℝ) ∧
    ∃ A A' : E n →L[ℝ] E n, auxDef_5531 A ∧ auxDef_5531 A' ∧ A ∘L A' = .id ℝ _ ∧ A' ∘L A = .id ℝ _ ∧ 0 < A.det ∧ g = pull A 1) ∧
  ∀ (a : ℂ) (X Y : E n →L[ℝ] E n), aux_sym_19 (a • X + Y) = a • aux_sym_19 X + aux_sym_19 Y ∧ aux_sym_19 (aux_sym_19 X) = aux_sym_19 X

def auxDef_11205 : Prop := complexNormDef_8 fun n _ _ _ _ G => ∀ g : aux_sym_5046 n, g.PosDef → finsetAevalDef_2 n (G.T g) ∧ G.complexDef_106 (G.σ g) (G.σ g) ∧
  (∀ u, u ≠ 0 → 0 < (G.q u (G.σ g u)).re) ∧ G.σ g * G.Λ g = -(G.L g * G.σ g) ∧ Commute G.N (G.σ g)

def auxDef_13463 : Prop := complexNormDef_8 fun n _ _ _ _ G => ∀ (g : aux_sym_5046 n) (X : E n →L[ℝ] E n) (c : ℝ), g.PosDef →
  (∀ w, auxDef_9734 g (aux_sym_19 X w) ≤ c ^ 2 * auxDef_9734 g w) → ∀ u,
    (G.q (G.aux_sym_1211 X u) (G.σ g (G.aux_sym_1211 X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ g u)).re

def aux_decl_904 : Prop := complexNormDef_8 fun n _ _ _ _ G => finsetAevalDef_2 n (G.N - G.h) ∧ finsetAevalDef_2 n (G.N + G.h) ∧
  (∀ u, aux_sym_297 n 0 (G.N - G.h) u = u ↔ ∀ j, G.b' j u = 0) ∧ (∀ u, aux_sym_297 n 0 (G.N + G.h) u = u ↔ ∀ j, G.a j u = 0) ∧
  (∀ u, (∀ j, G.b' j u = 0) → aux_sym_297 n 1 (G.N + G.h) u = u → u = G.aux_sym_1850 (fun j => G.q G.top (G.a j u)) G.top) ∧
  (∀ w j, G.a j (G.aux_sym_1850 w G.top) = w j • G.top ∧ G.b' j (G.aux_sym_1850 w G.top) = 0) ∧
  (∀ X, aux_sym_297 n 1 (G.N - G.h) (G.aux_sym_1211 X G.top) = G.aux_sym_1211 X G.top ∧ aux_sym_297 n 1 (G.N + G.h) (G.aux_sym_1211 X G.top) = G.aux_sym_1211 X G.top ∧
    (G.aux_sym_1211 X G.top = 0 → aux_sym_19 X = 0)) ∧
  ∀ (g : aux_sym_5046 n) w, G.L g (G.aux_sym_1850 w G.top) = -I • ∑ k, (∑ j, w j * g j k) • G.b k G.top

def complexDerivSumDef : Prop := complexNormDef_8 fun n V _ _ _ G => ∀ (f : E n → V) (y : E n), ContDiffAt ℝ ∞ f y →
  ContDiffAt ℝ ∞ (G.sumDef_89 f) y ∧ ContDiffAt ℝ ∞ (G.auxDef_4781 f) y ∧ G.aux_sym_6275 (G.aux_sym_6275 f) y = 0 ∧ G.auxDef_4781 (G.auxDef_4781 f) y = 0 ∧
  G.N (G.aux_sym_6275 f y) - G.aux_sym_6275 (fun z => G.N (f z)) y = G.sumDef_89 f y - G.auxDef_4781 f y ∧
  G.N (G.sumDef_89 f y) - G.sumDef_89 (fun z => G.N (f z)) y = G.sumDef_89 f y ∧
  G.N (G.auxDef_4781 f y) - G.auxDef_4781 (fun z => G.N (f z)) y = -G.auxDef_4781 f y ∧
  G.h (G.aux_sym_6275 f y) - G.aux_sym_6275 (fun z => G.h (f z)) y = G.aux_sym_6275 f y ∧
  (∀ X, G.i X (G.aux_sym_6275 f y) + G.aux_sym_6275 (fun z => G.i X (f z)) y = fderiv ℝ f y X) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.aux_sym_6275 (fun z => φ z • f z) y = φ y • G.aux_sym_6275 f y + G.e (fderiv ℝ φ y) (f y) ∧
    G.aux_sym_6275 (fun z => G.e (fderiv ℝ φ z) (f z)) y = -G.e (fderiv ℝ φ y) (G.aux_sym_6275 f y)) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.auxDef_4781 (fun z => φ z • f z) y = φ y • G.auxDef_4781 f y + ∑ k, aux_decl_11 k φ y • G.b k (f y)) ∧
  ∀ W : E n → E n, ContDiffAt ℝ ∞ W y →
    G.auxDef_4781 (fun z => G.aux_sym_1850 (W z) (f z)) y + G.aux_sym_1850 (W y) (G.auxDef_4781 f y) = G.aux_sym_1211 (fderiv ℝ W y) (f y) ∧
    G.auxDef_4781 (fun z => G.aux_sym_1211 (fderiv ℝ W z) (f z)) y = G.aux_sym_1211 (fderiv ℝ W y) (G.auxDef_4781 f y)

def derivDef_7 : Prop := complexNormDef_8 fun n V _ _ _ G => ∀ (f : E n → V) (τ : E n → E n) (y : E n), ContDiffAt ℝ ∞ τ y →
  ContDiffAt ℝ ∞ f (τ y) → ContDiffAt ℝ ∞ (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
    G.aux_sym_6275 (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.aux_sym_6275 f (τ y))

def AuxNs147 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set (E n)) (f : E n → F) : Prop :=
  IsCompact K ∧ ContDiff ℝ ∞ f ∧ ∀ y ∉ K, f y = 0

def aux_sym_1247 {F : Type} [NormedAddCommGroup F] (f : E n → F) : ℝ := Real.sqrt (∫ y, ‖f y‖ ^ 2)

def integralDef_12 : Prop := complexNormDef_8 fun n V _ _ _ G => ∀ (K K' : Set (E n)) (f f' : E n → V), AuxNs147 K f → AuxNs147 K' f' →
  ∫ y, G.q (G.aux_sym_6275 f y) (f' y) = -∫ y, G.q (f y) (G.aux_sym_6275 f' y)

def measurableMeasureIntegrableDef_2 : Prop := ∀ (n : ℕ) (F F' Z : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
  (φ : Z → E n) (K : Set (E n)) (f : E n → F), Measurable φ → AuxNs147 K f →
  (∀ (m : Z → ℝ) (u : E n → F'), Integrable m ν → (∀ z, 0 ≤ m z) → Continuous u →
    (∀ y, ‖u y‖ ≤ ∫ z, m z * ‖f (y - φ z)‖ ∂ν) → aux_sym_1247 u ≤ (∫ z, m z ∂ν) * aux_sym_1247 f) ∧
  ∀ (c : Z → F →L[ℝ] F') (ε : ℝ), Integrable c ν → (∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) →
    AuxNs147 (cthickening ε K) (fun y => ∫ z, c z (f (y - φ z)) ∂ν) ∧
      ∀ y X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν

structure AuxNs1583 (κ : E n → ℝ) : Prop where
  test : AuxNs147 (closedBall 0 1) κ
  nonneg : ∀ z, 0 ≤ κ z
  aux_sym_7321 : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z
  mass : ∫ z, κ z = 1
def integralNormDef_2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : E n → ℝ) (ε : ℝ) (f : E n → F) (y : E n) : F :=
  ∫ z, κ z • f (y - ε • z)
def AuxNs3443.hom {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) (κ : E n → ℝ) (ε : ℝ) (f : E n → V)
    (y : E n) : V := -∫ z, ∫ s in (0 : ℝ)..ε, κ z • G.i z (f (y - s • z))

def integralComplexDef_8 : Prop := (∀ n, ∃ κ : E n → ℝ, AuxNs1583 κ) ∧ complexNormDef_8 fun n V _ _ _ G => ∀ κ, AuxNs1583 κ → ∃ C, ∀ ε > (0 : ℝ),
  ∀ (K : Set (E n)) (f : E n → V), AuxNs147 K f → AuxNs147 (cthickening ε K) (integralNormDef_2 κ ε f) ∧ AuxNs147 (cthickening ε K) (G.hom κ ε f) ∧
    aux_sym_1247 (integralNormDef_2 κ ε f) ≤ aux_sym_1247 f ∧ aux_sym_1247 (G.hom κ ε f) ≤ C * ε * aux_sym_1247 f ∧ AuxNs147 K (G.aux_sym_6275 f) ∧ G.aux_sym_6275 (integralNormDef_2 κ ε f) = integralNormDef_2 κ ε (G.aux_sym_6275 f) ∧
    integralNormDef_2 κ ε f - f = G.aux_sym_6275 (G.hom κ ε f) + G.hom κ ε (G.aux_sym_6275 f) ∧
    ∀ (K' : Set (E n)) (f' : E n → V) (c : ℂ), AuxNs147 K' f' → integralNormDef_2 κ ε (c • f + f') = c • integralNormDef_2 κ ε f + integralNormDef_2 κ ε f' ∧
      G.hom κ ε (c • f + f') = c • G.hom κ ε f + G.hom κ ε f' ∧
      ∫ y, G.q (integralNormDef_2 κ ε f y) (f' y) = ∫ y, G.q (f y) (integralNormDef_2 κ ε f' y)

def complexDerivNormDef_13 : Prop := complexNormDef_8 fun n V _ _ _ G => ∀ κ : E n → ℝ, AuxNs1583 κ →
  (∀ (K₀ : Set (E n)) (b : E n → V →L[ℂ] V), AuxNs147 K₀ b → ∃ C, ∀ ε > (0 : ℝ), ∀ (K : Set (E n)) (f : E n → V), AuxNs147 K f →
    aux_sym_1247 (G.aux_sym_6275 fun y => b y (integralNormDef_2 κ ε f y) - integralNormDef_2 κ ε (fun z => b z (f z)) y) ≤ C * aux_sym_1247 f) ∧
  ∀ ε > (0 : ℝ), ∃ C, ∀ (K : Set (E n)) (f : E n → V), AuxNs147 K f → aux_sym_1247 (G.aux_sym_6275 (integralNormDef_2 κ ε f)) ≤ C * aux_sym_1247 f ∧
    ∀ y, ‖integralNormDef_2 κ ε f y‖ ≤ C * aux_sym_1247 f ∧ ‖fderiv ℝ (integralNormDef_2 κ ε f) y‖ ≤ C * aux_sym_1247 f

def integralComplexDerivDef_5 : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (y₀ : E n) (R : ℝ)
  (f : ℕ → E n → F), 0 < R → (∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R))) →
  (∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε) →
  (∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖aux_decl_11 j (f k) y‖ ^ 2) atTop (𝓝 0)) →
    ∃ u : E n → F, DifferentiableOn ℂ u (ball y₀ R) ∧ Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) ∧
      ∃ C, ∀ y ∈ ball y₀ R, ‖u y‖ ≤ C

end aux_sym_7646.aux_sym_8701
