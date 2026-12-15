import Proofs.PolynomialRings.PolynomialRingsValuesNs4ValuesWittSubspaceNs120

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

def IsPolynomialRingsPropPred28 {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : WittSubspaceNs422 s r φ)
    (𝓛 : PolynomialRingsNs116 (Fin s) r) : Prop :=
  P.CoreArithmeticNs2644 W T θ g ∧ 𝓛.PolynomialRingsNs10 g ∧ s + r + D + W + T + e + t + card φ ≤ g

def CoreArithmeticNs854 : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (WittSubspaceNs120 s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def IsMvpolyPolyProdEqPred : Prop := CombinatoricsGraphNs518 → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), Bounded2 b a → (∀ i, Bounded2 B (F i)) →
    Bounded2 (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def PolynomialRingsNs952 : Prop := CombinatoricsGraphNs518 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
    ∀ i, Bounded2 (3 * (g + 2) ^ 2) (IsAbsLtPred12 P 𝓛 i)

def PolynomialRingsNs2318 : Prop := CombinatoricsGraphNs518 → IsMvpolyPolyProdEqPred → PolynomialRingsNs952 →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
    IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 → Bounded2 ((g + 2) ^ 20) (mvpolyPolyDerivDef_4 P 𝓛 g) ∧
      ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (polynomialRingsDef P 𝓛 g k a)

def PolynomialRingsNs1042 : Prop := CombinatoricsGraphNs518 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, Bounded2 ((g + 2) ^ 4) (artinGaloisDef_50 (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), Bounded2 ((g + 2) ^ 4) (coreArithmeticDef_2130 (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, Bounded2 ((g + 2) ^ 4) (deriv_norm_eventually_lem (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, Bounded2 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred192 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_106 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_626 P 𝓛 f l)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (matrixDef_754 P 𝓛 f l)) ∧ ∀ f, Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred48 P 𝓛 e t f)

def IsPolynomialRingsEqPred256 : Prop := CombinatoricsGraphNs518 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
    ∀ j f l i, Bounded2 ((g + 2) ^ 4) (prodDef_72 P 𝓛 j f l i)

def PolynomialRingsNs1192 : Prop := CombinatoricsGraphNs518 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
    ∀ j f, Bounded2 ((g + 2) ^ 4) (IsProdLePred16 P 𝓛 D T j f)

def PolynomialRingsNs1750 : Prop := CombinatoricsGraphNs518 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
    ∀ i, Bounded2 ((g + 2) ^ 20) (mvpolyPolyDef_284 (φ := φ) 𝓛 i)

def IsPolynomialRingsEqPred1636 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
    (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (polynomialRingsDef P 𝓛 g k a)) →
    (∀ a, Bounded2 ((g + 2) ^ 4) (deriv_norm_eventually_lem (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, Bounded2 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred192 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_106 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_626 P 𝓛 f l)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (matrixDef_754 P 𝓛 f l)) → (∀ f, Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred48 P 𝓛 e t f)) →
    (∀ j f l i, Bounded2 ((g + 2) ^ 4) (prodDef_72 P 𝓛 j f l i)) →
    (∀ j f, Bounded2 ((g + 2) ^ 4) (IsProdLePred16 P 𝓛 D T j f)) →
    (∀ j f i, Bounded2 ((g + 2) ^ 20) (polynomialRingsDef_1046 P 𝓛 g j f i)) ∧
      ∀ o f, Bounded2 ((g + 2) ^ 20) (polynomialRingsDef_578 P 𝓛 D W T e t g o f)

def ProdStruct16 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def PolynomialRingsNs974 : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : WittSubspaceNs422 s r φ) (c : γ → R)
  (x : WittSubspaceNs120 s r φ → R) (z : CoreArithmeticNs64 s r φ R), (∀ l k, z.ν l k = abelianHeightsDef_36 c x (coreArithmeticDef_2130 l k)) →
    (∀ j l k, abelianHeightsDef_36 c x (P.matrixDef_10 (polynomialRingsDef_908 (γ := γ)) j l k) = P.matrixDef_10 z j l k) ∧
      ∀ j, abelianHeightsDef_36 c x (polynomialRingsDef_1222 (γ := γ) P j) = ((P.matrixDef_10 z j).submatrix finSumFinEquiv.symm id).det

def PolynomialRingsNs1614 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : PolynomialRingsNs116 (Fin s) r)
  (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R),
    eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) =
      abelianHeightsDef_36 c x (polynomialRingsDef_294 (φ := φ) 𝓛)

def PolynomialRingsNs182 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : PolynomialRingsNs116 (Fin s) r)
  (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (z : CoreArithmeticNs64 s r φ R), (∀ l, z.x l = abelianHeightsDef_36 c x (artinGaloisDef_50 l)) →
    (∀ l k, z.ν l k = abelianHeightsDef_36 c x (coreArithmeticDef_2130 l k)) →
      ∀ i, primePrimeDef (fun i => subst c (𝓛.ρ i)) z i = abelianHeightsDef_36 c x (mvpolyPolyDef_284 (φ := φ) 𝓛 i)

def PolynomialRingsNs950 : Prop := ProdStruct16 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R),
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1 → let z := polynomialRingsDef_670 P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def MatrixLinearNs1504 : Prop := ProdStruct16 → PolynomialRingsNs974 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R),
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1 → let z := polynomialRingsDef_670 P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.matrixDef_10 z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def PolynomialRingsNs1622 : Prop := ProdStruct16 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R),
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1 → let z := polynomialRingsDef_670 P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.artin_galois_exists_lem_16 D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def PolynomialRingsNs724 : Prop := ProdStruct16 → PolynomialRingsNs974 → PolynomialRingsNs1614 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
  IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (polynomialRingsDef P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R),
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ WittSubspaceNs120 s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * abelianHeightsDef_36 c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := polynomialRingsDef_670 P 𝓛 D W T e t g c x E
    P.WittSubspaceNs36 z q' ∧ q' (eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)))

def IsPolynomialRingsEqPred1056 : Prop := ProdStruct16 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (polynomialRingsDef P 𝓛 g k a)) →
  (∀ j f i, Bounded2 ((g + 2) ^ 20) (polynomialRingsDef_1046 P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R),
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ WittSubspaceNs120 s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * abelianHeightsDef_36 c x A
    P.IsWittSubspaceEqPred6 (polynomialRingsDef_670 P 𝓛 D W T e t g c x E) q

def PolynomialRingsNs1932 : Prop := ProdStruct16 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R),
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1 → let z := polynomialRingsDef_670 P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * abelianHeightsDef_36 c x (polynomialRingsDef_578 P 𝓛 D W T e t g j f) ∧
      ∀ i, P.wittSubspaceDef_20 z j f i = E * abelianHeightsDef_36 c x (polynomialRingsDef_1046 P 𝓛 g (j.getD 0) f i)

def IsPolynomialRingsEqPred1106 : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : WittSubspaceNs422 s r φ) (z : CoreArithmeticNs64 s r φ F)
  (q : F → Prop), P.IsWittSubspaceEqPred6 z q → ∀ l, q (wittCoeffDef_12 z l)

def PolynomialRingsNs672 : Prop := PolynomialRingsNs974 → PolynomialRingsNs1614 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r), IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : CoreArithmeticNs64 s r φ F), P.WittSubspaceNs36 z (· ≠ 0) →
    eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0 → abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) ≠ 0

def PolynomialRingsNs390 : Prop := ProdStruct16 → PolynomialRingsNs974 → PolynomialRingsNs1614 → PolynomialRingsNs672 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
  IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : CoreArithmeticNs64 s r φ F), P.MatrixLinearNs364 z D W T e t → P.WittSubspaceNs36 z (· ≠ 0) →
    eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := abelianHeightsDef_36 c (wittCoeffDef_12 z); let δ := ev (mvpolyPolyDerivDef_4 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ = P.wittSubspaceDef_20 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ = P.wittSubspaceDef_20 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inr (none, i)))) / δ = P.wittSubspaceDef_20 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inr o)) / δ = P.wittSubspaceDef_20 z j f (.inr o)) ∧
      ∀ o, ev (polynomialRingsDef_578 P 𝓛 D W T e t g o f) / δ = z.β o f

def MatrixLinearNs1550 : Prop := ProdStruct16 → PolynomialRingsNs974 → PolynomialRingsNs1614 → PolynomialRingsNs672 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
  IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : CoreArithmeticNs64 s r φ F), P.MatrixLinearNs364 z D W T e t → P.WittSubspaceNs36 z (· ≠ 0) →
    eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := abelianHeightsDef_36 c (wittCoeffDef_12 z); let δ := ev (mvpolyPolyDerivDef_4 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end Arithmetic2.FixedDegree
