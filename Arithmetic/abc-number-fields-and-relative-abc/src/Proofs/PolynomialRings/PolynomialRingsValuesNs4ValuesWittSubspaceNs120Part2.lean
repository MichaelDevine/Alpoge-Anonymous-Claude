import Proofs.WittSubspace.FixedDegreeDefsIndexPart2

noncomputable section
namespace Arithmetic2.FixedDegree.PolynomialRingsValuesNs4
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

abbrev WittSubspaceNs120 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ WittSubspaceNs120 s r φ) ℤ

abbrev PolynomialRingsStruct460 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def artinGaloisDef_50 (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def coreArithmeticDef_2130 (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def deriv_norm_eventually_lem (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def IsPolynomialRingsLePred192 (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def polynomialRingsDef_106 (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def polynomialRingsDef_908 : CoreArithmeticNs64 s r φ (Poly γ s r φ) :=
  ⟨artinGaloisDef_50, coreArithmeticDef_2130, deriv_norm_eventually_lem, size, 0, 0, 0, IsPolynomialRingsLePred192, 0⟩

def polynomialRingsDef_1222 (P : WittSubspaceNs422 s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.matrixDef_10 (polynomialRingsDef_908 (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def polynomialRingsDef_294 (𝓛 : PolynomialRingsNs116 (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (matrixDetDerivDef fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def IsAbsLtPred12 (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) : PolynomialRingsStruct460 s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim artinGaloisDef_50 <| Sum.elim deriv_norm_eventually_lem <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => polynomialRingsDef_1222 P j) <| Sum.elim (fun q => IsPolynomialRingsLePred192 q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => polynomialRingsDef_294 𝓛

def combinatoricsGraphDef_18 (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def mvpolyPolyDerivDef_4 [Fintype φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, IsAbsLtPred12 P 𝓛 i ^ combinatoricsGraphDef_18 g

def polynomialRingsDef [Fintype φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ) (k : PolynomialRingsStruct460 s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, IsAbsLtPred12 P 𝓛 i ^ (combinatoricsGraphDef_18 g - k i)

instance h_step_hyp_59090 [DecidableEq φ] : DecidableEq (PolynomialRingsStruct460 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance h_step_hyp_2906 [DecidableEq φ] : DecidableEq (WittSubspaceNs120 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section PolynomialRingsNs1082
variable [DecidableEq φ]
def matrix_linear_eq_lem_138 (i : PolynomialRingsStruct460 s r φ) (n : ℕ) : PolynomialRingsStruct460 s r φ → ℕ := fun i' => if i' = i then n else 0
def polynomialRingsDef_966 (a : Bool) : PolynomialRingsStruct460 s r φ := .inr (.inl a)
def polynomialRingsDef_1112 : PolynomialRingsStruct460 s r φ := .inr (.inr (.inl ()))
def polynomialRingsDef_72 (l : Fin s ⊕ Fin r) : PolynomialRingsStruct460 s r φ := .inl l
def polynomialRingsDef_1048 (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : PolynomialRingsStruct460 s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end PolynomialRingsNs1082

section Values
variable [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (D W T e t g : ℕ)

def polynomialRingsDef_626 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  artinGaloisDef_50 l * deriv_norm_eventually_lem (P.shape f).real ^ (-(P.shape f).e l).toNat
def matrixDef_754 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  deriv_norm_eventually_lem (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def matrixDef_350 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => deriv_norm_eventually_lem (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.matrixDef_10 (polynomialRingsDef_908 (γ := 𝓛.γ)) j l k
def matrixDef_558 (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => IsPolynomialRingsLePred192 j f (i, k)
def prodDef_72 (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * polynomialRingsDef_106 P j f i * ∏ i', IsPolynomialRingsLePred192 j f (i', i')
def IsProdLePred16 (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, artinGaloisDef_50 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      IsPolynomialRingsLePred192 j f (i, i)) ^ (T - 2 * P.y j - 1)
def IsPolynomialRingsLePred48 (f : φ) : Poly 𝓛.γ s r φ :=
  artinGaloisDef_50 P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def sumDef_512 (j : Fin (s + 1)) (f : φ) : PolynomialRingsStruct460 s r φ → ℕ :=
  matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) 1 + ∑ i, matrix_linear_eq_lem_138 (polynomialRingsDef_1048 j f i) 1
def polynomialRingsDef_108 (j : Fin (s + 1)) (f : φ) : PolynomialRingsStruct460 s r φ → ℕ :=
  matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) ((P.shape f).artin_galois_exists_lem_16 D W) +
    if (P.shape f).real then matrix_linear_eq_lem_138 polynomialRingsDef_1112 (P.G j) else 0

def polynomialRingsDef_1046 (j : Fin (s + 1)) (f : φ) : ArtinGaloisNs64 s r → Poly 𝓛.γ s r φ :=
  let fr := polynomialRingsDef P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (deriv_norm_eventually_lem κ.real)) fun l => fr (matrix_linear_eq_lem_138 (polynomialRingsDef_966 κ.real) (κ.e l).toNat)
      (polynomialRingsDef_626 P 𝓛 f l))
    (fun l => fr (matrix_linear_eq_lem_138 (polynomialRingsDef_72 l) 1 + matrix_linear_eq_lem_138 (polynomialRingsDef_966 κ.real) (-κ.e l).toNat)
        (matrixDef_754 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (polynomialRingsDef_106 P j f q.2)) fun l =>
        fr (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (IsPolynomialRingsLePred192 j f q)

def polynomialRingsDef_578 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (polynomialRingsDef P 𝓛 g 0 (IsPolynomialRingsLePred48 P 𝓛 e t f)) fun j =>
    polynomialRingsDef P 𝓛 g (polynomialRingsDef_108 P D W j f) (IsProdLePred16 P 𝓛 D T j f)

open Classical in
def mvpolyPolyDef_284 (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (artinGaloisDef_50 l * coreArithmeticDef_2130 l a)

def polynomialRingsDef_20 : WittSubspaceSystemNs 𝓛.γ (WittSubspaceNs120 s r φ) (ArtinGaloisNs64 s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨mvpolyPolyDerivDef_4 P 𝓛 g, fun o f => polynomialRingsDef_1046 P 𝓛 g (o.getD 0) f, fun o f =>
      polynomialRingsDef_578 P 𝓛 D W T e t g o f,
    mvpolyPolyDef_284 𝓛⟩

def polynomialRingsDef_670 {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R) :
    CoreArithmeticNs64 s r φ R :=
  let ev := abelianHeightsDef_36 c x
  ⟨fun l => ev (artinGaloisDef_50 l), fun l k => ev (coreArithmeticDef_2130 l k), fun a => ev (deriv_norm_eventually_lem a), fun a => ev (size a),
    fun f l => E * ev (polynomialRingsDef_1046 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (polynomialRingsDef_1046 P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (IsPolynomialRingsLePred192 j f q), fun o f => E * ev (polynomialRingsDef_578 P 𝓛 D W T e t g o f)⟩
end Values

def wittCoeffDef_12 {F : Type} (z : CoreArithmeticNs64 s r φ F) : WittSubspaceNs120 s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end Arithmetic2.FixedDegree.PolynomialRingsValuesNs4

end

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred192 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_106 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_626 P 𝓛 f l)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (matrixDef_754 P 𝓛 f l)) ∧ ∀ f,
        Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred48 P 𝓛 e t f)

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred192 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_106 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (polynomialRingsDef_626 P 𝓛 f l)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (matrixDef_754 P 𝓛 f l)) →
        (∀ f, Bounded2 ((g + 2) ^ 4) (IsPolynomialRingsLePred48 P 𝓛 e t f)) →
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
  [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
      IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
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
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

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
  [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
      IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : CoreArithmeticNs64 s r φ F), P.WittSubspaceNs36 z (· ≠ 0) →
    eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0 → abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) ≠ 0

def PolynomialRingsNs390 : Prop := ProdStruct16 → PolynomialRingsNs974 → PolynomialRingsNs1614 → PolynomialRingsNs672 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
  IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : CoreArithmeticNs64 s r φ F), P.MatrixLinearNs364 z D W T e t →
      P.WittSubspaceNs36 z (· ≠ 0) →
    eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := abelianHeightsDef_36 c (wittCoeffDef_12 z); let δ := ev (mvpolyPolyDerivDef_4 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.wittSubspaceDef_20 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.wittSubspaceDef_20 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.wittSubspaceDef_20 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inr o)) / δ = P.wittSubspaceDef_20 z j f (.inr o)) ∧
      ∀ o, ev (polynomialRingsDef_578 P 𝓛 D W T e t g o f) / δ = z.β o f

def MatrixLinearNs1550 : Prop := ProdStruct16 → PolynomialRingsNs974 → PolynomialRingsNs1614 → PolynomialRingsNs672 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r),
  IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : CoreArithmeticNs64 s r φ F), P.MatrixLinearNs364 z D W T e t →
      P.WittSubspaceNs36 z (· ≠ 0) →
    eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := abelianHeightsDef_36 c (wittCoeffDef_12 z); let δ := ev (mvpolyPolyDerivDef_4 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

theorem polynomial_rings_prop_lem_358 (hcard : CoreArithmeticNs854) (hfb : IsMvpolyPolyProdEqPred)
    (combinatoricsGraphDef_132 : PolynomialRingsNs952) (hdb : PolynomialRingsNs2318) (hln : PolynomialRingsNs1042)
    (core_arithmetic_mem_lem_832 : IsPolynomialRingsEqPred256) (hgn : PolynomialRingsNs1192) (core_arithmetic_eq_lem_22782 : PolynomialRingsNs1750) (h_step_hyp_48370 : IsPolynomialRingsEqPred1636)
    (hfe : ProdStruct16) (hfr : PolynomialRingsNs974) (h_le_hyp_13486 : PolynomialRingsNs1614) (core_arithmetic_eq_of_has_deriv_lem_2 : PolynomialRingsNs182)
    (hul : PolynomialRingsNs950) (huf : MatrixLinearNs1504) (h_step_hyp_2964 : PolynomialRingsNs1622)
    (h_step_hyp_24928 : PolynomialRingsNs724) (h_step_hyp_13926 : IsPolynomialRingsEqPred1056) (h_nat_deg_hyp_74 : PolynomialRingsNs1932) (hfp : IsPolynomialRingsEqPred1106)
    (hfd : PolynomialRingsNs672) (hfl : PolynomialRingsNs390) (hfc : MatrixLinearNs1550) : IsWittSubspaceEqPred472 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_closed_hyp_32 : IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, h_eq_hyp_7502⟩ := hdb hL hfb combinatoricsGraphDef_132 s r D W T θ e t g φ P 𝓛 h_closed_hyp_32
  obtain ⟨-, -, hu, core_arithmetic_eq_lem_15176, h_eq_hyp_6180, h_integral_hyp_2, hloc, hinv, IsTensorLiouvillePropPred10⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32
  obtain ⟨h_step_hyp_1538, h_eq_hyp_1620⟩ := h_step_hyp_48370 s r D W T θ e t g φ P 𝓛 h_eq_hyp_7502 hu core_arithmetic_eq_lem_15176 h_eq_hyp_6180 h_integral_hyp_2 hloc hinv IsTensorLiouvillePropPred10
    (core_arithmetic_mem_lem_832 hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32) (hgn hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32)
  refine ⟨WittSubspaceNs120 s r φ, inferInstance, polynomialRingsDef_20 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_step_hyp_1538 _ _ _, fun j f => h_eq_hyp_1620 _ _, core_arithmetic_eq_lem_22782 hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE
    have h_eq_hyp_3922 := h_step_hyp_2964 hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE
    have hu' := h_step_hyp_24928 hfe hfr h_le_hyp_13486 s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 h_eq_hyp_7502 R c x E hE
    refine ⟨polynomialRingsDef_670 P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_eq_hyp_3922 f j⟩⟩⟩, hu'.1, hu'.2,
      h_step_hyp_13926 hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 h_eq_hyp_7502 h_step_hyp_1538 R c x E hE,
      h_nat_deg_hyp_74 hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE,
      core_arithmetic_eq_of_has_deriv_lem_2 s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU matrix_eq_zero_lem_168 hE
    have hδ := hfd hfr h_le_hyp_13486 s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 F c z hU matrix_eq_zero_lem_168
    have h_step_hyp_32146 := hfl hfe hfr h_le_hyp_13486 hfd s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 F c z hF hU matrix_eq_zero_lem_168
    have hcol := hfc hfe hfr h_le_hyp_13486 hfd s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 F c z hF hU matrix_eq_zero_lem_168
    refine ⟨wittCoeffDef_12 z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(h_step_hyp_32146 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (core_arithmetic_eq_of_has_deriv_lem_2 s r φ F 𝓛 c (wittCoeffDef_12 z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (h_step_hyp_32146 (j.getD 0) f).1 o
      · exact (h_step_hyp_32146 (j.getD 0) f).2.1 l
      · exact (h_step_hyp_32146 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (h_step_hyp_32146 (j.getD 0) f).2.2.2.1 o
    · simp [artinGaloisDef_50, wittCoeffDef_12, abelianHeightsDef_36]
    · simp [coreArithmeticDef_2130, wittCoeffDef_12, abelianHeightsDef_36]

end Arithmetic2.FixedDegree

end
