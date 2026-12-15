import Proofs.PolynomialRings.EConstantH

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1428
open PlacedTensorLiouville Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

variable (T : Arithmetic2.WittSubspaceNs848)

def CoreArithmeticStruct68 : Type := T.V × Bool

instance : Zero (CoreArithmeticStruct68 T) := ⟨(T.o, false)⟩

abbrev CoreArithmeticNs1098 : Type := G.CoreArithmeticModNs T.dep (CoreArithmeticStruct68 T)

def CoreArithmeticNs1098.MatrixLinearNs106 (m : ℕ) (a : CoreArithmeticNs1098 T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def CoreArithmeticNs1098.ArtinGaloisNs22 (a : CoreArithmeticNs1098 T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def CoreArithmeticNs1098.absDef_152 : Option T.V → CoreArithmeticNs1098 T → Prop
  | some z, a => a.y = (z, true) ∨ CoreArithmeticNs1098.ArtinGaloisNs22 T a
  | none, a => a.y.2 = false

def coreArithmeticDef_440 (s : CoreArithmeticNs3364) (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) : ArtinGaloisJoinNs (CoreArithmeticNs1098 T) :=
  x.polynomial_rings_eq_lem_4 fun a => G.CoreArithmeticNs3364.S T.dep s (G.absDef_576 (fun v => ((v, b) : CoreArithmeticStruct68 T)) a)

structure CoreArithmeticNs910 (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [val_fld_4882 : CoreArithmeticExtendNs4 carrier]
  value : CoreArithmeticNs1098 T → carrier
  slope : Option T.V → carrier → ℝ
  val_fld_2466 : carrier → carrier → ℝ
  val_fld_788 : Arithmetic2.WittSubspaceNs74 T.ι T.V → Arithmetic2.ArtinGaloisNs2550 T.ι T.V → carrier → carrier → ℝ
  prop_fld_632 : ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs1098 T), 0 ≤ val_fld_2466 (x.eval value) (x'.eval value)
  prop_fld_1852 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    val_fld_788 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ConvexMeasureNs2062.rel S S'
  prop_fld_1004 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    val_fld_788 r f S S'' ≤ val_fld_788 r f S S' + val_fld_788 r f S' S''
  prop_fld_1840 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)) S,
    val_fld_788 r f (x.eval value ⊔ x'.eval value) S ≤
      val_fld_788 r f (x.eval value) S + val_fld_788 r f (x'.eval value) S +
        val_fld_2466 (x.eval value) (x'.eval value)
  prop_fld_924 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)) S,
    val_fld_788 r f S (x.eval value ⊓ x'.eval value) ≤
      val_fld_788 r f S (x.eval value) + val_fld_788 r f S (x'.eval value) +
        val_fld_2466 (x.eval value) (x'.eval value)
  artin_galois_le_lem_590 : ∀ v (x : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)), x.CoreArithmeticNs186 (CoreArithmeticNs1098.MatrixLinearNs106 T m) → absDef_456 x ≤ w →
    slope v (x.eval value) ≤ ε
  prop_fld_1362 : ∀ v (x x' : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)),
    slope v (x.eval value) + slope v (x'.eval value) + val_fld_2466 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  prop_fld_1258 : ∀ v a, CoreArithmeticNs1098.MatrixLinearNs106 T m a → CoreArithmeticNs1098.absDef_152 T v a → -ε ≤ slope v (value a)
  prop_fld_1380 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    val_fld_788 r f (value (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s ((r.z, true) : CoreArithmeticStruct68 T) {f.ϖ}
        r.θ))
      (value (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s (0 : CoreArithmeticStruct68 T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs1098 T), x.CoreArithmeticNs186 (CoreArithmeticNs1098.MatrixLinearNs106 T m) →
    x'.CoreArithmeticNs186 (CoreArithmeticNs1098.MatrixLinearNs106 T m) → x.CoreArithmeticNs186 (CoreArithmeticNs1098.absDef_152 T (some r.z)) →
    x'.CoreArithmeticNs186 (CoreArithmeticNs1098.absDef_152 T none) → absDef_456 x + absDef_456 x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        ConvexMeasureNs2062.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => val_fld_788 r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] CoreArithmeticNs910.val_fld_4882

def CoreArithmeticNs910.IsPrimeNormPrimeIffPred {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : CoreArithmeticNs910 T s m dp w ε) (𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs1098 T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : MatrixLinearNs370.primeZmodDef_40 p} (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ)
    (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)) (mvpolyPolyIdealDef_200 : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |ConvexMeasureNs2062.val (x.eval L.value) -
    ConvexMeasureNs2062.val ((x.map (G.CoreArithmeticModNs.map fun v : CoreArithmeticStruct68 T => mvpolyPolyIdealDef_200 v.1)).eval (G.primeZmodDef_38 ζ E σ))| ≤ absDef_456 x * ε

def coreArithmeticDef_1182 (s : CoreArithmeticNs3364) : List (ArtinGaloisJoinNs (CoreArithmeticNs1098 T)) := T.rules.flatMap fun r =>
  coreArithmeticDef_440 T s true r.S :: (coreArithmeticDef_440 T s true r.S ⊓ coreArithmeticDef_440 T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [coreArithmeticDef_440 T s true r.S ⊓ coreArithmeticDef_440 T s false f.P,
        coreArithmeticDef_440 T s true r.S ⊓ coreArithmeticDef_440 T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def IsPrimeExistsPred130 (s : CoreArithmeticNs3364) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → artinGaloisDef M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic2.E.CoprimeLogStruct T Q J q y e →
    ∃ L : CoreArithmeticNs910 T s m (fun v l => artinGaloisDef (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : MatrixLinearNs370.primeZmodDef_40 p)
        (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ) (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) ∧ MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic2.E.IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.IsPrimeNormPrimeIffPred T (coreArithmeticDef_1182 T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure CoreArithmeticNs400 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) : Prop where
  val_fld_320 : T.MatrixLinearNs126
  artin_galois_le_lem_3774 : ∀ l, T.τ l ≤ 1
  mvpoly_poly_le_lem_180 : T.k ≤ m
  core_arithmetic_le_lem_2526 : s.A ≤ m
  card_le_lem_534 : s.ε ≤ 1
  exp_le_lem_612 : s.N ≤ 1
  prop_fld_966 : 1 ≤ m * s.N

def CoreArithmeticNs910.wittSubspaceDef_966 {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : CoreArithmeticNs910 T s m dp w ε) (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) : L.carrier :=
  (coreArithmeticDef_440 T s b x).eval L.value

def WittSubspaceStruct92 (F : ℕ → ℕ) : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), T.MatrixLinearNs126 →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → IsPrimeExistsPred130 T s m (F m) J

def IsCoreArithmeticLePred386 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848), T.MatrixLinearNs126 → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k') ∧ (r.K T.o).CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k') ∧ absDef_456 (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k') ∧ absDef_456 f.P ≤
      T.k ∧
    (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t r.z {f.ϖ} r.θ) : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)).CoreArithmeticNs186
        (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k')

def IsCoreArithmeticLePred390 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), CoreArithmeticNs400 T s m →
  ∀ (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)), absDef_456 (coreArithmeticDef_440 T s b x) ≤ 7 * m ^ 2 * absDef_456 x

def IsCoreArithmeticMemPred16 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848), T.MatrixLinearNs126 → ∀ r ∈ T.rules,
  absDef_456 (r.K T.o) = 1 + (r.pl.map fun f => absDef_456 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.CoreArithmeticNs186 (fun a => a.ConvexMeasureSitesNs2 T.k ∧ a.ArtinGaloisNs846 T.small) ∧
    (CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic2.CoreArithmeticNs2806 T.ι
        T.V).ConvexMeasureSitesNs2 T.k

def IsCoreArithmeticEqPred540 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), CoreArithmeticNs400 T s m →
  ∀ x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V), x.CoreArithmeticNs186
      (fun a => a.ConvexMeasureSitesNs2 T.k ∧ a.ArtinGaloisNs846 T.small) →
    (coreArithmeticDef_440 T s false x).CoreArithmeticNs186 (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T none a)

def IsCoreArithmeticEqPred1538 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), CoreArithmeticNs400 T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (CoreArithmeticNs2806.t z U θ : Arithmetic2.CoreArithmeticNs2806 T.ι
      T.V).ConvexMeasureSitesNs2 T.k →
    (coreArithmeticDef_440 T s true (.atom (.t z U θ))).CoreArithmeticNs186
      (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T (some z) a)

def IsCoreArithmeticLePred144 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), CoreArithmeticNs400 T s m →
  (∀ x ∈ coreArithmeticDef_1182 T s, x.CoreArithmeticNs186 (CoreArithmeticNs1098.MatrixLinearNs106 T m) ∧ absDef_456 x ≤ 35 * m ^ 3) ∧
  ((coreArithmeticDef_1182 T s).map absDef_456).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, coreArithmeticDef_440 T s true r.S ∈ coreArithmeticDef_1182 T s ∧
    (coreArithmeticDef_440 T s true r.S ⊓ coreArithmeticDef_440 T s false (r.K T.o)) ∈ coreArithmeticDef_1182 T s ∧
    ∀ f ∈ r.pl, (coreArithmeticDef_440 T s true r.S ⊓ coreArithmeticDef_440 T s false f.P) ∈ coreArithmeticDef_1182 T s ∧
      (coreArithmeticDef_440 T s true r.S ⊓ coreArithmeticDef_440 T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ coreArithmeticDef_1182 T s

def IsCoreArithmeticEqPred1536 : Prop := IsCoreArithmeticLePred390 → IsCoreArithmeticEqPred540 → IsCoreArithmeticEqPred1538 →
  IsCoreArithmeticMemPred16 → IsCoreArithmeticLePred386 → IsCoreArithmeticLePred144

end ExplicitBounds.CoreArithmeticNs1428
