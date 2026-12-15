import Proofs.CoreArithmetic.CoreArithmeticUnit
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart5

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

def IsCoreArithmeticLePred238 (F : ℕ → ℕ) : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), T.MatrixLinearNs126 → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → IsPrimeExistsPred106 T s m (F m) J
def IsCoreArithmeticEqPred1470 : Prop := ∀ F : ℕ → ℕ, IsCoreArithmeticLePred238 F → Arithmetic2.E.IsPolynomialRingsLePred122 F

def IsCoreArithmeticLePred350 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), MatrixLinearNs104 T s m → ∀ (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)),
  absDef_456 (up T s b x) ≤ 7 * m ^ 2 * absDef_456 x
def IsCoreArithmeticMemPred44 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848), T.MatrixLinearNs126 → ∀ r ∈ T.rules,
  absDef_456 (r.K T.o) = 1 + (r.pl.map fun f => absDef_456 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.CoreArithmeticNs186 (fun a => a.ConvexMeasureSitesNs2 T.k ∧ a.ArtinGaloisNs846 T.small) ∧
    (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k

def IsCoreArithmeticEqPred1758 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), MatrixLinearNs104 T s m →
  (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T a) ∧
  (G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.ArtinGaloisNs22 T a)
def IsCoreArithmeticEqPred684 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), MatrixLinearNs104 T s m → ∀ x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V),
  x.CoreArithmeticNs186 (fun a => a.ConvexMeasureSitesNs2 T.k ∧ a.ArtinGaloisNs846 T.small) → (up T s false x).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T none a)
def IsCoreArithmeticEqPred1948 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), MatrixLinearNs104 T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (Arithmetic2.CoreArithmeticNs2806.t z U θ : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k →
  (up T s true (.atom (.t z U θ))).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T (some z) a)
def IsCoreArithmeticLePred336 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏] (val : ArtinGaloisNs1958 T → 𝔏) (b : Bool)
  (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)), (up T s b x).eval val ≤ (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval val
def IsCoreArithmeticLePred138 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏] (val : ArtinGaloisNs1958 T → 𝔏) (β : G.WittSubspaceNs122 T.dep),
  (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def IsCoreArithmeticLePred200 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏] (val : ArtinGaloisNs1958 T → 𝔏) (r : Arithmetic2.WittSubspaceNs74 T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def IsCoreArithmeticLePred50 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : CoreArithmeticNs940 T s m dp w ε) (v : Option T.V) (x : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)), x.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) → absDef_456 x ≤ w →
  -((3 * (absDef_456 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def IsCoreArithmeticLePred102 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : CoreArithmeticNs940 T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)),
  x.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) → x'.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) → absDef_456 x + absDef_456 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def IsCoreArithmeticEqPred1464 : Prop := IsCoreArithmeticLePred50 → IsCoreArithmeticLePred102

def IsCoreArithmeticLePred508 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : CoreArithmeticNs940 T s m dp w ε), MatrixLinearNs104 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.primeDef_258 r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def IsCoreArithmeticEqPred2226 : Prop := IsCoreArithmeticLePred102 → IsCoreArithmeticEqPred1758 → IsCoreArithmeticEqPred1948 → IsCoreArithmeticEqPred684 → IsCoreArithmeticLePred350 → IsCoreArithmeticMemPred44 → IsCoreArithmeticLePred384 → IsCoreArithmeticLePred508
def IsCoreArithmeticLePred258 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : CoreArithmeticNs940 T s m dp w ε), MatrixLinearNs104 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.primeDef_258 r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P) +
      ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def IsCoreArithmeticEqPred2842 : Prop := IsCoreArithmeticLePred102 → IsCoreArithmeticLePred508 → IsCoreArithmeticEqPred684 → IsCoreArithmeticEqPred1948 → IsCoreArithmeticLePred350 → IsCoreArithmeticMemPred44 → IsCoreArithmeticLePred384 → IsCoreArithmeticLePred200 → IsCoreArithmeticLePred258
def IsCoreArithmeticLePred192 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : CoreArithmeticNs940 T s m dp w ε), MatrixLinearNs104 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P) +
      ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def IsCoreArithmeticEqPred2746 : Prop := IsCoreArithmeticLePred258 → IsCoreArithmeticLePred50 → IsCoreArithmeticEqPred684 → IsCoreArithmeticEqPred1948 → IsCoreArithmeticLePred350 → IsCoreArithmeticLePred336 → IsCoreArithmeticLePred138 → IsCoreArithmeticMemPred44 → IsCoreArithmeticLePred384 → IsCoreArithmeticLePred200 → IsCoreArithmeticLePred192

def IsPrimeZmodEqZeroPred : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p)
  (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ) (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)),
  G.zmodDef_250 s ζ E σ y' x =
    ((up T s b x).map (G.CoreArithmeticModNs.map fun v : ArtinGaloisNs1088 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.primeZmodDef_38 ζ E σ)
def IsZmodEqZeroPred4 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.MatrixLinearNs126 → Arithmetic2.E.CoprimeLogStruct T Q J q y e →
  (∀ v, Arithmetic2.E.IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def IsCoreArithmeticLePred392 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), MatrixLinearNs104 T s m →
  (∀ x ∈ IsCombinatoricsGraphIffPred16 T s, x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) ∧ absDef_456 x ≤ 35 * m ^ 3) ∧ ((IsCombinatoricsGraphIffPred16 T s).map absDef_456).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ IsCombinatoricsGraphIffPred16 T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ IsCombinatoricsGraphIffPred16 T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ IsCombinatoricsGraphIffPred16 T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ IsCombinatoricsGraphIffPred16 T s
def IsCoreArithmeticEqPred380 : Prop := IsCoreArithmeticLePred350 → IsCoreArithmeticEqPred684 → IsCoreArithmeticEqPred1948 → IsCoreArithmeticMemPred44 → IsCoreArithmeticLePred384 → IsCoreArithmeticLePred392

def AbsStruct56 : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [ConvexMeasureNs2062 L₁] [Lattice L₂] [ConvexMeasureNs2062 L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |ConvexMeasureNs2062.val a - ConvexMeasureNs2062.val a'| ≤ α → |ConvexMeasureNs2062.val (a ⊓ b) - ConvexMeasureNs2062.val (a' ⊓ b')| ≤ β →
  |ConvexMeasureNs2062.rel a b - ConvexMeasureNs2062.rel a' b'| ≤ α + β
def IsPrimeAbsZmodEqZeroPred2 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : CoreArithmeticNs940 T s m dp w ε), MatrixLinearNs104 T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ)
    (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.IsAbsExistsPred308 T (IsCombinatoricsGraphIffPred16 T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P) -
      ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def IsCoreArithmeticEqPred2516 : Prop := IsPrimeZmodEqZeroPred → IsCoreArithmeticLePred392 → AbsStruct56 → IsPrimeAbsZmodEqZeroPred2
def AbsStruct108 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def IsAbsLePred102 : Prop := ∀ (k m : ℕ) (C γ convexMeasureDef_132 : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * convexMeasureDef_132 → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / convexMeasureDef_132 +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end Arithmetic2.E.CoreArithmeticNs2322
