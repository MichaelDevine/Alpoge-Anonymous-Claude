import Proofs.PolynomialRings.EConstantM

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

variable (T : Arithmetic2.WittSubspaceNs848)

def ArtinGaloisNs1088 : Type := T.V × Bool
instance : Zero (ArtinGaloisNs1088 T) := ⟨(T.o, false)⟩
abbrev ArtinGaloisNs1958 : Type := G.CoreArithmeticModNs T.dep (ArtinGaloisNs1088 T)
def ArtinGaloisNs1958.ConvexMeasureSitesNs2 (m : ℕ) (a : ArtinGaloisNs1958 T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def ArtinGaloisNs1958.ArtinGaloisNs22 (a : ArtinGaloisNs1958 T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def ArtinGaloisNs1958.absDef_18 : Option T.V → ArtinGaloisNs1958 T → Prop
  | some z, a => a.y = (z, true) ∨ ArtinGaloisNs1958.ArtinGaloisNs22 T a
  | none, a => a.y.2 = false
def up (s : CoreArithmeticNs3364) (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) : ArtinGaloisJoinNs (ArtinGaloisNs1958 T) :=
  x.polynomial_rings_eq_lem_4 fun a => G.CoreArithmeticNs3364.S T.dep s (G.absDef_576 (fun v => ((v, b) : ArtinGaloisNs1088 T)) a)

structure CoreArithmeticNs940 (s : CoreArithmeticNs3364) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : CoreArithmeticExtendNs4 𝔏]
  val : ArtinGaloisNs1958 T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  primeDef_258 : Arithmetic2.WittSubspaceNs74 T.ι T.V → Arithmetic2.ArtinGaloisNs2550 T.ι T.V → 𝔏 → 𝔏 → ℝ
  prop_fld_1432 : ∀ x x' : ArtinGaloisJoinNs (ArtinGaloisNs1958 T), 0 ≤ io (x.eval val) (x'.eval val)
  convex_measure_le_lem_498 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', primeDef_258 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ConvexMeasureNs2062.rel S S'
  convex_measure_le_lem_3112 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', primeDef_258 r f S S'' ≤ primeDef_258 r f S S' + primeDef_258 r f S' S''
  convex_measure_le_lem_1374 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)) S, primeDef_258 r f (x.eval val ⊔ x'.eval val) S ≤
    primeDef_258 r f (x.eval val) S + primeDef_258 r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  convex_measure_le_lem_662 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)) S, primeDef_258 r f S (x.eval val ⊓ x'.eval val) ≤
    primeDef_258 r f S (x.eval val) + primeDef_258 r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)), x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) → absDef_456 x ≤ w → Ψ v (x.eval val) ≤ ε
  matrix_linear_le_of_matrix_lem_70 : ∀ v (x x' : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  matrix_linear_eq_zero_lem_1696 : ∀ v a, ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a → ArtinGaloisNs1958.absDef_18 T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, primeDef_258 r f (val (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s ((r.z, true) : ArtinGaloisNs1088 T) {f.ϖ} r.θ))
    (val (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s (0 : ArtinGaloisNs1088 T) {f.ϖ} (f.g + r.θ))) ≤ ε
  convex_measure_eq_lem_632 : ∀ r ∈ T.rules, ∀ x x' : ArtinGaloisJoinNs (ArtinGaloisNs1958 T), x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) → x'.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) → x.CoreArithmeticNs186 (ArtinGaloisNs1958.absDef_18 T (some r.z)) →
    x'.CoreArithmeticNs186 (ArtinGaloisNs1958.absDef_18 T none) → absDef_456 x + absDef_456 x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * ConvexMeasureNs2062.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => primeDef_258 r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] CoreArithmeticNs940.rk

def IsCombinatoricsGraphIffPred16 (s : CoreArithmeticNs3364) : List (ArtinGaloisJoinNs (ArtinGaloisNs1958 T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T}
structure MatrixLinearNs104 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) : Prop where
  wf : T.MatrixLinearNs126
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  core_arithmetic_mem_lem_184 : 1 ≤ m * s.N

variable (T)
def CoreArithmeticNs940.ev {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : CoreArithmeticNs940 T s m dp w ε) (b : Bool)
    (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end Arithmetic2.E.CoreArithmeticNs2322
