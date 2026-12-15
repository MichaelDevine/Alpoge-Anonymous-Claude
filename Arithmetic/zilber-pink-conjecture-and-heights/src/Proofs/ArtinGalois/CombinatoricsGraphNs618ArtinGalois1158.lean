module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp36
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum86

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_1158 (g : CoreArithmeticNs2422) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev artinGaloisDef_310 (p : CoreArithmeticNs226 L) : ℕ := (p.1.P : ℕ)

def artinGaloisDef_1386 (p : CoreArithmeticNs226 L) : ℕ := idealNormIdealIdealDef L p.1.P (RingHom.ker p.1.ι)

abbrev ArtinGaloisStruct538 (κ : Type) (Ps : Finset (CoreArithmeticNs226 L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def absDef_88 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (g : CoreArithmeticNs2422) (T : ℝ) (n : ℕ) (q : κ → ℕ) : ArtinGaloisStruct538 κ Ps n → ℕ :=
  Sum.elim q fun x => coreArithmeticDef_1414 (artinGaloisDef_310 x.1.1) (artinGaloisDef_1158 g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def absDef_386 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) :
    ArtinGaloisStruct538 κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (IsConvexMeasureLePred18 g σ n (iA x.2.1) (artinGaloisDef_970 x.2.1) (logDef_60 g (iA x.2.1) (artinGaloisDef_310 x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').convex_measure_eq_lem_2594

def artinGaloisDef_1122 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : ArtinGaloisStruct538 κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def coreArithmeticDef_1476 (g : CoreArithmeticNs2422) (T : ℝ) : CoreArithmeticNs2422 :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def IsArtinGaloisLePred184 (w : CombinatoricsGraphNs232 L) (sc sc₂ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.ArtinGaloisNs1530 c₂ sc₂ (coreArithmeticDef_1476 g sc.T)

structure ArtinGaloisNs1908 (w : CombinatoricsGraphNs232 L) (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L))
    (s : κ → CoreArithmeticNs226 L → ℝ) : Prop where
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  deriv_norm_eventually_lem : MatrixLinearNs1134 (fun o α => (X α o, V α o))
  IsDisjointAbsPrimeEventuallyPred : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.artinGaloisDef_1328 < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((artinGaloisDef_970 α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure ArtinGaloisStruct322 (w : CombinatoricsGraphNs232 L) (c : ℕ) (sc sc₂ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α))
    (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) where
  witt_fld : Type
  [val_fld_5144 : Fintype witt_fld]
  [val_fld_3410 : DecidableEq witt_fld]
  Z : towerBound → witt_fld
  deriv_norm_eventually_lem : MatrixLinearNs1134 (fun o => ((fun α => (X α o, V α o)), Z o))
  MatrixLinearNs1282 : w.W.M.F
  coreArithmeticDef_824 : ConvexMeasureConeNs14 MatrixLinearNs1282
  fix : ConvexMeasureConeNs2 Z MatrixLinearNs1282
  abs_le_lem_2132 : norm_integral_eq_of_measurable_lem MatrixLinearNs1282 ≤ sc.T ^ 4
  approx : w.ConvexMeasureNs14 MatrixLinearNs1282 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [prop_fld_1292 : ∀ γ : ArtinGaloisStruct538 κ Ps sc.n, NeZero (absDef_88 (Ps := Ps) g sc.T sc.n q γ)]
  prop_fld_274 : ∀ γ : ArtinGaloisStruct538 κ Ps sc.n, towerBound → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g sc.T sc.n q γ)
  prop_fld_1042 : ∀ α, prop_fld_274 (Sum.inl α) = X α
  h_exists_hyp_306 : ∀ x, ∃ f : witt_fld → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, prop_fld_274 (Sum.inr x) o = f (Z o)
  val_fld_5478 : MatrixLinearNs1134 (fun o => ((fun γ => prop_fld_274 γ o), (fun α => V α o)))
  Λ : w.ConvexMeasureNs1988 sc₂ (ArtinGaloisStruct538 κ Ps sc.n) (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) (sc₂.T ^ 5)⁻¹
  witt_eq_of_prime_lem_20 : Λ.IsConvexMeasureExistsPred2 prop_fld_274 = w.artinGaloisDef_958 J X ⊞₂ MatrixLinearNs1282
  artin_galois_le_lem_314 : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
