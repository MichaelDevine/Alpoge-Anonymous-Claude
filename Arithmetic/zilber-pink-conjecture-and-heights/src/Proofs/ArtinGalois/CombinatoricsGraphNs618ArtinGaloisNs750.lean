module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.CoreArithmetic.FieldConvexMeasureEq
public import Proofs.CoreArithmetic.FieldMatrixDetLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsLe1692
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe722
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart24
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart35
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart14

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure ArtinGaloisNs750 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (p : CoreArithmeticNs226 L) where
  MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ Unit h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 c sc g
  prop_fld_1388 : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : ArtinGaloisStruct100 MatrixLinearNs2022 F
  lo : ℝ
  hi : ℝ
  convex_measure_le_lem_1784 : g.β ≤ lo
  lo_le : lo ≤ hi
  sum_le_lem_802 : hi ≤ g.β * sc.T ^ 2
  coreArithmeticDef_804 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  val_fld_3358 : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (MatrixLinearNs2022.τ • ul v)
  off : ∀ v v', MatrixLinearNs2022.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  inf_place_exp_le_lem_6 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, (w.res p).CoreArithmeticNs28 cur.D.matrixLinearDef_38 ((p.1.ι (MatrixLinearNs2022.τ • ul v) : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

abbrev Y : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ())) := D.MatrixLinearNs2022.U (.inr ())

def polynomialRingsDef_44 : ConvexMeasureNs1422 (primePrimeDef_4 p.1.P) (w.A.res p.1.P).M := (w.res p).IsConvexMeasureEqZeroPred14 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal

def IsConvexMeasureExistsPred2 (v : C) : OnePoint (PrimeZmodPrimeStruct p.1.P) := ((p.1.ι (D.MatrixLinearNs2022.τ • D.ul v) : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P))

def zmodDef_102 (v : C) : towerBound → convexMeasureDef_696 w.D N := w.zmodDef_188 1 D.MatrixLinearNs2022.X fun o => D.ul v * w.artinGaloisDef_1058 1 D.Y o

def sumDef_106 : ℝ := ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (some (.inr ()), τ'))

def sumDef_244 : ℝ := ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (none, τ'))

def mvpolyPolyProdDef_8 : ℝ := D.sumDef_244 + ∑ γ : σ₀, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (some (.inl γ), τ'))

def o (h_step_hyp_58908 : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def artinGaloisDef_346 (h_step_hyp_58908 : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def artinGaloisDef_692 : ArtinGaloisNs650.Data2 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p := { D with }

variable {D}

abbrev CoreArithmeticNs2796 {Γ : Type} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p) (Z : towerBound → Γ) : (w.A.res p.1.P).M.F :=
  IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z

variable (D)

theorem convex_measure_eq_lem_2858 : D.polynomialRingsDef_44.ConvexMeasureNs310 :=
  (w.res p).core_arithmetic_eq_lem_9992 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal

theorem artin_galois_le_lem_3584 (t : ℝ≥0) (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.sumDef_106 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 - D.polynomialRingsDef_44.matrix_linear_le_lem_12 :=
  D.artinGaloisDef_692.artin_galois_le_lem_3584 t core_arithmetic_eq_lem_1284 ht ht'

theorem artin_galois_le_lem_948 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.mvpolyPolyProdDef_8 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (D.IsConvexMeasureExistsPred2 v) (t • D.CoreArithmeticNs2796 fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o)) D.polynomialRingsDef_44 :=
  D.artinGaloisDef_692.artin_galois_le_lem_948 v t ht

theorem matrix_linear_eq_zero_lem_292 (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_244 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (t • D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) D.polynomialRingsDef_44 :=
  D.artinGaloisDef_692.matrix_linear_eq_zero_lem_292 t ht

theorem artin_galois_le_lem_2020 (t : ℝ≥0) (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (t • D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) D.polynomialRingsDef_44 - D.polynomialRingsDef_44.matrix_linear_le_lem_12 :=
  D.artinGaloisDef_692.artin_galois_le_lem_2020 t core_arithmetic_eq_lem_1284 ht ht'

theorem artin_galois_prop_of_log_lem_6 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.MatrixLinearNs2022.τ • u) = p.1.ι (D.MatrixLinearNs2022.τ • D.ul v)) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x) :
    dist (D.polynomialRingsDef_44.convex_measure_eq_lem_120 (D.IsConvexMeasureExistsPred2 v)) (w.primeDef_126 p x) ≤ D.artinGaloisDef_346 :=
  D.artinGaloisDef_692.artin_galois_prop_of_log_lem_6 u hu hh v huv V₀ h_step_hyp_53970 hpr x hx

theorem artin_galois_prop_of_log_lem_12 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.MatrixLinearNs2022.τ • u) = p.1.ι (D.MatrixLinearNs2022.τ • D.ul v)) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.MatrixLinearNs2022.MatrixLinearNs298) :
    t * norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) ^ 2 - t * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) + 1) * sc.T ^ (-8 : ℤ) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (D.IsConvexMeasureExistsPred2 v) (t • w.primeDef_126 p x) D.polynomialRingsDef_44 :=
  D.artinGaloisDef_692.artin_galois_prop_of_log_lem_12 u hu hh v huv V₀ h_step_hyp_53970 hpr x hx t ht

theorem artin_galois_le_lem_2224 (B : WittSubspaceNs122) (hB : B.Is fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o, D.Y o)) :
    -(D.mvpolyPolyProdDef_8 + D.sumDef_106) - D.o / (g.β * sc.T ^ 2) ≤
      tensorLiouvilleDef_126 D.polynomialRingsDef_44 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (w.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W))) :=
  D.artinGaloisDef_692.artin_galois_le_lem_2224 B hB

theorem matrix_linear_le_lem_882 : D.polynomialRingsDef_44.matrix_linear_le_lem_12 ≤ (D.cur.k * D.MatrixLinearNs2022.D₁ + D.cur.err) / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := by
  have hA : 0 ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := le_trans g.val_fld_5168.le D.MatrixLinearNs2022.prop_fld_398
  have h1 := (w.res p).matrix_det_le_lem_22 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.matrix_linear_le_lem_882 (by positivity))

theorem artin_galois_le_of_log_lem_2 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x) :
    norm_integral_eq_of_measurable_lem D.polynomialRingsDef_44 ^ 2 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) ^ 2 + (norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.artinGaloisDef_692.artin_galois_le_of_log_lem_2 u hu hh V₀ h_step_hyp_53970 hpr x hx

theorem artin_galois_le_lem_62 (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ)) D.MatrixLinearNs2022.V x) :
    norm_integral_eq_of_measurable_lem D.polynomialRingsDef_44 ^ 2 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) ^ 2 + (norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.artinGaloisDef_692.artin_galois_le_lem_62 x hx

end ArtinGaloisNs750

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
