module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ConvexMeasureLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs1050
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Abs344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConeConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart51

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureConeNs10

variable {p : ℕ} [Fact p.Prime]

def zmodZmodDef_38 (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

structure ConvexMeasureNs1686 (W : primeZmodDef_40 p) (n : ℕ) (v : ℤ) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (I₀ : Finset CombinatoricsGraphNs16)
    (L L' : towerBound → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : towerBound → ZMod (p ^ (n + 1))
  E₂ : towerBound → ZMod (p ^ (n + 1))
  R : towerBound → ρ
  R' : towerBound → ρ
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun o => (E₁ o, E₂ o, R o, R' o)
  zmod_eq_fld_2 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o
  zmod_eq_fld : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_zmod_hyp_8 o
  val_fld_5424 : IsConvexMeasureEqPred184 L (IsPrimeLePred116 I₀)
  val_fld_3596 : IsConvexMeasureEqPred184 L' (IsPrimeLePred116 I₀)
  sum_ne_zero_of_abs_lem : dist (IsMvpolyPolyIdealEqZeroPred12 W L) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E₁ R)) ≤ η
  mvpoly_poly_val_iff_lem_2 : dist (IsMvpolyPolyIdealEqZeroPred12 W L') (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  val_fld_1936 : dist (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (IsMvpolyPolyIdealEqZeroPred12 W fun o => (E₁ o, h_zmod_hyp_8 o, R o, R' o)) ≤ η

attribute [instance] ConvexMeasureNs1686.fin ConvexMeasureNs1686.dec

namespace ConvexMeasureNs1686

variable {W : primeZmodDef_40 p} {n : ℕ} {v : ℤ} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {I₀ : Finset CombinatoricsGraphNs16} {L L' : towerBound → ℤ} {η : ℝ}
  (M : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η)

def IsMvpolyPolyEqPred104 : towerBound → ZMod p × M.ρ := fun o => (zmodZmodDef_38 p n (M.E₁ o), M.R o)

def zmodDef_16 : towerBound → ZMod p × M.ρ :=
  fun o => (zmodZmodDef_38 p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

theorem convex_measure_lt_lem_274 : MatrixLinearNs1134 (fun o => ((h_step_hyp_41600 o, h_zmod_hyp_8 o), M.IsMvpolyPolyEqPred104 o)) ∧ MatrixLinearNs1134 (fun o => ((h_step_hyp_41600 o, h_zmod_hyp_8 o), M.zmodDef_16 o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  refine ⟨zmod_eq_lem_284 (v : ZMod (p ^ n)) M.deriv_norm_eventually_lem M.zmod_eq_fld_2 M.zmod_eq_fld, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.deriv_norm_eventually_lem.comp (convex_measure_eq_lem_4216 sh)
  refine zmod_eq_lem_284 ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.zmod_eq_fld
  rw [zmod_eq_lem_936, M.zmod_eq_fld_2, M.zmod_eq_fld]
  ring

variable [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)

open ConvexMeasureNs2138 ConvexMeasureNs444 in
theorem zmod_eq_lem_582 (hW : IsConvexMeasureIffPred8) {ω : ℕ → ℝ → ℝ≥0} (hω : ConvexMeasureNs1910 n ω) (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) :
    (primeZmodDef_20 S n ω (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n ω h_zmod_hyp_8) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 M.E₁ M.R) =
        (primeZmodDef_20 S n (wittSubspaceDef_610 ω n) (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n ω h_zmod_hyp_8) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 W M.IsMvpolyPolyEqPred104 ∧
      (primeZmodDef_20 S n ω (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n ω h_zmod_hyp_8) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (primeZmodDef_20 S n (wittSubspaceDef_610 ω n) (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n ω h_zmod_hyp_8) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 W M.zmodDef_16 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.convex_measure_lt_lem_274
  have core_arithmetic_le_lem_4728 : Indep (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8) M.IsMvpolyPolyEqPred104 := MatrixLinearNs1134.mvpoly_poly_val_le_lem h1
  have core_arithmetic_le_lem_2850 : Indep (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8) M.zmodDef_16 := MatrixLinearNs1134.mvpoly_poly_val_le_lem h2
  refine ⟨?_, ?_⟩
  · refine convex_measure_eq_of_zmod_lem_90 S hW hω (fun o => M.zmod_eq_fld_2 o) (core_arithmetic_eq_lem_11714 h_step_hyp_59994 _) ?_
    refine core_arithmetic_le_lem_4728.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) = (h_step_hyp_41600 o' + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o', h_zmod_hyp_8 o')
    rw [a, b]
  · have h_step_hyp_26672 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o := by
      intro o
      rw [zmod_eq_lem_764, map_add, map_mul, map_natCast, ← zmod_eq_lem_764, ← zmod_eq_lem_764, M.zmod_eq_fld_2, M.zmod_eq_fld]
      push_cast
      ring
    refine convex_measure_eq_of_zmod_lem_90 S hW hω h_step_hyp_26672 (core_arithmetic_eq_lem_11714 h_step_hyp_59994 _) ?_
    refine core_arithmetic_le_lem_2850.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) = (h_step_hyp_41600 o' + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o', h_zmod_hyp_8 o')
    rw [a, b]

def IsLogNeZeroPred (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (primeZmodDef_20 S (n + 1) (ConvexMeasureNs2138.polynomial_rings_mem_lem_360 t lam e om n) M.E₁ ⊞₂ primeZmodDef_20 S (n + 1) (ConvexMeasureNs2138.absDef_26 t lam e om n) M.E₂) ⊞₂
    IsMvpolyPolyIdealEqZeroPred12 W M.R

def zmodDef_86 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (primeZmodDef_20 S (n + 1) (ConvexMeasureNs2138.polynomial_rings_mem_lem_360 t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      primeZmodDef_20 S (n + 1) (ConvexMeasureNs2138.absDef_26 t lam e om n) M.E₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W M.R'

open ConvexMeasureNs2138 in
theorem zmod_eq_lem_784 (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) :
    mid (M.IsLogNeZeroPred S t lam e om) (M.zmodDef_86 S t lam e om) =
      Cone.zmodDef_164 S n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (fun o => (M.E₁ o, h_zmod_hyp_8 o, M.R o, M.R' o)) := by
  exact AnalyticZeroFree.ConvexMeasureConeNs10.convex_measure_prop_of_prime_zmod_lem_32 S hW h h_step_hyp_59994 M.deriv_norm_eventually_lem M.zmod_eq_fld_2 M.zmod_eq_fld

open ConvexMeasureNs2138 in
theorem zmod_eq_lem_112 {h_eq_hyp_66 ϱ : ℝ} (hH : IsZmodZmodLePred8 S n I₀ ![h_step_hyp_41600, h_zmod_hyp_8] h_eq_hyp_66 ϱ) (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) (h_lt_hyp_82 : MatrixLinearNs1520 + n ≤ ϱ) (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) :
    ConvexMeasureNs1050 I₀ (h_eq_hyp_66 + 2 * η)
        ((primeZmodDef_20 S n om (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n om h_zmod_hyp_8) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 M.E₁ M.R)) ∧
      ConvexMeasureNs1050 I₀ (h_eq_hyp_66 + 2 * η)
        ((primeZmodDef_20 S n om (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n om h_zmod_hyp_8) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      ConvexMeasureNs1050 I₀ (h_eq_hyp_66 + 2 * η) (M.IsLogNeZeroPred S t lam e om) ∧ ConvexMeasureNs1050 I₀ (h_eq_hyp_66 + 2 * η) (M.zmodDef_86 S t lam e om) := by
  have hη : 0 ≤ η := le_trans dist_nonneg M.sum_ne_zero_of_abs_lem
  have hi₀ : i₀ ≤ n := by
    have := h.prop_fld_2204
    have h2 : 0 < 1 / (2 * e) := by have := h.polynomial_rings_lt_lem_40; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hst : ConvexMeasureNs1910 n om := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.convex_measure_eq_lem_2594
    exact ⟨h₁, h₂, h₃, fun m hm => h₄ m (hi₀.trans hm)⟩
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.matrix_linear_le_lem_2158 i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hA : ConvexMeasureNs1050 I₀ h_eq_hyp_66 (primeZmodDef_20 S n om (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n om h_zmod_hyp_8) :=
    hH om om hst hst hb hb v
  have hA' : ConvexMeasureNs1050 I₀ h_eq_hyp_66
      (primeZmodDef_20 S n om (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 S n om h_zmod_hyp_8) :=
    hH om om hst hst hb hb (v + p)
  have h_step_hyp_37278 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 M.E₁ M.E₂) (mvpoly_poly_eq_lem_28 M.R M.R')) :=
    M.deriv_norm_eventually_lem.comp (convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (mvpoly_poly_eq_lem_28 M.E₁ M.E₂) (mvpoly_poly_eq_lem_28 M.R M.R') := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_37278
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 M.E₁ M.E₂) := h_step_hyp_37278.computable_eq_lem_10
  have hIR : Indep M.R (mvpoly_poly_eq_lem_28 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm
  have h_step_hyp_51242 : Indep M.R' (mvpoly_poly_eq_lem_28 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := core_arithmetic_eq_lem_11714 hU _
  have h_step_hyp_44068 : Indep M.R' (mvpoly_poly_eq_lem_28 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := by
    refine h_step_hyp_51242.mono (fun _ _ h => h) (fun o o' h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o, M.E₂ o) = (M.E₁ o' + (p : ZMod (p ^ (n + 1))) * M.E₂ o', M.E₂ o')
    rw [h1, h2]
  have h_deg_eq_hyp : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o := by
    intro o
    rw [zmod_eq_lem_936, M.zmod_eq_fld_2, M.zmod_eq_fld]
    push_cast
    ring
  obtain ⟨-, -, h_mem_hyp_1054, haS⟩ := convex_measure_prop_lem_820 h
  have h_lt_hyp_1714 : 0 ≤ ϱ := by
    have := h.matrix_linear_le_lem_2158 0 0
    have := (om 0 0).coe_nonneg
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a₀ : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then polynomial_rings_mem_lem_360 t lam e om n i μ - 1 else 0
  have ha₀ : ConvexMeasureNs1910 n a₀ := by
    refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
    · by_cases hm : m < n
      · simp only [a₀, hm, ↓reduceIte]
        exact (haS.1 m).sub measurable_const
      · simp only [a₀, hm, ↓reduceIte]
        exact measurable_const
    · obtain ⟨B, hB⟩ := haS.2.1
      refine ⟨B, fun m μ => ?_⟩
      simp only [a₀]
      split_ifs
      · exact tsub_le_self.trans (hB m μ)
      · exact bot_le
    · simp only [a₀]
      split_ifs with h1 h2
      · exact tsub_le_tsub_right (haS.2.2.1 m μ) 1
      · exact absurd (by omega : m < n) h2
      · exact bot_le
      · exact le_rfl
    · funext μ
      simp [a₀, show ¬ m < n by omega]
  have h_integral_hyp_50 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, polynomial_rings_mem_lem_360 t lam e om n i μ = (a₀ + Cone.IsPrimeZmodLtPred4 (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    rw [hW.1 p] at hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hy := convex_measure_prop_lem_416 h hμ0
    have hca := convex_measure_lt_lem_294 h hμ0 i
    simp only [Pi.add_apply, Cone.IsPrimeZmodLtPred4, a₀]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      have IsSumExistsPred28 : (1 : ℝ≥0) ≤ polynomial_rings_mem_lem_360 t lam e om n i μ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one, hca.2.2.2 hi.le]
        have h0 : (0 : ℝ) ≤ coeff_eq_lem_8 om μ i := (om i μ).coe_nonneg
        have hq := (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 hy i).1
        unfold CoreArithmeticNs2462.a'
        linarith
      rw [tsub_add_cancel_of_le IsSumExistsPred28]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [hca.2.2.2 le_rfl, NNReal.coe_one]
      have hz : coeff_eq_lem_8 om μ i = 0 := by simp [coeff_eq_lem_8, h.convex_measure_eq_lem_2594.2.2.2 i hi₀]
      have hq : CoreArithmeticNs2462.q e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i i = 0 := by
        unfold CoreArithmeticNs2462.q CoreArithmeticNs2462.ackermannBound
        rw [Finset.Ioo_self, Finset.sum_empty, (CoreArithmeticNs2462.core_arithmetic_eq_zero_lem_694 hy).2 i (by omega)]
        split_ifs <;> simp [hy.val_fld_5790.le]
      unfold CoreArithmeticNs2462.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hb₀ : ∀ i μ, (a₀ i μ : ℝ) ≤ ϱ := by
    intro i μ
    simp only [a₀]
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := convex_measure_prop_lem_416 h hμ
        have hca := convex_measure_lt_lem_294 h hμ i
        have hq := CoreArithmeticNs2462.core_arithmetic_le_lem_2670 hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ h_lt_hyp_1714
        unfold CoreArithmeticNs2462.a'
        have := h.matrix_linear_le_lem_2158 i μ
        have : coeff_eq_lem_8 om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [ConvexMeasureNs2138.polynomial_rings_mem_lem_360, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ, h_lt_hyp_1714]
    · simpa using h_lt_hyp_1714
  have hbc : ∀ i μ, (absDef_26 t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := convex_measure_prop_lem_416 h hμ
        have hca := convex_measure_lt_lem_294 h hμ i
        have hq := CoreArithmeticNs2462.core_arithmetic_le_lem_2670 hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold CoreArithmeticNs2462.c'
        have := h.matrix_linear_le_lem_2158 i μ
        have : coeff_eq_lem_8 om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [ConvexMeasureNs2138.absDef_26, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ, h_lt_hyp_1714]
    · rw [h_mem_hyp_1054.2.2.2 i (not_lt.1 hi)]
      simpa using h_lt_hyp_1714
  refine ⟨((hA.box (convex_measure_prop_lem_90 M.val_fld_5424 M.sum_ne_zero_of_abs_lem)).mono (by linarith)),
    ((hA'.box (convex_measure_prop_lem_90 M.val_fld_3596 M.mvpoly_poly_val_iff_lem_2)).mono (by linarith)), ?_, ?_⟩
  · have heq := convex_measure_prop_of_zmod_lem_214 S hW (A := M.E₁) (B := M.E₂) (submoduleAbsDef_18 := M.R)
      (SchemesCurvesNs64 := fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (F₂ := h_zmod_hyp_8) ha₀ h_mem_hyp_1054 h_integral_hyp_50 M.zmod_eq_fld_2 M.zmod_eq_fld hU hIR
    unfold IsLogNeZeroPred
    rw [heq]
    exact ((hH a₀ (absDef_26 t lam e om n) ha₀ h_mem_hyp_1054 hb₀ hbc v).box (convex_measure_prop_lem_90 M.val_fld_5424 M.sum_ne_zero_of_abs_lem)).mono (by linarith)
  · have heq := convex_measure_prop_of_zmod_lem_214 S hW (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) (B := M.E₂)
      (submoduleAbsDef_18 := M.R') (SchemesCurvesNs64 := fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) (F₂ := h_zmod_hyp_8) ha₀ h_mem_hyp_1054 h_integral_hyp_50
      h_deg_eq_hyp M.zmod_eq_fld hU' h_step_hyp_44068
    unfold zmodDef_86
    rw [heq]
    exact ((hH a₀ (absDef_26 t lam e om n) ha₀ h_mem_hyp_1054 hb₀ hbc (v + p)).box (convex_measure_prop_lem_90 M.val_fld_3596 M.mvpoly_poly_val_iff_lem_2)).mono
      (by linarith)

end ConvexMeasureNs1686

private theorem convex_measure_eq_lem_4416 (H N' : ℕ) (v : ℤ) : IsConvexMeasureEqPred184 (coreArithmeticDef_2752 H N' v) (IsPrimeLePred116 (coreArithmeticDef_112 H N')) := by
  intro ω ω' h
  have h₀ : ω (val_iff_lem_8 H 0) = ω' (val_iff_lem_8 H 0) := by
    simpa [IsPrimeLePred116] using congrFun h ⟨val_iff_lem_8 H 0, by simp [coreArithmeticDef_112]⟩
  have h₁ : ω (val_iff_lem_8 N' 1) = ω' (val_iff_lem_8 N' 1) := by
    simpa [IsPrimeLePred116] using congrFun h ⟨val_iff_lem_8 N' 1, by simp [coreArithmeticDef_112]⟩
  have h₂ : ω (val_iff_lem_8 N' 2) = ω' (val_iff_lem_8 N' 2) := by
    simpa [IsPrimeLePred116] using congrFun h ⟨val_iff_lem_8 N' 2, by simp [coreArithmeticDef_112]⟩
  simp only [coreArithmeticDef_2752, coreArithmeticDef_852, coreArithmeticDef_2252, core_arithmetic_iff_lem_206, artinGaloisDef_50, h₀, h₁, h₂]

theorem ConvexMeasureNs1756.convex_measure_nonempty_of_abs_zmod_lem {n H N' H' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (core_arithmetic_eq_lem_15176 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_lt_hyp_1960 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {τ : ℝ} (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : ConvexMeasureNs1756 p n H N' v h_step_hyp_41600 h_zmod_hyp_8 τ) (W : primeZmodDef_40 p) :
    Nonempty (ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 (coreArithmeticDef_112 H N') (coreArithmeticDef_2752 H N' v) (coreArithmeticDef_2752 H N' (v + p))
      (2 * artinGaloisDef_72 τ (2 * Real.log (H * N') + 2))) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.convex_measure_le_lem_2762 hH hN hHp core_arithmetic_eq_lem_15176 hv' h_lt_hyp_1960 hQ h_step_hyp_59994 h_step_hyp_15398 hτ₁ W
  exact ⟨{
    ρ := Fin (zmodDef_372 p n H N')
    E₁ := L.E₁
    E₂ := L.E₂
    R := L.R
    R' := L.R'
    deriv_norm_eventually_lem := L.deriv_norm_eventually_lem
    zmod_eq_fld_2 := L.zmod_eq_fld_2
    zmod_eq_fld := L.zmod_eq_fld
    val_fld_5424 := convex_measure_eq_lem_4416 H N' v
    val_fld_3596 := convex_measure_eq_lem_4416 H N' (v + p)
    sum_ne_zero_of_abs_lem := h₁
    mvpoly_poly_val_iff_lem_2 := h₂
    val_fld_1936 := h₃ }⟩

end AnalyticZeroFree
