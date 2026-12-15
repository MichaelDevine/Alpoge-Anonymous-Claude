module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticIff
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

structure ConvexMeasureNs228 (A : MatrixLinearNs110) (Hn : ℕ) (t₀ lam σ : ℝ) where
  k : ℕ
  submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  det_eq : ∀ v, (submoduleZmodDef_2 v).det = 1
  IsMatrixLePred24 : Pairwise fun v v' : Fin k => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 ≠ submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0
  sup_le : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn
  prop_fld_1626 : (k : ℝ) * t₀ = lam
  coreArithmeticDef_2316 : Fin k → ConvexMeasureNs406 CombinatoricsGraphNs16
  val_fld_3394 : Fin k → ConvexMeasureNs406 CombinatoricsGraphNs16
  plus : ∀ v, (coreArithmeticDef_2316 v).CombinatoricsGraphNs34 ∧ (val_fld_3394 v).CombinatoricsGraphNs34
  abs_le_lem_2132 : ∀ v, norm_integral_eq_of_measurable_lem (A.F (coreArithmeticDef_2316 v)) ≤ σ ∧ norm_integral_eq_of_measurable_lem (A.F (val_fld_3394 v)) ≤ σ
  read : ∀ v, submoduleZmodDef_2 v 0 1 ≠ 0

namespace ConvexMeasureNs228
variable {A : MatrixLinearNs110} {Hn : ℕ} {t₀ lam σ : ℝ} (D : ConvexMeasureNs228 A Hn t₀ lam σ)

open Classical in
def coreArithmeticDef_22 (P : Nat.Primes) (v : Fin D.k) : OnePoint (PrimeZmodPrimeStruct P) :=
  if ((D.submoduleZmodDef_2 v 0 0 : ℤ) : PrimeZmodPrimeStruct P) = 0 then OnePoint.infty
  else ((-((D.submoduleZmodDef_2 v 0 1 : ℤ) : PrimeZmodPrimeStruct P) / ((D.submoduleZmodDef_2 v 0 0 : ℤ) : PrimeZmodPrimeStruct P) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))

def CoreArithmeticNs3170 (P : Nat.Primes) : Prop :=
  Function.Injective (D.coreArithmeticDef_22 P) ∧ ∀ v, D.coreArithmeticDef_22 P v ≠ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))

open Classical in
def IsPrimeExistsPred186 (P : Nat.Primes) (W : ConvexMeasureNs210 (PrimeZmodPrimeStruct P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • convexMeasureDef_844 (P : ℕ) (Finset.univ.image (D.coreArithmeticDef_22 P))
    (fun x => if h : ∃ v, D.coreArithmeticDef_22 P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.coreArithmeticDef_2316 h.choose)) ⊞₂ W.F (D.val_fld_3394 h.choose)) else 0)
    ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))

end ConvexMeasureNs228

def convexMeasureDef_308 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (CoreArithmeticNs3406.convexMeasureDef_308 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def convexMeasureDef_146 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (CoreArithmeticNs3406.convexMeasureDef_146 e (fun j => (om j μ : ℝ)) i).toNNReal

def matrixLinearDef_20 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (CoreArithmeticNs3406.matrixLinearDef_20 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def card_exists_lem_2 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N i).toNNReal

open Classical in
def TensorLiouvilleStruct48 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (V : Fin 2 → towerBound → ℤ) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, ConvexMeasureNs1910 i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → ConvexMeasureNs228 w.A Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).CoreArithmeticNs3170 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 (tau_2 S) E V ∧
        (∑ θ, if (D θ).CoreArithmeticNs3170 P then
            dist ((D θ).IsPrimeExistsPred186 P (w.A.res P) (w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E)) (w.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_308 γ e om, convexMeasureDef_146 e om] E)
          else 0) / Fintype.card Θ ≤ o

def IsConvexMeasureLePred88 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G : ℝ) (n : ℕ) (V : Fin 2 → towerBound → ℤ) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.ConvexMeasureNs1088 ω S n (fun _ => ![a, c]) V B e →
      w.ConvexMeasureNs1088 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V (B + S ^ 30)
        (e + 2 / S)

def IsConvexMeasureLePred152 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G : ℝ) (n : ℕ) (V : Fin 2 → towerBound → ℤ) (q : ℕ) [NeZero q] : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.ConvexMeasureNs1088 ω S n (fun _ => ![a, c]) V B e →
      w.ConvexMeasureNs74 ω S n (fun _ _ => a) (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def IsZmodExistsPred4 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (V : Fin 2 → towerBound → ℤ) (q : ℕ) [NeZero q] (CoreArithmeticNs1650 : ℕ) : Prop :=
  (∃ U : towerBound → ZMod q, MatrixLinearNs1134 U ∧ V 0 = core_arithmetic_iff_lem_206 U) ∧
    (∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (V 0) = (fun o => V 0 o + (CoreArithmeticNs1650 : ℤ) * V 1 o) ∧ convex_measure_eq_lem_1760 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ¬ (P : ℕ) ∣ CoreArithmeticNs1650 ∧
      ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 (tau_2 S) E V ∧ Indep (E 1) (mvpoly_poly_eq_lem_28 (V 0) (E 0))

end AnalyticZeroFree
