module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticIff
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

open Classical in
def galoisPrimeDef (P : Nat.Primes) : 𝓞 L → PrimeZmodPrimeStruct P :=
  if hP : P ∈ w.IsMultiplicativeSpectrumPoint then w.ι P hP else fun _ => 0

end CombinatoricsGraphNs232

structure ConvexMeasureNs228 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (submoduleZmodDef_2 v).det = 1
  IsMatrixLePred24 : Pairwise fun v v' : Fin k => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 ≠ submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0
  inf_place_exp_le_lem_6 : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn
  prop_fld_1626 : (k : ℝ) * t₀ = lam
  coreArithmeticDef_2316 : Fin k → ConvexMeasureNs406 CombinatoricsGraphNs16
  val_fld_3394 : Fin k → ConvexMeasureNs406 CombinatoricsGraphNs16
  plus : ∀ v, (coreArithmeticDef_2316 v).CombinatoricsGraphNs34 ∧ (val_fld_3394 v).CombinatoricsGraphNs34
  abs_le_lem_2132 : ∀ v, norm_integral_eq_of_measurable_lem (w.W.F (coreArithmeticDef_2316 v)) ≤ σ ∧ norm_integral_eq_of_measurable_lem (w.W.F (val_fld_3394 v)) ≤ σ
  read : ∀ v, submoduleZmodDef_2 v 0 1 ≠ 0

namespace ConvexMeasureNs228
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {Hn : ℕ} {t₀ lam σ : ℝ}
  (D : ConvexMeasureNs228 w Hn t₀ lam σ)

open Classical in
def coreArithmeticDef_22 (P : Nat.Primes) (v : Fin D.k) : OnePoint (PrimeZmodPrimeStruct P) :=
  if w.galoisPrimeDef P (D.submoduleZmodDef_2 v 0 0) = 0 then OnePoint.infty
  else ((-(w.galoisPrimeDef P (D.submoduleZmodDef_2 v 0 1)) / w.galoisPrimeDef P (D.submoduleZmodDef_2 v 0 0) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))

def CoreArithmeticNs3170 (P : Nat.Primes) : Prop :=
  Function.Injective (D.coreArithmeticDef_22 P) ∧ ∀ v, D.coreArithmeticDef_22 P v ≠ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))

open Classical in
def IsPrimeExistsPred186 (P : Nat.Primes) (W : ConvexMeasureNs210 (PrimeZmodPrimeStruct P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • convexMeasureDef_844 (P : ℕ) (Finset.univ.image (D.coreArithmeticDef_22 P))
    (fun x => if h : ∃ v, D.coreArithmeticDef_22 P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.coreArithmeticDef_2316 h.choose)) ⊞₂ W.F (D.val_fld_3394 h.choose)) else 0)
    ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))

end ConvexMeasureNs228

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

open Classical in
def TensorLiouvilleStruct48 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (V : Fin 2 → towerBound → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, ConvexMeasureNs1910 i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → ConvexMeasureNs228 w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).CoreArithmeticNs3170 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V ∧
        (∑ θ, if (D θ).CoreArithmeticNs3170 P then
            dist ((D θ).IsPrimeExistsPred186 P (w.A.res P) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E))
              (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] E)
          else 0) / Fintype.card Θ ≤ o

def IsConvexMeasureLePred88 (ω : ConvexMeasureNs10) (S G : ℝ) (n : ℕ) (V : Fin 2 → towerBound → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.ConvexMeasureNs1088 ω S n (fun _ => ![a, c]) V B e →
      w.ConvexMeasureNs1088 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def IsConvexMeasureLePred152 (ω : ConvexMeasureNs10) (S G : ℝ) (n : ℕ) (V : Fin 2 → towerBound → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.ConvexMeasureNs1088 ω S n (fun _ => ![a, c]) V B e →
      w.ConvexMeasureNs74 ω S n (fun _ _ => a) β (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def IsZmodExistsPred4 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (V : Fin 2 → towerBound → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : towerBound → convexMeasureDef_696 w.D q, MatrixLinearNs1134 U ∧ V 0 = w.artinGaloisDef_1058 β U) ∧
    (∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (V 0) = (fun o => V 0 o + V 1 o) ∧ convex_measure_eq_lem_1760 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V ∧
      Indep (E 1) (mvpoly_poly_eq_lem_28 (V 0) (E 0))

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
