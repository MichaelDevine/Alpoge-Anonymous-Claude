module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2
import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.CombinatoricsGraphNs364

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28 ArtinDedekindLSeries.ConvexMeasureNs188

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def IsInjCardAbsLePred {G : Type} {κ r : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ r → ℤ)) (N : ℕ) (γ : G → MatrixLinearNs2330 𝓔 N) : ZmodStruct6 G κ r → ℤ :=
  fun α => convexMeasureDef_790 𝓔 N (γ α.1.1) (α.1.2, α.2)

theorem card_le_of_inj_abs_lem {κ r : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ r → ℤ)) (N : ℕ) [NeZero N] (b : ℕ)
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) (hb : ∀ x α, |convexMeasureDef_790 𝓔 N x α| ≤ (b : ℤ)) :
    Fintype.card (MatrixLinearNs2330 𝓔 N) ≤ (2 * b + 1) ^ Fintype.card (MatrixLinearNs1586 κ r) := by
  have hsub : Finset.univ.image (convexMeasureDef_790 𝓔 N) ⊆
      Fintype.piFinset fun _ : MatrixLinearNs1586 κ r => Finset.Icc (-(b : ℤ)) b := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun α => Finset.mem_Icc.2 (abs_le.1 (hb x α))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem convex_measure_eq_lem_1718 {Γ Δ : Type} {X : towerBound → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

theorem combinatorics_graph_prop_lem_858 {Γ Δ : Type} {X : towerBound → Γ} (hX : Loc X) (f : Γ → Δ) :
    ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X)) := by
  intro g hg
  refine convex_measure_eq_lem_6708 (convex_measure_eq_lem_1718 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

theorem combinatorics_graph_mem_lem_400 {Γ Δ : Type} [Fintype Γ] {X : towerBound → Γ} (hX : Loc X) (f : Γ → Δ) :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X) ∈ absDef_476 w.A X := by
  refine ⟨combinatorics_graph_prop_lem_858 hX f, ?_⟩
  have e : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Set.rangeFactorization f ∘ X) :=
    convex_measure_eq_lem_5488 (fun _ _ h => congrArg Subtype.val h) (fun _ _ h => Subtype.ext h)
  rw [e]
  exact convex_measure_eq_zero_lem_636 _ (convex_measure_eq_lem_1718 hX _)

theorem convex_measure_mem_lem_350 {Γ ι : Type} (Z : towerBound → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ absDef_476 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ absDef_476 w.A Z := by
  induction l with
  | nil => exact (core_arithmetic_mem_lem_642 w.A Z).zero
  | cons i l ih => exact (core_arithmetic_mem_lem_642 w.A Z).box _ (hu i) _ ih

theorem convex_measure_eq_lem_1666 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ absDef_476 w.A (Z k)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => core_arithmetic_prop_lem_1546 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  | cons i l ih =>
    show core_arithmetic_prop_lem_1546 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => core_arithmetic_prop_lem_1546 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((sum_eq_lem_1954 w.A IsConvexMeasureExistsPred82 (fun k => hu k i)
      fun k => convex_measure_mem_lem_350 (Z k) l (u k) fun j => hu k j).2).symm

theorem combinatorics_graph_prop_of_inj_lem_16 {G : Type} [Fintype G] [DecidableEq G] {κ r : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ r → ℤ)) (N : ℕ)
    [NeZero N] (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) (v : Node2) (ρ : ℝ≥0) :
    MatrixLinearExpansionNs (CoreArithmeticNs32.convexMeasureDef_520 (w := w) r v ρ (IsInjCardAbsLePred (G := G) 𝓔 N))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 ρ id (convexMeasureDef_10 (w := w) r v (convexMeasureDef_790 𝓔 N))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨h_eq_hyp_3916, hI⟩ := (convex_measure_iff_lem_316 (E := fun g o => X o g)).1 hX
  have hL : ∀ g, Loc (fun o => X o g) := fun g => (h_eq_hyp_3916 g).1
  have artin_galois_le_lem_3434 : ∀ i, IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 v i (IsInjCardAbsLePred (G := G) 𝓔 N (X o))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun g => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o g)) := by
    intro i
    refine Eq.trans ?_
      (artin_galois_eq_lem_10080 w.A (core_arithmetic_eq_lem_23552 hI fun _ x => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N x)) fun g => convex_measure_eq_lem_1718 (hL g) _).symm
    refine convex_measure_eq_lem_5488 ?_ ?_
    · intro o o' e
      funext p
      exact congrFun (congrFun e p.1.1) (p.1.2, p.2)
    · intro o o' e
      funext g p
      exact congrFun e ((g, p.1), p.2)
  have h_step_hyp_12346 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsInjCardAbsLePred (G := G) 𝓔 N (X o)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun g => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o g) := by
    have e : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsInjCardAbsLePred (G := G) 𝓔 N (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := by
      refine convex_measure_eq_lem_5488 ?_ ?_
      · intro o o' e
        exact congrArg (IsInjCardAbsLePred (G := G) 𝓔 N) e
      · intro o o' e
        funext g
        apply hinj
        funext p
        exact congrFun e ((g, p.1), p.2)
    rw [e]
    exact (artin_galois_eq_lem_10080 w.A hI hL).symm
  have hmem : ∀ g i, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o g))) ∈
      absDef_476 w.A (fun o => X o g) := fun g i => combinatorics_graph_mem_lem_400 (hL g) (fun x => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N x))
  have hA : ∀ g, (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o g))) ∈
      absDef_476 w.A (fun o => X o g) := fun g => convex_measure_mem_lem_350 _ _ _ fun i => hmem g i
  have hB : ∀ g, (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o g)) ∈ absDef_476 w.A (fun o => X o g) :=
    fun g => (core_arithmetic_mem_lem_642 w.A _).smul ρ _ (combinatorics_graph_mem_lem_400 (hL g) id)
  have e1 : (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (IsInjCardAbsLePred (G := G) 𝓔 N (X o))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun g => core_arithmetic_prop_lem_1546 (Finset.range r) fun i =>
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o g)) := by
    rw [show (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (IsInjCardAbsLePred (G := G) 𝓔 N (X o))) =
      fun i => core_arithmetic_prop_lem_1546 Finset.univ fun g => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o g)) from funext artin_galois_le_lem_3434]
    exact (convex_measure_eq_lem_1666 hI (Finset.range r).toList
      (fun g i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o g))) hmem).symm
  have e2 : ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsInjCardAbsLePred (G := G) 𝓔 N (X o)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun g => ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o g) := by
    rw [h_step_hyp_12346, AnalyticZeroFree.convex_measure_eq_lem_336]
  show (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (IsInjCardAbsLePred (G := G) 𝓔 N (X o))) ⊞₂
      ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsInjCardAbsLePred (G := G) 𝓔 N (X o)) =
    core_arithmetic_prop_lem_1546 Finset.univ fun g => (core_arithmetic_prop_lem_1546 (Finset.range r) fun i =>
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o g))) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o g)
  rw [e1, e2]
  exact (sum_eq_lem_1954 w.A hI hA hB).2

theorem combinatorics_graph_prop_of_log_inj_lem {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) {G : Type} [Fintype G] [DecidableEq G]
    {κ r : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ r → ℤ)) (N : ℕ) [NeZero N] (B Θ : ℝ) (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    (hB : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ B) {q q' : ℕ} [NeZero q] [NeZero q'] (hq' : B * sc.T ^ 4 ≤ q')
    (h_step_hyp_25678 : (q' : ℝ) ≤ q) (h_log_hyp_70 : Real.log q ≤ Θ) (hΘ : 100 ≤ Θ) (ρ₀ : ℕ) (hρ : (ρ₀ : ℝ) ≤ Θ) (hr : (r : ℝ) + ρ₀ ≤ sc.T)
    (hM : (Fintype.card (ZmodStruct6 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (Y : ConvexMeasureNs1988 w (Box fun _ : ZmodStruct6 G κ r => q)) :
    Le (IsZmodZmodPropPred30 (G := G) 𝓔 N) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ r => q') v (ρ₀ : ℝ≥0) Y)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ₀ : ℝ≥0) id (convexMeasureDef_10 (w := w) r v (convexMeasureDef_790 𝓔 N))) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_le_hyp_10924 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_step_hyp_29554 : (Fintype.card (ZmodStruct6 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_supp_finite_hyp_2 : ∀ (γ : G → MatrixLinearNs2330 𝓔 N) (α : ZmodStruct6 G κ r), (|IsInjCardAbsLePred 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ q' := by
    intro γ α
    have h1 : |((IsInjCardAbsLePred 𝓔 N γ α : ℤ) : ℝ)| ≤ B := hB _ _
    calc (|IsInjCardAbsLePred 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ B * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using h1) (by positivity)
      _ ≤ q' := hq'
  have h_log_le_hyp_586 : Real.log q' ≤ Θ := (Real.log_le_log (by linarith) h_step_hyp_25678).trans h_log_hyp_70
  have h_step_hyp_62604 : Real.log (∏ _α : ZmodStruct6 G κ r, (q : ℝ)) + Real.log (∏ _α : ZmodStruct6 G κ r, (q' : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left h_log_hyp_70 (Nat.cast_nonneg (Fintype.card (ZmodStruct6 G κ r)) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left h_log_le_hyp_586 (Nat.cast_nonneg (Fintype.card (ZmodStruct6 G κ r)) : (0 : ℝ) ≤ _)
    nlinarith
  obtain ⟨b, hb, hbq⟩ : ∃ b : ℕ, (∀ x α, |convexMeasureDef_790 𝓔 N x α| ≤ (b : ℤ)) ∧ (b : ℝ) ≤ q := by
    refine ⟨⌊B⌋.toNat, fun x α => ?_, ?_⟩
    · have h1 : |((convexMeasureDef_790 𝓔 N x α : ℤ) : ℝ)| ≤ B := hB x α
      have h2 : |convexMeasureDef_790 𝓔 N x α| ≤ ⌊B⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
      exact h2.trans (Int.self_le_toNat _)
    · have h3 : (((⌊B⌋.toNat : ℕ) : ℤ) : ℝ) ≤ max B 0 := by
        rw [Int.toNat_eq_max]
        push_cast
        exact max_le_max (Int.floor_le B) le_rfl
      rw [Int.cast_natCast] at h3
      refine h3.trans (max_le ?_ (by linarith))
      by_cases hB0 : B ≤ 0
      · linarith
      · have h4 : B ≤ B * sc.T ^ 4 := le_mul_of_one_le_right (le_of_lt (not_le.1 hB0)) (one_le_pow₀ val_fld_5822)
        linarith
  have hcard := card_le_of_inj_abs_lem 𝓔 N b hinj hb
  have h_card_eq_hyp_84 : (Fintype.card (ZmodStruct6 G κ r) : ℝ) = (Fintype.card (MatrixLinearNs1586 κ r) * Fintype.card G : ℕ) := by
    simp only [ZmodStruct6, MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_log_le_hyp_354 : Real.log (3 * q) ≤ 2 * Θ := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hΓ : Real.log (Fintype.card (G → MatrixLinearNs2330 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [Fintype.card_fun]
    have deriv_coeff_nat_deg_le_lem_6 : ((Fintype.card (MatrixLinearNs2330 𝓔 N) ^ Fintype.card G : ℕ) : ℝ) ≤
        (3 * q : ℝ) ^ (Fintype.card (MatrixLinearNs1586 κ r) * Fintype.card G) := by
      rw [pow_mul]
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ Fintype.card (MatrixLinearNs1586 κ r) := by exact_mod_cast hcard
        _ ≤ (3 * q) ^ Fintype.card (MatrixLinearNs1586 κ r) := pow_le_pow_left₀ (by positivity) (by push_cast;     linarith) _
    rcases Nat.eq_zero_or_pos (Fintype.card (MatrixLinearNs2330 𝓔 N) ^ Fintype.card G) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg val_fld_2864 _
    · calc Real.log ((Fintype.card (MatrixLinearNs2330 𝓔 N) ^ Fintype.card G : ℕ) : ℝ)
            ≤ Real.log ((3 * q : ℝ) ^ (Fintype.card (MatrixLinearNs1586 κ r) * Fintype.card G)) :=
            Real.log_le_log (by exact_mod_cast hpos) deriv_coeff_nat_deg_le_lem_6
        _ = ((Fintype.card (MatrixLinearNs1586 κ r) * Fintype.card G : ℕ) : ℝ) * Real.log (3 * q) := Real.log_pow _ _
        _ ≤ (Fintype.card (ZmodStruct6 G κ r) : ℝ) * (2 * Θ) := by
            rw [h_card_eq_hyp_84]
            exact mul_le_mul_of_nonneg_left h_log_le_hyp_354 (Nat.cast_nonneg _)
        _ ≤ _ := h_step_hyp_29554
  have hnm : (Fintype.card (ZmodStruct6 G κ r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hM
  have h_step_hyp_41426 := CoreArithmeticNs32.convex_measure_eq_of_log_card_lem_12 (Φ := G × Fin κ) (r := r) (q := fun _ => q) (q' := fun _ => q')
    (Γ := G → MatrixLinearNs2330 𝓔 N) mvpoly_poly_supp_mem_lem_114 v (ρ₀ : ℝ≥0) (by exact_mod_cast hr) Y (IsInjCardAbsLePred 𝓔 N) h_supp_finite_hyp_2 h_step_hyp_62604 hΓ hnm
  have h2 := convex_measure_prop_lem_1752 h_step_hyp_41426 (combinatorics_graph_prop_of_inj_lem_16 (w := w) (G := G) 𝓔 N hinj v (ρ₀ : ℝ≥0))
  rw [mul_zero, add_zero] at h2
  exact h2

end ArtinDedekindLSeries.MatrixLinearNs28.CombinatoricsGraphNs364
