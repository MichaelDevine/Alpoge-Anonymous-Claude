module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe100
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2976ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs982CardZmodPrime
public import Proofs.ArtinGalois.ArtinGaloisNs200ZmodPrimeZmod
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ArtinGalois.QuantitativeLogSumLePart2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisNs718
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.CoreArithmetic.AnalyticZeroFreePrimeCardExists
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPoly60
import Proofs.CoreArithmetic.ConvexMeasureNs1320MvpolyPoly60

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2484
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

def zmodZmodDef_248 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m :=
  fun j => Sum.elim (fun i => e (Sum.inl i, j.2) + σ i * e (Sum.inr i, j.2)) (fun i => e (Sum.inr i, j.2)) j.1

def zmodZmodDef_118 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod m :=
  fun j o => zmodZmodDef_248 σ (fun j' => E j' o) j

theorem artin_galois_eq_of_zmod_lem_32 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    zmodZmodDef_248 (-σ) (zmodZmodDef_248 σ e) = e := by
  funext j
  obtain ⟨j, τ⟩ := j
  rcases j with i | i
  · simp only [zmodZmodDef_248, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  · simp only [zmodZmodDef_248, Sum.elim_inr]

def zmodZmodDef_62 {ν : Type} {m : ℕ} (σ : ν → ZMod m) :
    ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) ≃ ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) where
  toFun := zmodZmodDef_248 σ
  invFun := zmodZmodDef_248 (-σ)
  left_inv := artin_galois_eq_of_zmod_lem_32 σ
  right_inv e := by simpa using artin_galois_eq_of_zmod_lem_32 (-σ) e

def coreArithmeticDef_60 {ν : Type} (q q' : ν → ℕ) : ν ⊕ ν → ℕ := Sum.elim q q'

instance h_step_hyp_32534 {ν : Type} (q q' : ν → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] :
    ∀ j, NeZero (coreArithmeticDef_60 q q' j)
  | Sum.inl i => (inferInstance : NeZero (q i))
  | Sum.inr i => (inferInstance : NeZero (q' i))

def core_arithmetic_prop_of_inj_lem_2 {D : Type} {ν : Type} {q q' : ν → ℕ} (X : ∀ i, towerBound → convexMeasureDef_696 D (q i)) (Y : ∀ i, towerBound → convexMeasureDef_696 D (q' i)) :
    ∀ j, towerBound → convexMeasureDef_696 D (coreArithmeticDef_60 q q' j)
  | Sum.inl i => X i
  | Sum.inr i => Y i

open Classical in
theorem artin_galois_eq_of_prime_zmod_lem_32 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν : Type} [Fintype ν] {A : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ j, ConvexMeasureNs1910 n (A j))
    (hle : ∀ i τ k μ, A (Sum.inl i, τ) k μ ≤ A (Sum.inr i, τ) k μ)
    {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o j => E j o)
    (σ : ν → ZMod ((P : ℕ) ^ n)) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun j => w.combinatoricsGraphDef_32.cone_2 P n (A j) (zmodZmodDef_118 σ E j)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun j => w.combinatoricsGraphDef_32.cone_2 P n (A j) (E j) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [CombinatoricsGraphNs232.cone_2, dif_neg h7]
  change w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A (zmodZmodDef_118 σ E) = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A E
  rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 _ P h7, CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 _ P h7]
  congr 1
  have coeff_ne_zero_of_val_lem : ∀ p : ν × (L ≃ₐ[ℚ] L),
      ((Sum.inl p.1, p.2) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inr p.1, p.2) := fun p h => by simp at h
  let H : Finset (ν × (L ≃ₐ[ℚ] L)) → (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n) :=
    fun T j o => Sum.elim (fun i => if (i, j.2) ∈ T then E (Sum.inl i, j.2) o + σ i * E (Sum.inr i, j.2) o
      else E (Sum.inl i, j.2) o) (fun i => E (Sum.inr i, j.2) o) j.1
  have step : ∀ (T : Finset (ν × (L ≃ₐ[ℚ] L))) (p : ν × (L ≃ₐ[ℚ] L)), p ∉ T →
      H (insert p T) = zmodZmodDef_24 (H T) (Sum.inl p.1, p.2) (Sum.inr p.1, p.2) (σ p.1) := by
    intro T p hp
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i
    · by_cases h : (i, τ) = p
      · subst h
        simp [H, zmodZmodDef_24, hp]
      · have h' : ((Sum.inl i, τ) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inl p.1, p.2) := by
          intro he
          apply h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          exact Prod.ext he.1 he.2
        simp [H, zmodZmodDef_24, Function.update_apply, h', h]
    · simp [H, zmodZmodDef_24, Function.update_apply]
  have key : ∀ T : Finset (ν × (L ≃ₐ[ℚ] L)), (MatrixLinearNs1134 fun o j => H T j o) ∧
      Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A (fun o j => H T j o) = Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A fun o j => E j o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by
        funext j o
        obtain ⟨j, τ⟩ := j
        rcases j with i | i <;> simp [H]
      rw [h0]
      exact ⟨hE, rfl⟩
    | @insert p T hpT ih =>
      rw [step T p hpT]
      refine ⟨AnalyticZeroFree.ConvexMeasureNs1320.core_arithmetic_eq_lem_11714 ih.1 (coeff_ne_zero_of_val_lem p) (σ p.1), ?_⟩
      rw [← ih.2]
      have h_diff_on_diff_eventually_hyp : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ),
          A (Sum.inl p.1, p.2) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (Sum.inr p.1, p.2) m μ :=
        fun m μ _ => by simpa using hle p.1 p.2 m μ
      have h_coeff_eq_hyp_48 := Cone.zmod_eq_lem_790 (w.combinatoricsGraphDef_32.sys P h7) hA (coeff_ne_zero_of_val_lem p) (0 : Fin 2) h_diff_on_diff_eventually_hyp 1 (σ p.1) ih.1
      rw [← h_coeff_eq_hyp_48]
      congr 1
      funext o j
      by_cases hj : j = (Sum.inl p.1, p.2)
      · subst hj; simp [zmodZmodDef_24]
      · simp [zmodZmodDef_24, Function.update_apply, hj]
  have core_arithmetic_eq_lem_7230 : zmodZmodDef_118 σ E = H Finset.univ := by
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i <;> simp [H, zmodZmodDef_118, zmodZmodDef_248]
  rw [core_arithmetic_eq_lem_7230]
  exact (key Finset.univ).2

theorem artin_galois_eq_of_prime_zmod_lem_58 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} {ε δ : ℝ}
    {ν : Type} [Fintype ν] [DecidableEq ν] {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)}
    {V W V' : ν → towerBound → 𝓞 L} (hE : w.IsPrimeZmodPropPred2 P n ε E (Sum.elim V W)) (s : ν → 𝓞 L)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ∀ i, card_abs_prod_le_lem (fun o => V' i o ≠ V i o + s i * W i o) ≤ δ) :
    w.IsPrimeZmodPropPred2 P n (δ + 2 * ε) (zmodZmodDef_118 (fun i => w.matrix_linear_exists_lem_470 P n (s i)) E) (Sum.elim V' W) := by
  classical
  unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.IsPrimeZmodPropPred2 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  refine ⟨?_, fun α τ' => ?_⟩
  · have hU' : MatrixLinearNs1134 (fun o j => E j o) := by convert hU
    convert PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042      hU' (zmodZmodDef_62 fun i => w.matrix_linear_exists_lem_470 P n (s i)) <;> rfl
  · rcases α with i | i
    · have h_mem_hyp_4058 : τ' • s i = s i := by
        rcases hs i with h1 | h1 <;> rw [h1]
        · exact smul_one τ'
        · rw [smul_neg, smul_one]
      have h0 := hpr (Sum.inl i) τ'
      have h1 := hpr (Sum.inr i) τ'
      simp only [Sum.elim_inl, Sum.elim_inr] at h0 h1 ⊢
      have hsub : {o | zmodZmodDef_118 (fun i => w.matrix_linear_exists_lem_470 P n (s i)) E (Sum.inl i, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V' i o)} ⊆
          ({o | E (Sum.inl i, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V i o)} ∪ {o | E (Sum.inr i, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • W i o)}) ∪
            {o | V' i o ≠ V i o + s i * W i o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, coreArithmeticDef_2818⟩ := hn
        simp only [zmodZmodDef_118, zmodZmodDef_248, Sum.elim_inl]
        rw [e0, e1, coreArithmeticDef_2818, smul_add, smul_mul', h_mem_hyp_4058, map_add, w.matrix_eq_lem_990 hP]
      calc card_abs_prod_le_lem (fun o => zmodZmodDef_118 (fun i => w.matrix_linear_exists_lem_470 P n (s i)) E (Sum.inl i, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V' i o))
          ≤ CoreArithmeticInjNs2.real (({o | E (Sum.inl i, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V i o)} ∪
              {o | E (Sum.inr i, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • W i o)}) ∪ {o | V' i o ≠ V i o + s i * W i o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ (h i))
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr (Sum.inr i) τ'
      have hε : 0 ≤ ε := le_trans measureReal_nonneg h1
      have hδ : 0 ≤ δ := le_trans measureReal_nonneg (h i)
      simp only [Sum.elim_inr] at h1 ⊢
      have h_coeff_eq_hyp_48 : ∀ o, zmodZmodDef_118 (fun i => w.matrix_linear_exists_lem_470 P n (s i)) E (Sum.inr i, τ') o = E (Sum.inr i, τ') o := fun o => by
        simp only [zmodZmodDef_118, zmodZmodDef_248, Sum.elim_inr]
      simp only [h_coeff_eq_hyp_48]
      linarith

theorem artin_galois_eq_lem_7640 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, towerBound → convexMeasureDef_696 D (q i)} {Y : ∀ i, towerBound → convexMeasureDef_696 D (q' i)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X i o) (fun o i => Y i o))) : MatrixLinearNs1134 fun o j => core_arithmetic_prop_of_inj_lem_2 X Y j o := by
  have h' := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    (Equiv.sumPiEquivProdPi fun j => convexMeasureDef_696 D (coreArithmeticDef_60 q q' j)).symm
  convert h' using 1
  funext o j
  rcases j with i | i <;> rfl

theorem artin_galois_prop_lem_1072 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, towerBound → convexMeasureDef_696 D (q i)} {Y : ∀ i, towerBound → convexMeasureDef_696 D (q' i)}
    (h : MatrixLinearNs1134 fun o j => core_arithmetic_prop_of_inj_lem_2 X Y j o) (j : ν ⊕ ν) : MatrixLinearNs1134 (core_arithmetic_prop_of_inj_lem_2 X Y j) :=
  PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := core_arithmetic_prop_of_inj_lem_2 X Y j) (E' := fun o (k : {k // k ≠ j}) => core_arithmetic_prop_of_inj_lem_2 X Y k o)
    (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.piSplitAt j _))

theorem artin_galois_prop_of_card_lem_12 {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a a' : ν → ConvexMeasureNs884 L} (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T)
    (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i)) (ha' : ∀ i, ArtinGaloisNs2378 w sc c B m (a' i)) (hq : ∀ i, ConvexMeasureNs1540 w sc m (q i))
    (hq' : ∀ i, ConvexMeasureNs1540 w sc m (q' i)) {X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)} {Y : ∀ i, towerBound → convexMeasureDef_696 w.D (q' i)}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X i o) (fun o i => Y i o))) :
    w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => Sum.elim a a' p.1 p.2)
      (Sum.elim (fun i => w.artinGaloisDef_1058 1 (X i)) fun i => w.artinGaloisDef_1058 1 (Y i))
      ((core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a' i) (q' i) (Y i)) := by
  classical
  have hU := artin_galois_eq_lem_7640 hXY
  have h_eq_hyp_1366 : ∀ j, MatrixLinearNs1134 (core_arithmetic_prop_of_inj_lem_2 X Y j) := artin_galois_prop_lem_1072 hU
  have haS : ∀ j, ArtinGaloisNs2378 w sc c B m (Sum.elim a a' j) := fun j => by
    rcases j with i | i
    exacts [ha i, ha' i]
  have h_mem_hyp_2486 : ∀ j, ConvexMeasureNs1540 w sc m (coreArithmeticDef_60 q q' j) := fun j => by
    rcases j with i | i
    exacts [hq i, hq' i]
  have hT : (Fintype.card (ν ⊕ ν) : ℝ) ≤ sc.T := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h := R.prop_fld_2346 (ν := ν ⊕ ν) m (Sum.elim a a') (coreArithmeticDef_60 q q') (core_arithmetic_prop_of_inj_lem_2 X Y) (fun _ => 1) hT haS h_mem_hyp_2486 h_eq_hyp_1366
    (fun _ => le_rfl)
  have h_step_hyp_3440 : (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) p.1 • Sum.elim a a' p.1 p.2) =
      fun p => Sum.elim a a' p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_step_hyp_20834 : (fun j => w.artinGaloisDef_1058 1 (core_arithmetic_prop_of_inj_lem_2 X Y j)) = Sum.elim (fun i => w.artinGaloisDef_1058 1 (X i)) fun i => w.artinGaloisDef_1058 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  have prod_prop_lem : (core_arithmetic_prop_lem_1546 Finset.univ fun j => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) j •
      R.matrix_linear_exists_lem_470 (Sum.elim a a' j) (coreArithmeticDef_60 q q' j) (core_arithmetic_prop_of_inj_lem_2 X Y j)) =
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a' i) (q' i) (Y i) := by
    simp only [one_smul]
    exact ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_5210 hU _ (fun j => R.coreArithmeticDef_824 _ (haS j) (h_mem_hyp_2486 j) (h_eq_hyp_1366 j))
      (fun j => R.fix _ (haS j) (h_mem_hyp_2486 j) (h_eq_hyp_1366 j))
  rw [h_step_hyp_3440, h_step_hyp_20834, prod_prop_lem] at h
  exact h

theorem artin_galois_prop_of_card_lem_42 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → ConvexMeasureNs884 L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i)) (ha' : ∀ i, ArtinGaloisNs2378 w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, ConvexMeasureNs1540 w sc m (q i)) (hq' : ∀ i, ConvexMeasureNs1540 w sc m (q' i))
    (hq'' : ∀ i, ConvexMeasureNs1540 w sc m (q'' i)) {X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)} {Y : ∀ i, towerBound → convexMeasureDef_696 w.D (q' i)}
    {X' : ∀ i, towerBound → convexMeasureDef_696 w.D (q'' i)} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X i o) (fun o i => Y i o)))
    (h_step_hyp_35772 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (X' i) o ≠ w.artinGaloisDef_1058 1 (X i) o + s i * w.artinGaloisDef_1058 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q'' i) (X' i)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a' i) (q' i) (Y i))
      ((core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ν with h_lt_hyp_468 | ⟨⟨i₀⟩⟩
  ·
    have h0 : ∀ f : ν → w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ f = 0 := fun f => by
      rw [Finset.univ_eq_empty]
      unfold core_arithmetic_prop_lem_1546
      simp
    simp only [h0, dist_self]
    exact mul_nonneg (le_of_lt sc.polynomial_rings_lt_lem_40) (sq_nonneg _)
  obtain ⟨hm1, hmn, g, h_card_lt_hyp, -, -⟩ := ha i₀
  have h_eq_hyp_50 : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn
  have hx := artin_galois_prop_of_card_lem_12 R hν ha ha' hq'' hq' h_step_hyp_35772
  have hx' := artin_galois_prop_of_card_lem_12 R hν ha ha' hq hq' hXY
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, h_le_hyp_10894, -⟩, -, h_step_hyp_14172, prop_fld_2202⟩ := h_card_lt_hyp
  have core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sc.ω := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 w h_step_hyp_14172
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_finrank_le_hyp_120 : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans h_finrank_le_hyp_120
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T := (le_self_pow₀ h_ne_hyp_148 (by norm_num : (10 : ℕ) ≠ 0)).trans prop_fld_2202
  have h32 : 32 * w.artinGaloisDef_1328 ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 2 with h2 | h2
    · linarith
    · have h_eq_hyp_32 : (2 : ℝ) ^ 9 ≤ w.artinGaloisDef_1328 ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 = w.artinGaloisDef_1328 * w.artinGaloisDef_1328 ^ 9 := by ring
      nlinarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ val_fld_5822 hc0).trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_le_hyp_5008 hc0).trans h_le_hyp_10894
  have h_le_hyp_3136 : 1 ≤ sc.lo := h_le_hyp_5008.trans hlo
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_38728 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_hyp_2884 h_ne_zero_hyp_1696.le
    rwa [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'] at this
  have h_card_le_hyp_274 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.artinGaloisDef_1328) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have matrix_linear_eq_lem_9940 : w.artinGaloisDef_1328 ≤ sc.τ * g.β * w.artinGaloisDef_1328 := le_mul_of_one_le_left (by linarith) h_step_hyp_38728
    linarith
  have h_step_hyp_52250 : Loc (fun _ : towerBound => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_ne_zero_hyp_280 : H (fun _ : towerBound => ()) ≤ (CoreArithmeticNs3364.depth sc m).T ^ 2 := by
    have : H (fun _ : towerBound => ()) = 0 := by simp [H, card_abs_prod_le_lem]
    rw [this]
    positivity
  have key := artin_galois_prop_lem_1084 (sd := CoreArithmeticNs3364.depth sc m) h_lt_hyp_1864 core_arithmetic_prop_lem_2620 hx hx' h_step_hyp_52250 h_step_hyp_52250 h_ne_zero_hyp_280 h_ne_zero_hyp_280
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at key
    calc _ ≤ 0 + (CoreArithmeticNs3364.depth sc m).e * (CoreArithmeticNs3364.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_2608 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_step_hyp_49020
  have h_step_hyp_1450 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 m
  have h_le_hyp_13416 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_hyp_2608 m
  set Q : ℕ := ⌈sc.Y ^ m * sc.lo⌉₊ with h_step_hyp_55996
  have h_le_hyp_8602 : sc.Y ^ m * sc.lo ≤ (Q : ℝ) := Nat.le_ceil _
  have h_mem_hyp_1032 : ∀ j, Q ≤ coreArithmeticDef_60 q q' j := fun j => by
    rcases j with i | i
    · exact Nat.ceil_le.2 (hq i).1
    · exact Nat.ceil_le.2 (hq' i).1
  have h_le_hyp_4000 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m * sc.lo := h_step_hyp_1450.trans (le_mul_of_one_le_right h_le_hyp_13416 h_le_hyp_3136)
  have hPQ : (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ Q := by
    rw [h_eq_hyp_50]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      exact h_le_hyp_4000.trans h_le_hyp_8602
    exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
  have h_lt_hyp_742 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ / 32 := by
    rw [div_le_iff₀ h_lt_hyp_742, h_eq_hyp_50]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left h_step_hyp_1450 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_card_le_hyp_274 h_le_hyp_13416
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * (Q : ℝ) := mul_le_mul_of_nonneg_left h_le_hyp_8602 (by positivity)
  obtain ⟨E', h_exp_le_hyp_114⟩ := w.card_zmod_eq_of_prime_lem_6 hSp (CoreArithmeticNs3364.depth sc m).n (ν := ν ⊕ ν) (q := coreArithmeticDef_60 q q') Q hPQ h_mem_hyp_1032
    (core_arithmetic_prop_of_inj_lem_2 X Y) (artin_galois_eq_lem_7640 hXY)
  have h_step_hyp_20834 : (fun j => w.artinGaloisDef_1058 1 (core_arithmetic_prop_of_inj_lem_2 X Y j)) = Sum.elim (fun i => w.artinGaloisDef_1058 1 (X i)) fun i => w.artinGaloisDef_1058 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  rw [h_step_hyp_20834] at h_exp_le_hyp_114
  have hE := artin_galois_eq_of_prime_zmod_lem_58 w hSp h_exp_le_hyp_114 s hs h
  have hA : ∀ j : (ν ⊕ ν) × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (Sum.elim a a' j.1 j.2) := by
    rintro ⟨j, τ⟩
    rw [h_eq_hyp_50]
    rcases j with i | i
    · obtain ⟨-, -, g, -, -, hon⟩ := ha i
      exact (hon τ).1
    · obtain ⟨-, -, g, -, -, hon⟩ := ha' i
      exact (hon τ).1
  refine ⟨zmodZmodDef_118 (fun i => w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n (s i)) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨h_exp_le_hyp_114.1, fun α τ => (h_exp_le_hyp_114.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := artin_galois_eq_of_prime_zmod_lem_32 w (A := fun j => Sum.elim a a' j.1 j.2) (E := E') hA
    (fun i τ k μ => hle i τ k μ) (by convert h_exp_le_hyp_114.1) (fun i => w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n (s i))
  simp only [hcone, dist_self, le_refl]

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2484
