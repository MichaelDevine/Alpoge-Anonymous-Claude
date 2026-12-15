import Proofs.MatrixLinear.LogarithmicHeightsPolynomialRingsEq
import Proofs.MatrixLinear.ProjectiveHeightsArtinGalois2320
import Proofs.MatrixLinear.ProjectiveHeightsMvpolyPolyEq

noncomputable section

namespace Arithmetic2.LogarithmicHeights

open IntermediateField MvPolynomial HeightTransfer ProjectiveHeights

variable {M r : ℕ} (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

open Classical in
def sumDef_10 (O : ValuationSubring X.K) : ℕ :=
  if (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsAbelianHeightsEqZeroPred8 X O b ∧ MatrixLinearNs2764 X B O b then 1 else 0

theorem polynomial_rings_eq_lem_5150 {O : ValuationSubring X.K}
    (h : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsAbelianHeightsEqZeroPred8 X O b ∧ MatrixLinearNs2764 X B O b) : sumDef_10 X B O = 1 := by
  unfold sumDef_10
  split_ifs
  rfl

theorem polynomial_rings_eq_zero_lem_206 {O : ValuationSubring X.K}
    (h : ¬((∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsAbelianHeightsEqZeroPred8 X O b ∧ MatrixLinearNs2764 X B O b)) : sumDef_10 X B O = 0 := by
  unfold sumDef_10
  split_ifs
  rfl

theorem matrix_det_eq_lem_146 {O : ValuationSubring X.K} (w : Fin X.n → O) :
    (Matrix.of fun i j => matrixDef_888 X i (w j : X.K)).det = matrix_linear_eq_lem_128 (fun j => X.D j) fun l => (w l : X.K) := by
  rw [← Matrix.det_transpose]
  rfl

theorem val_eq_lem_458 {K : Type} [Field K] {O : ValuationSubring K} {y : K} (hy : y ≠ 0)
    (h₁ : y ∈ O) (h₂ : y⁻¹ ∈ O) : O.valuation y = 1 := by
  have coeff_ne_zero_of_val_lem : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h₂' := (O.valuation_le_one_iff _).2 h₂
  rw [map_inv₀] at h₂'
  exact le_antisymm ((O.valuation_le_one_iff _).2 h₁) ((inv_le_one₀ (zero_lt_iff.2 coeff_ne_zero_of_val_lem)).1 h₂')

theorem convex_measure_exists_lem_112 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O) :
    ∃ b, IsAbelianHeightsEqZeroPred8 X O b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (X.x i))
    Finset.univ_nonempty
  have polynomial_rings_eq_lem_496 : O.valuation (X.x b) ≠ 0 := by
    intro h0
    have h1 := hb 0 (Finset.mem_univ _)
    rw [h0, X.one, map_one] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨b, hO, fun h => polynomial_rings_eq_lem_496 (by rw [h, map_zero]), fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 polynomial_rings_eq_lem_496)).2 (hb i (Finset.mem_univ _))

theorem polynomial_rings_prop_of_val_lem_20 {m : ℕ} {f : X.K} (hf : ∀ O b, IsAbelianHeightsEqZeroPred8 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation f ≤ O.valuation (X.combinatorics_graph_le_lem_16 u) ^ m ∧ (MatrixLinearNs2764 X B O b → ∀ l, O.valuation (u l) = 1)) :
    MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m f := by
  classical
  intro O _ hk π hπ
  have hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := fun q => by simpa using matrix_linear_mem_lem_60 X hk q
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsAbelianHeightsEqZeroPred8 X O b ∧ MatrixLinearNs2764 X B O b
  · obtain ⟨b, core_arithmetic_prop_lem_2620, hoff⟩ := hμ hO
    obtain ⟨u, -, hfu, hU⟩ := hf O b core_arithmetic_prop_lem_2620
    have core_arithmetic_eq_lem_15176 : O.valuation (X.combinatorics_graph_le_lem_16 u) = O.valuation (matrix_linear_eq_lem_128 (fun j => X.D j) u) :=
      val_eq_lem_20 O _ (hU hoff)
    refine ⟨fun l => ⟨u l, (O.valuation_le_one_iff _).1 (hU hoff l).le⟩, ?_⟩
    rw [matrix_det_eq_lem_146, polynomial_rings_eq_lem_5150 X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, ← core_arithmetic_eq_lem_15176]
    exact hfu
  · obtain ⟨b, core_arithmetic_prop_lem_2620⟩ := convex_measure_exists_lem_112 X hO
    obtain ⟨u, hu0, hfu, -⟩ := hf O b core_arithmetic_prop_lem_2620
    obtain ⟨w, hw, hwv⟩ := val_le_of_irred_lem_4 O (fun j => X.D j) hπ hu0
    refine ⟨fun l => ⟨w l, hw l⟩, ?_⟩
    rw [matrix_det_eq_lem_146, polynomial_rings_eq_zero_lem_206 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow]
    calc O.valuation f * O.valuation (π : X.K) ^ m ≤ O.valuation (X.combinatorics_graph_le_lem_16 u) ^ m * O.valuation (π : X.K) ^ m :=
          mul_le_mul_left hfu _
      _ = (O.valuation (π : X.K) * O.valuation (X.combinatorics_graph_le_lem_16 u)) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left' hwv m

theorem polynomial_rings_prop_lem_160 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m g) : X.AbelianHeightsNs520 B m 0 g := by
  classical
  intro O b hO hb hi
  have h_step_hyp_16378 := artin_galois_prop_lem_1344 X hn hO
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have nat_deg_lt_fld_2 : (π : X.K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hq : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := hO.1
  obtain ⟨w, hw⟩ := h O h_step_hyp_16378 (matrix_linear_mem_lem_1006 X hq) π hπ
  rw [matrix_det_eq_lem_146] at hw
  have matrix_eq_zero_lem_168 : matrix_linear_eq_lem_128 (fun j => X.D j) (fun l => (w l : X.K)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hm.ne'] at hw
    apply hg
    have h1 : g * (π : X.K) ^ (m - m ⌈/⌉ sumDef_10 X B O) = 0 := (Valuation.zero_iff _).1 (le_antisymm hw zero_le)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ nat_deg_lt_fld_2)
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsAbelianHeightsEqZeroPred8 X O b ∧ MatrixLinearNs2764 X B O b
  · rw [polynomial_rings_eq_lem_5150 X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hunit : ∀ l, IsUnit (if IsUnit (w l) then w l else w l + 1) := by
      intro l
      split_ifs with h
      · exact h
      · have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (-w l)
        rw [IsUnit.neg_iff, sub_neg_eq_add, add_comm] at h1
        exact h1.resolve_left h
    let w' : Fin X.n → O := fun l => if IsUnit (w l) then w l else w l + 1
    have hv1 : ∀ l, O.valuation (w' l : X.K) = 1 := fun l => (O.valuation_eq_one_iff _).1 (hunit l)
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 (fun j => X.D j) (fun l => (w' l : X.K)) = matrix_linear_eq_lem_128 (fun j => X.D j) fun l => (w l : X.K) := by
      unfold matrix_linear_eq_lem_128
      congr 1
      ext i j
      by_cases h : IsUnit (w i) <;> simp [w', h]
    have hvol : O.valuation (X.combinatorics_graph_le_lem_16 fun l => (w' l : X.K)) =
        O.valuation (matrix_linear_eq_lem_128 (fun j => X.D j) fun l => (w l : X.K)) := by
      rw [← h_step_hyp_5298]
      exact val_eq_lem_20 O _ hv1
    have h_step_hyp_2206 : X.combinatorics_graph_le_lem_16 (fun l => (w' l : X.K)) ≠ 0 := fun h0 => matrix_eq_zero_lem_168 (by
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvol
      exact hvol)
    refine ⟨fun l => (w' l : X.K), h_step_hyp_2206, ?_, fun _ l => hv1 l⟩
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow, hvol]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 matrix_eq_zero_lem_168)))).2 hw
  · rw [polynomial_rings_eq_zero_lem_206 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow] at hw
    obtain ⟨u, hu, hle⟩ := val_ne_zero_of_irred_lem O (fun j => X.D j) hq hO.2.1 X.basis hπ (fun l => (w l).2) matrix_eq_zero_lem_168
    refine ⟨u, hu, ?_, fun hoff => ((not_imp.1 hμ).2 ⟨b, ⟨hq, hb, hi⟩, hoff⟩).elim⟩
    have h_val_ne_zero_hyp_6 : 0 < O.valuation (π : X.K) ^ m := zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2))
    have hvu : O.valuation (convex_measure_eq_lem_7024 (fun j => X.D j) u) ≠ 0 := (Valuation.ne_zero_iff _).2 hu
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    refine (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))).2 ((mul_le_mul_iff_left₀ h_val_ne_zero_hyp_6).1 ?_)
    calc O.valuation g * O.valuation (π : X.K) ^ m ≤ O.valuation (matrix_linear_eq_lem_128 (fun j => X.D j) fun l => (w l : X.K)) ^ m := hw
      _ ≤ (O.valuation (π : X.K) * O.valuation (convex_measure_eq_lem_7024 (fun j => X.D j) u)) ^ m := pow_le_pow_left' hle m
      _ = O.valuation (X.combinatorics_graph_le_lem_16 u) ^ m * O.valuation (π : X.K) ^ m := by rw [mul_pow, mul_comm]; rfl

theorem artin_galois_prop_lem_802 {k K : Type} [Field k] [Field K] [Algebra k K] {L₁ L₂ : IntermediateField k K}
    (hle : L₁ ≤ L₂) [Algebra.IsAlgebraic L₁ K] : Algebra.IsAlgebraic L₂ K := by
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower L₁ L₂ K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := L₁) a).extendScalars
    (IntermediateField.inclusion_injective hle)⟩

theorem polynomial_rings_exists_lem_106 (hL : IsValMvpolyPolyExistsPred X B) : ∃ l, Algebra.IsAlgebraic (polynomial_rings_eq_lem_4130 (matrixDef_888 X) (sumDef_10 X B) l) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hL
  have h_step_hyp_7254 : ∀ i, MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m (f i) := fun i => polynomial_rings_prop_of_val_lem_20 X B (hf i)
  set z : Fin X.n → X.K := fun i => f i.succ / f 0
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  have matrix_linear_eq_lem_8390 := matrix_linear_prop_lem_348 X hz
  have hle : adjoin (matrixLinearDef_232 X) (Set.range z) ≤ polynomial_rings_eq_lem_4130 (matrixDef_888 X) (sumDef_10 X B) m := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨f i.succ, f 0, h_step_hyp_7254 _, h_step_hyp_7254 _, rfl⟩
  have : Algebra.IsAlgebraic (adjoin (matrixLinearDef_232 X) (Set.range z)) X.K := matrix_linear_eq_lem_8390.isAlgebraic_field
  exact ⟨m, artin_galois_prop_lem_802 hle⟩

theorem val_le_of_inf_place_lem {j : Fin r} (hj : aeval X.x (B j) ≠ 0) (O : ValuationSubring X.K)
    (hO : ∀ t ∈ insert (aeval X.x (B j))⁻¹ (Set.range X.x), t ∈ O) : sumDef_10 X B O = 1 := by
  refine polynomial_rings_eq_lem_5150 X B fun hq => ⟨0, ⟨hq, by rw [X.one]; exact one_ne_zero, fun i => ?_⟩, j, ?_⟩
  · rw [X.one, div_one]
    exact hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · simp only [X.one, div_one]
    have hmem : aeval X.x (B j) ∈ O := by
      have hx : ∀ i, X.x i ∈ O := fun i => hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      induction B j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (hx i)
    exact val_eq_lem_458 hj hmem (hO _ (Set.mem_insert _ _))

theorem polynomial_rings_eq_of_abs_lem_14 {m : ℕ} (h : adjoin (matrixLinearDef_232 X) {a | ∃ g g', MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m g ∧
    MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m (g i)) ∧
      (∀ i, MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m g ∧ MatrixLinearNs24 (matrixDef_888 X) (sumDef_10 X B) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (matrixLinearDef_232 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (matrixLinearDef_232 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := matrixLinearDef_232 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (matrix_linear_prop_lem_348 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (matrixLinearDef_232 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => primeSpectrumIdealPrimeDef (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind


theorem polynomial_rings_eq_lem_2376 : IsPolynomialRingsLtPred92 := by
  classical
  intro m₀ hm₀ hP M r X B e hn _ hB hL
  obtain ⟨j, hj⟩ := hB
  have hgen := hP X.n (matrixLinearDef_232 X) X.K (X.x ∘ X.T) (matrixDef_888 X) (matrix_linear_mem_lem_2014 X) (matrix_linear_mem_lem_820 X)
    (matrix_linear_prop_lem_348 X X.basis) (matrix_abs_exists_lem_2 X) (sumDef_10 X B)
    (insert (aeval X.x (B j))⁻¹ (Finset.univ.image X.x))
    (fun O hO => val_le_of_inf_place_lem X B hj O fun t ht => hO t (by simpa using ht)) (polynomial_rings_exists_lem_106 X B hL)
  obtain ⟨g, g', hg, hg', hind⟩ := polynomial_rings_eq_of_abs_lem_14 X B hgen
  have coeff_ne_zero_of_val_lem : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, X.AbelianHeightsNs520 B (m₀ X.n) 0 (g i) := fun i =>
    polynomial_rings_prop_lem_160 X B hn (hm₀ _) (coeff_ne_zero_of_val_lem i).1 (hg i)
  have hr' : ∀ i, X.AbelianHeightsNs520 B (m₀ X.n) 0 (g' i) := fun i =>
    polynomial_rings_prop_lem_160 X B hn (hm₀ _) (coeff_ne_zero_of_val_lem i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, X.AbelianHeightsNs520 B (m₀ X.n) 0 (a j)) →
      X.AbelianHeightsNs520 B (X.n * m₀ X.n) 0 (∏ j, a j) := fun a ha => by
    simpa using AbelianHeightsNs520.sum_prod_mem_of_mvpoly_poly_lem (ha ⟨0, hn⟩) Finset.univ ha
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (coeff_ne_zero_of_val_lem j).2]
      · simp
    rw [this]
    exact hind

end Arithmetic2.LogarithmicHeights
