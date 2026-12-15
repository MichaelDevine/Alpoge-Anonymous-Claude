import Proofs.MatrixLinear.ArtinGaloisNs2890MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs184MatrixExists184
import Proofs.ArtinGalois.MExtInfPlaceFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (ArtinGaloisStruct14 K N)}
open Height
variable [NumberField K] [NumberField L] {ι κ : Type} [Fintype ι] [Fintype κ] {U V : ℝ}

def logHeightFinrankDef_2 (x : ι → K) : ℝ := logHeight x / finrank ℚ K
theorem finrank_lt_lem_86 (x : ArtinGaloisStruct14 K N) : ht x = logHeightFinrankDef_2 x := rfl
theorem finrank_le_lem_6 (K : Type) [Field K] [NumberField K] : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
theorem log_height_ne_zero_lem_4 (x : ι → K) : 0 ≤ logHeightFinrankDef_2 x := div_nonneg (logHeight_nonneg x) (finrank_le_lem_6 K).le
theorem log_height_eq_lem_22 (x : ι → K) {c : K} (h : c ≠ 0) : logHeightFinrankDef_2 (c • x) = logHeightFinrankDef_2 x := by rw [logHeightFinrankDef_2, logHeight_smul_eq_logHeight x h, logHeightFinrankDef_2]
theorem log_height_eq_lem_48 (x : ι → K) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) = n * logHeightFinrankDef_2 x := by rw [logHeightFinrankDef_2, logHeight_pow, mul_div_assoc, logHeightFinrankDef_2]
theorem log_height_eq_zero_lem_26 (s : K →+* L) (x : ι → K) : logHeightFinrankDef_2 (s ∘ x) = logHeightFinrankDef_2 x := by
  rw [logHeightFinrankDef_2, logHeightFinrankDef_2, div_eq_div_iff (finrank_le_lem_6 L).ne' (finrank_le_lem_6 K).ne', mul_comm, mul_comm (logHeight x)]
  exact MatrixLinearNs184.M.matrix_linear_eq_lem_2790 K L ι s x
theorem log_height_eq_zero_lem_14 : logHeightFinrankDef_2 (0 : ι → K) = 0 := by rw [logHeightFinrankDef_2, logHeight_zero, zero_div]
theorem combinatorics_graph_le_lem_412 (x : ι → K) (y : κ → K) : logHeightFinrankDef_2 (fun a : ι × κ => x a.1 * y a.2) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  have z := add_nonneg (log_height_ne_zero_lem_4 x) (log_height_ne_zero_lem_4 y)
  obtain rfl | a := eq_or_ne x 0
  · simp only [Pi.zero_apply, zero_mul]; exact log_height_eq_zero_lem_14.trans_le z
  obtain rfl | b := eq_or_ne y 0
  · simp only [Pi.zero_apply, mul_zero]; exact log_height_eq_zero_lem_14.trans_le z
  rw [logHeightFinrankDef_2, logHeight_fun_mul_eq a b, add_div]; rfl
theorem abelian_heights_exists_lem_170 {x : ι → K} {y : κ → K} (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : logHeightFinrankDef_2 y ≤ logHeightFinrankDef_2 x := by
  have : ∀ a, ∃ s : Fin 2 × ι ⊕ Unit, y a = Sum.elim (fun p => ![-1, 1] p.1 * x p.2) (0 : Unit → K) s := fun a => by
    rcases h a with h | ⟨b, h | h⟩
    exacts [⟨.inr (), h⟩, ⟨.inl (1, b), by simpa using h⟩, ⟨.inl (0, b), by simpa using h⟩]
  choose g hg using this
  have := combinatorics_graph_le_lem_412 ![-1, 1] x
  rw [show logHeightFinrankDef_2 ![(-1 : K), 1] = 0 by rw [logHeightFinrankDef_2, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one, zero_div],
    zero_add] at this
  rw [show y = _ ∘ g from funext hg]
  exact (div_le_div_of_nonneg_right ((logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq _).le) (finrank_le_lem_6 K).le).trans this
theorem card_sum_le_lem_100 [Nonempty κ] (A : ι × κ → K) (x : κ → K) :
    logHeightFinrankDef_2 (fun j => ∑ i, A (j, i) * x i) ≤ Fintype.card κ + logHeightFinrankDef_2 A + logHeightFinrankDef_2 x := by
  have := logHeight_linearMap_apply_le A x
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at this
  rw [logHeightFinrankDef_2, logHeightFinrankDef_2, logHeightFinrankDef_2, add_assoc, ← add_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (finrank_le_lem_6 K)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (Fintype.card κ))) (finrank_le_lem_6 K).le]
theorem small {ρ W : Type} [AddCommGroup W] [Module K W] (R : ρ → κ → K) {J : ℝ} (ConvexMeasureNs1902 : 0 ≤ J) (hR : ∀ i, logHeightFinrankDef_2 (R i) ≤ J)
    (φ : (κ → K) →ₗ[K] W) (h : ∃ v, φ v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v, φ v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧ logHeightFinrankDef_2 v ≤ Fintype.card κ * J + Fintype.card κ ^ 2 := by
  classical
  obtain ⟨v, ⟨v1, v2⟩, mvpolyPolySumDef_62⟩ := (measure fun v : κ → K => (Finset.univ.filter fun a => v a ≠ 0).card).wf.has_min _ h
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := MatrixLinearNs184.PolynomialRingsNs1868 (Sum.elim R fun a : {a // v a = 0} => Pi.single a.1 1) (J * finrank ℚ K)
    (mul_nonneg ConvexMeasureNs1902 (finrank_le_lem_6 K).le) (by
      rintro (i | a) <;> refine (div_le_iff₀ (finrank_le_lem_6 K)).1 ?_
      · exact hR i
      · refine le_trans (abelian_heights_exists_lem_170 (x := (0 : Unit → K) ^ 0) fun b => ?_) (by rwa [log_height_eq_lem_48, Nat.cast_zero, zero_mul])
        by_cases c : b = a <;> simp [c])
    ⟨v, fun z => v1 (by rw [z, map_zero]), by rintro (i | a); exacts [v2 i, by simp [a.2]]⟩
  have complexAnalyticDef_128 : ∀ a, v a = 0 → w a = 0 := fun a z => by simpa using abelianHeightsDef_260 (.inr ⟨a, z⟩)
  refine ⟨w, fun z => ?_, fun i => abelianHeightsDef_260 (.inl i), ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 polynomial_rings_lt_lem_158
    replace ha : w a ≠ 0 := ha
    refine mvpolyPolySumDef_62 (v - (v a / w a) • w) ⟨by rwa [map_sub, map_smul, z, smul_zero, sub_zero], fun i => by
      rw [dotProduct_sub, dotProduct_smul, v2, show R i ⬝ᵥ w = 0 from abelianHeightsDef_260 (.inl i), smul_zero, sub_zero]⟩
      (Finset.card_lt_card ⟨fun b => ?_, fun c => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt fun c => by simp [c, complexAnalyticDef_128 b c]
    · simpa [ha] using c (Finset.mem_filter.2 ⟨Finset.mem_univ a, mt (complexAnalyticDef_128 a) ha⟩)
  · have : Real.log ((Fintype.card κ).factorial : ℝ) ≤ Fintype.card κ ^ 2 :=
      (Real.log_le_log (by positivity) (show _ ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ by
        exact_mod_cast Nat.factorial_le_pow _)).trans (by
        rw [Real.log_pow, sq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [logHeightFinrankDef_2, div_le_iff₀ (finrank_le_lem_6 K)]
    nlinarith [finrank_le_lem_6 K]
def mvpolyPolySumDef_62 (K : Type) [Field K] (N m : ℕ) (μ : Fin (N + 1) → Fin (m + 1)) : MatrixLinearNs70 K N :=
  if ∑ i, (μ i : ℕ) = m then ∏ i, MvPolynomial.X i ^ (μ i : ℕ) else 0
omit [NumberField K] in
theorem abelian_heights_eq_lem_2062 (μ) : (mvpolyPolySumDef_62 K N m μ).IsHomogeneous m := by
  unfold mvpolyPolySumDef_62
  split_ifs with h
  · have := IsHomogeneous.prod (R := K) Finset.univ _ _ fun i _ => isHomogeneous_X_pow i (μ i : ℕ)
    rwa [h] at this
  · exact isHomogeneous_zero _ _ _
omit [NumberField K] in
theorem submodule_deg_sum_eq_lem {G : MatrixLinearNs70 K N} (h : G.IsHomogeneous m) : ∃ c : _ → K, ∑ μ, c μ • mvpolyPolySumDef_62 K N m μ = G := by
  rw [← Submodule.mem_span_range_iff_exists_fun, G.as_sum]
  refine Submodule.sum_mem _ fun ν z => ?_
  have d : ν.degree = m := by_contra fun w => mem_support_iff.1 z (h.coeff_eq_zero w)
  rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (d ▸ ν.le_degree i)⟩,
    if_pos (ν.degree_eq_sum.symm.trans d)⟩)
theorem abelian_heights_le_lem_738 (x : ArtinGaloisStruct14 K N) (h : x ≠ 0) : logHeightFinrankDef_2 (fun μ => eval x (mvpolyPolySumDef_62 K N m μ)) ≤ m * ht x := by
  have := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => Fin (N + 1)) (x := fun _ => x) fun _ => h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [ht, ← mul_div_assoc, ← this]
  refine abelian_heights_exists_lem_170 fun μ => ?_
  unfold mvpolyPolySumDef_62
  split_ifs with c
  · let j : Fin m ≃ Σ i, Fin (μ i) := Fintype.equivOfCardEq (by simp [c])
    refine .inr ⟨fun a => (j a).1, .inl ?_⟩
    rw [j.prod_comp fun p => x p.1, Fintype.prod_sigma]
    simp
  · exact .inl (map_zero _)
def sumDef (y : ArtinGaloisStruct14 K N) (b : κ → K) (i j : Fin (N + 1)) (q : Fin (N + 1) × κ) : K :=
  ((if q.1 = j then y i else 0) - if q.1 = i then y j else 0) * b q.2
omit [NumberField K] in
theorem sum_eq_lem_1046 (y : ArtinGaloisStruct14 K N) (b : κ → K) (i j c) :
    sumDef y b i j ⬝ᵥ c = y i * ∑ a, c (j, a) * b a - y j * ∑ a, c (i, a) * b a := by
  simp only [sumDef, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, mul_comm (b _)]
theorem sum_exists_lem_274 (y : ArtinGaloisStruct14 K N) (b : κ → K) (i j) : logHeightFinrankDef_2 (sumDef y b i j) ≤ ht y + logHeightFinrankDef_2 b :=
  (combinatorics_graph_le_lem_412 (fun l => (if l = j then y i else 0) - if l = i then y j else 0) b).trans (add_le_add_left (abelian_heights_exists_lem_170 fun l => by
    split_ifs with a b b
    exacts [.inl (by rw [← a, ← b, sub_self]), .inr ⟨_, .inl (sub_zero _)⟩, .inr ⟨_, .inr (zero_sub _)⟩,
      .inl (sub_self _)]) _)
theorem rel (t : ArtinGaloisNs82 K N m) (B : κ → MatrixLinearNs70 K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPosition (2 * m) X) {J : ℝ} (ConvexMeasureNs1902 : 0 ≤ J)
    (h : ∀ x ∈ X, ht (t.arithmeticAction x) + logHeightFinrankDef_2 (fun a => eval x (B a)) ≤ J) : ∃ (c : Fin (N + 1) × κ → K) (r : K), r ≠ 0 ∧
      (∀ i, ∑ a, c (i, a) • B a = C r * t.F i) ∧
      logHeightFinrankDef_2 c ≤ ((N + 1) * Fintype.card κ) * J + ((N + 1) * Fintype.card κ) ^ 2 := by
  classical
  let φ : (Fin (N + 1) × κ → K) →ₗ[K] Fin (N + 1) → MatrixLinearNs70 K N :=
    .pi fun i => Fintype.linearCombination K B ∘ₗ LinearMap.funLeft K K (Prod.mk i)
  have hφ : ∀ c i, φ c i = ∑ a, c (i, a) • B a := fun c i => Fintype.linearCombination_apply _ _ _
  let R := fun p : X × Fin (N + 1) × Fin (N + 1) => sumDef (t.arithmeticAction p.1) (fun a => eval p.1.1 (B a)) p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = t.arithmeticAction p.1 p.2.1 * eval p.1.1 (φ c p.2.2) - t.arithmeticAction p.1 p.2.2 * eval p.1.1 (φ c p.2.1) :=
    fun p c => by simp only [R, sum_eq_lem_1046, hφ, map_sum, smul_eval]
  choose c hc using s
  have e : φ (fun q => c q.1 q.2) = t.F := funext fun i => (hφ _ i).trans (hc i)
  obtain ⟨v, v1, v2, v3⟩ := small R ConvexMeasureNs1902 (fun p => (sum_exists_lem_274 _ _ _ _).trans (h _ p.1.2)) φ
    ⟨_, fun z => t.polynomial_rings_ne_zero_lem_482 one_ne_zero (funext fun i => by rw [ArtinGaloisNs82.arithmeticAction, ← e, z]; exact map_zero _), fun p => by
      rw [hR, e]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨r, hr⟩ := t.matrix_linear_eq_lem_856 (G := φ v) (fun i => hφ v i ▸ IsHomogeneous.sum _ _ _ fun a _ =>
    (homogeneousSubmodule _ K m).smul_mem _ (hB a)) g fun x y i j =>
      sub_eq_zero.1 ((hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  exact ⟨v, r, fun z => v1 (funext fun i => by simp [hr, z]), fun i => (hφ v i).symm.trans (hr i), by simpa using v3⟩
theorem abelian_heights_le_of_card_sum_lem [Nonempty κ] (t : ArtinGaloisNs82 K N m) (B : κ → MatrixLinearNs70 K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPosition (2 * m) X) {J n : ℝ} (ConvexMeasureNs1902 : 0 ≤ J)
    (hn : (N + 1) * Fintype.card κ ≤ n) (h : ∀ x ∈ X, ht (t.arithmeticAction x) + logHeightFinrankDef_2 (fun a => eval x (B a)) ≤ J) (z : ArtinGaloisStruct14 K N) :
    ht (t.arithmeticAction z) ≤ logHeightFinrankDef_2 (fun a => eval z (B a)) + (n * J + 2 * n ^ 2) := by
  obtain ⟨c, r, abelianHeightsDef_526, a, b⟩ := rel t B hB s g ConvexMeasureNs1902 h
  have := card_sum_le_lem_100 c fun a => eval z (B a)
  rw [show (fun j => ∑ i, c (j, i) * eval z (B i)) = r • t.arithmeticAction z from funext fun j => by
    simpa [smul_eval, ArtinGaloisNs82.arithmeticAction] using congrArg (eval z) (a j), log_height_eq_lem_22 _ abelianHeightsDef_526] at this
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have linear_recurrence_eq_lem_500 : (Fintype.card κ : ℝ) ≤ (N + 1) * Fintype.card κ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  generalize ((N : ℝ) + 1) * Fintype.card κ = w at *
  rw [finrank_lt_lem_86]
  nlinarith
def IsAbelianHeightsLePred24 (N e : ℕ) : ℕ := 4 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2
theorem AbelianHeightsNs112.arithmeticAction {f : ArtinGaloisNs82 K N e} (h : f.PolynomialRingsNs4 X Y) (b : AbelianHeightsNs112 V Y) : ∀ x ∈ X, ht (f.arithmeticAction x) ≤ V := fun x y =>
  let ⟨_, c0, z⟩ := h x y
  (log_height_eq_lem_22 _ c0).symm.trans_le (b _ z).2
theorem abelian_heights_le_lem_778 {J : ℝ} (IsArtinGaloisEqPred1428 : 0 ≤ U) (h : J ≤ 2 * (e + 1) * U) :
    ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) * J + 2 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2 ≤ IsAbelianHeightsLePred24 N e * (U + 1) := by
  have a : (1 : ℝ) ≤ e + 1 := le_add_of_nonneg_left (by positivity)
  have b : (e : ℝ) + 1 ≤ (N + 1) ^ 2 * (e + 1) ^ (N + 1) := (le_self_pow₀ a N.succ_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)))
  rw [IsAbelianHeightsLePred24]
  push_cast
  generalize ((N : ℝ) + 1) ^ 2 * (e + 1) ^ (N + 1) = n at *
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b zero_le_two) IsArtinGaloisEqPred1428))
    (zero_le_one.trans (a.trans b)), mul_nonneg (sq_nonneg n) IsArtinGaloisEqPred1428]
theorem AbelianHeightsNs112.tensor_liouville_le_lem_6 (g : GeneralPosition k X) (a : AbelianHeightsNs112 U X) : 0 ≤ U :=
  let ⟨x, y, _⟩ := g.ex (matrix_linear_eq_lem_10792 fun _ _ => trivial)
  (log_height_ne_zero_lem_4 x).trans (a x y).2
theorem abelian_heights_le_lem_576 {f : ArtinGaloisNs82 K N e} (h : f.PolynomialRingsNs4 X Y) (g : GeneralPosition (2 * e) X) (a : AbelianHeightsNs112 U X) (b : AbelianHeightsNs112 U Y) {z : ArtinGaloisStruct14 K N}
    (z0 : z ≠ 0) : ht (f.arithmeticAction z) ≤ e * ht z + IsAbelianHeightsLePred24 N e * (U + 1) := by
  have IsArtinGaloisEqPred1428 := a.tensor_liouville_le_lem_6 g
  have MatrixLinearNs996 := N.cast_nonneg (α := ℝ)
  have e0 := e.cast_nonneg (α := ℝ)
  refine (abelian_heights_le_of_card_sum_lem f (mvpolyPolySumDef_62 K N e) abelian_heights_eq_lem_2062 (fun i => submodule_deg_sum_eq_lem (f.hom i)) g (J := U + e * U) (by positivity) ?_ (fun x y =>
    add_le_add (b.arithmeticAction h x y) ((abelian_heights_le_lem_738 x (a x y).1).trans (mul_le_mul_of_nonneg_left (a x y).2 e0))) z).trans
    (add_le_add (abelian_heights_le_lem_738 z z0) (abelian_heights_le_lem_778 IsArtinGaloisEqPred1428 (by nlinarith [mul_nonneg e0 IsArtinGaloisEqPred1428])))
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  nlinarith
theorem abelian_heights_le_of_mvpoly_poly_lem_10 {f : ArtinGaloisNs82 K N e} (matrixCoeffSumDef : ∀ i, MvPolynomial.X i ^ (m + e) ∈ Ideal.span (Set.range f.F)) (h : f.PolynomialRingsNs4 X Y)
    (g : GeneralPosition (2 * (m + e)) X) (a : AbelianHeightsNs112 U X) (b : AbelianHeightsNs112 U Y) {z : ArtinGaloisStruct14 K N} (z0 : z ≠ 0) :
    e * ht z ≤ ht (f.arithmeticAction z) + IsAbelianHeightsLePred24 N (m + e) * (U + 1) := by
  have IsArtinGaloisEqPred1428 := a.tensor_liouville_le_lem_6 g
  have e0 := e.cast_nonneg (α := ℝ)
  have k : ∀ x : ArtinGaloisStruct14 K N, x ≠ 0 → logHeightFinrankDef_2 (fun p : _ × Fin (N + 1) => eval x (mvpolyPolySumDef_62 K N m p.1 * f.F p.2)) ≤
      m * ht x + ht (f.arithmeticAction x) := fun x y => by
    simp only [map_mul]
    exact (combinatorics_graph_le_lem_412 (fun μ => eval x (mvpolyPolySumDef_62 K N m μ)) (f.arithmeticAction x)).trans (add_le_add_left (abelian_heights_le_lem_738 x y) _)
  have := abelian_heights_le_of_card_sum_lem (ArtinGaloisNs82.tensorPower K N (m + e)) _ (fun p : _ × Fin (N + 1) => (abelian_heights_eq_lem_2062 p.1).mul (f.hom p.2)) (fun i => by
      obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_sum_eq_lem_86 f.hom (isHomogeneous_X_pow i _) (matrixCoeffSumDef i)
      choose c hc using fun j => submodule_deg_sum_eq_lem (witt_subspace_eq_lem_336 j)
      refine ⟨fun p => c p.2 p.1, Eq.trans ?_ core_arithmetic_exists_lem_182⟩
      simp only [Fintype.sum_prod_type_right, ← hc, Finset.sum_mul, smul_mul_assoc])
    g (J := (m + e : ℕ) * U + (m * U + U)) (by positivity) ?_ (fun x y => add_le_add (by
      rw [ArtinGaloisNs82.abs_eq_lem_1054, finrank_lt_lem_86, log_height_eq_lem_48]
      exact mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) ((k x (a x y).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) (b.arithmeticAction h x y)))) z |>.trans
    (add_le_add (k z z0) (abelian_heights_le_lem_778 (N := N) (e := m + e) IsArtinGaloisEqPred1428 (by push_cast; nlinarith [mul_nonneg e0 IsArtinGaloisEqPred1428])))
  · rw [ArtinGaloisNs82.abs_eq_lem_1054, finrank_lt_lem_86, log_height_eq_lem_48, ← finrank_lt_lem_86, Nat.cast_add] at this
    linarith
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm (_ ^ _) ((N : ℝ) + 1), ← mul_assoc, ← sq]
    gcongr
    linarith
theorem AbelianHeightsNs112.map (a : AbelianHeightsNs112 U X) (s : K →+* L) : AbelianHeightsNs112 U ((s ∘ ·) '' X) := by
  rintro _ ⟨x, y, rfl⟩
  exact ⟨fun z => (a x y).1 (funext fun i => (map_eq_zero s).1 (congrFun z i)), (log_height_eq_zero_lem_26 s x).trans_le (a x y).2⟩
theorem abelian_heights_le_lem_638 {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (a : AbelianHeightsNs112 U X) (z : ArtinGaloisStruct14 K N) :
    ht (u.1 *ᵥ z) ≤ ht z + 2 * (N + 1) ^ 4 * (U + 1) := by
  let S := {x ∈ X | ht (u.1 *ᵥ x) ≤ 0}
  have one : logHeightFinrankDef_2 ((0 : Unit → K) ^ 0) ≤ 0 := by rw [log_height_eq_lem_48, Nat.cast_zero, zero_mul]
  have fr : Frame ((u.1 *ᵥ ·) '' S) := ⟨h.1.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((abelian_heights_exists_lem_170 fun _ => .inr ⟨(), .inl (by simp)⟩).trans one)⟩, y.2⟩,
    fun i => (h.2 i).imp fun c w => ⟨w.1, w.2.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((abelian_heights_exists_lem_170 fun b => by by_cases n : b = i <;> simp [n]).trans ((log_height_eq_lem_22 _ w.1).trans_le one))⟩, y.2⟩⟩⟩
  have IsArtinGaloisEqPred1428 : 0 ≤ U := h.1.elim fun x y => (log_height_ne_zero_lem_4 x).trans (a x y.1).2
  let R := fun p : S × Fin (N + 1) × Fin (N + 1) => sumDef (u.1 *ᵥ p.1.1) p.1.1 p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = (u.1 *ᵥ p.1.1) p.2.1 * (of (Function.curry c) *ᵥ p.1.1) p.2.2 -
      (u.1 *ᵥ p.1.1) p.2.2 * (of (Function.curry c) *ᵥ p.1.1) p.2.1 := fun p c => sum_eq_lem_1046 _ _ _ _ _
  obtain ⟨v, v1, v2, v3⟩ := small R IsArtinGaloisEqPred1428 (fun p => (sum_exists_lem_274 _ _ _ _).trans
    ((add_le_add p.1.2.2 (a _ p.1.2.1).2).trans_eq (zero_add _))) LinearMap.id
    ⟨fun q => u.1 q.1 q.2, fun w => u.ne_zero (Matrix.ext fun i j => congrFun w (i, j)), fun p => by
      rw [hR]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨t, ht'⟩ := fr.matrixDef_14 (RingHom.id K) (RingHom.id K) (A := of (Function.curry v) * u⁻¹.1) (by
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ArtinGaloisNs82.matrix_linear_eq_lem_10858 u x ▸ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 u).polynomial_rings_ne_zero_lem_482 (a x y.1).1)
    replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
    refine ⟨(of (Function.curry v) *ᵥ x) i / (u.1 *ᵥ x) i, funext fun j => ?_⟩
    change (_ *ᵥ u.1 *ᵥ x) j = _ * (u.1 *ᵥ x) j
    rw [mulVec_mulVec, Units.inv_mul_cancel_right, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination (hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, one_mul] at ht'
  have := card_sum_le_lem_100 v z
  rw [show (fun j => ∑ i, v (j, i) * z i) = t • u.1 *ᵥ z from (congrArg (· *ᵥ z) ht').trans (smul_mulVec _ _ _),
    log_height_eq_lem_22 _ fun w => v1 (funext fun q => by simpa [w] using congrFun₂ ht' q.1 q.2)] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at v3 this
  push_cast at v3 this
  have n1 : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left N.cast_nonneg
  have polynomial_rings_not_lem_24 := le_self_pow₀ n1 four_ne_zero
  have convexMeasureDef_106 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ n1 (by norm_num : 2 ≤ 4)) IsArtinGaloisEqPred1428
  rw [finrank_lt_lem_86, finrank_lt_lem_86]
  nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans n1) 4) IsArtinGaloisEqPred1428]

end ArtinGaloisNs2890
