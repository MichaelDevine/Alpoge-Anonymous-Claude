module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
import Proofs.CoreArithmetic.MatrixLinearNs12LogExpPrime
import Proofs.TensorLiouville.MatrixLinearNs2264CoreArithmetic2190
import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12 Arithmetic2.Variants.PolynomialRingsNs966
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef matrixLinearDef_886)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (WittSubspaceNs188 norm_iff_lem)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem power_2)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Order (prodDef_116 mvpolyPolyDef_610)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (hab : a ≤ b) : Bounded2 b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (hx : AlgOfSize a y x) (hab : a ≤ b) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hab, hz⟩

private theorem polynomial_rings_le_lem_1326 (X : ComplexAnalyticNs64) {a b : ℕ} (hX : X.PolynomialRingsNs10 a) (hab : a ≤ b) : X.PolynomialRingsNs10 b := by
  have h : Sized2 a X.toPolynomialRingsNs44 X.y X.c X.w := hX
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hab, fun j => artin_galois_prop_lem_3028 (h.size.1 j) hab,
    fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hab, fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hab⟩

private theorem log_height_le_lem_88 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem matrix_linear_prop_lem_1478 (X : ComplexAnalyticNs64) {g g' e e' : ℕ} {J : ℝ} (hX : X.SchemesCurvesNs180 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.SchemesCurvesNs180 g' e' J := by
  obtain ⟨hs, ⟨ht₁, ht₂⟩, ⟨matrix_eq_zero_lem_168, hc⟩, hgen⟩ := hX
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg e) matrix_eq_zero_lem_168
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have matrix_linear_eq_zero_lem_1192 : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨polynomial_rings_le_lem_1326 X hs hg, ⟨fun l => (ht₁ l).trans (mul_le_mul_of_nonneg_right hg' h_lt_hyp_1466),
    fun i => (ht₂ i).trans (mul_le_mul_of_nonneg_right hg' h_lt_hyp_1466)⟩, ⟨matrix_linear_eq_zero_lem_1192.trans matrix_eq_zero_lem_168,
    fun k => le_trans (mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 (log_height_le_lem_88 _)) (hc k)⟩,
    fun f hf => hgen f (artin_galois_prop_lem_3028 hf he)⟩

private theorem abelian_heights_le_lem_194 (X : ComplexAnalyticNs64) {a b : ℕ} {Φ : Finset X.K} (hΦ : X.CombinatoricsGraphNs372 a Φ)
    (hab : a ≤ b) : X.CombinatoricsGraphNs372 b Φ :=
  ⟨⟨hΦ.1.1.trans hab, fun x hx => artin_galois_prop_lem_3028 (hΦ.1.2 x hx) hab⟩, hΦ.2⟩

private theorem combinatorics_graph_prop_lem_842 (X : ComplexAnalyticNs64) {a b : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 a v) (hab : a ≤ b) : X.MatrixLinearNs220 b v :=
  ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun c i => artin_galois_prop_lem_3028 (core_arithmetic_eq_lem_15176.2.2 c i) hab⟩

private def matrixLinearDef_606 (X : ComplexAnalyticNs64) (hind : AlgebraicIndependent ℚ X.y) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hind

private theorem abelian_heights_prop_lem_628 {G : ℕ → ℕ} (hs : PolynomialRingsNs10.CoreArithmeticNs134 G) (X : ComplexAnalyticNs64)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : AlgOfSize d X.y a)
    (hb : AlgOfSize d X.y b) :
    AlgOfSize (G d) X.y (a * b) ∧ AlgOfSize (G d) X.y a⁻¹ ∧
      AlgOfSize (G d) X.y 0 ∧ AlgOfSize (G d) X.y 1 := by
  obtain ⟨-, hmul, -, hinv, -, hint⟩ := hs.1 (matrixLinearDef_606 X hind) d a b ha hb
  have h0 := hint 0 (by simp)
  have h1 := hint 1 (by simpa using Nat.one_le_two_pow)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  exact ⟨hmul, hinv, h0, h1⟩

private theorem combinatorics_graph_prop_lem_818 {G : ℕ → ℕ} (hs : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_55074 : CoreArithmeticNs3170 G) (X : ComplexAnalyticNs64)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : AlgOfSize d X.y a)
    (hb : AlgOfSize d X.y b) : AlgOfSize (G (G d)) X.y (a / b) := by
  have hi := (abelian_heights_prop_lem_628 hs X hind hb hb).2.1
  rw [div_eq_mul_inv]
  exact (abelian_heights_prop_lem_628 hs X hind (artin_galois_prop_lem_3028 ha (h_step_hyp_55074.core_arithmetic_le_lem_36 d).le) hi).1

private theorem det_prop_of_matrix_lem_6 {G : ℕ → ℕ} (hs : PolynomialRingsNs10.CoreArithmeticNs134 G) (X : ComplexAnalyticNs64)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, AlgOfSize d X.y (M a b)) : AlgOfSize (G d) X.y M.det :=
  (hs.2.1 (matrixLinearDef_606 X hind) d (Fin r)).2 M (by simpa using hr) hM

private theorem abelian_heights_prop_of_matrix_lem_2 {G : ℕ → ℕ} (hs : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_55074 : CoreArithmeticNs3170 G) (X : ComplexAnalyticNs64)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, AlgOfSize d X.y (M a b)) (a b : Fin r) : AlgOfSize (G^[4] d) X.y (M⁻¹ a b) := by
  have hd : d ≤ G d := (h_step_hyp_55074.core_arithmetic_le_lem_36 d).le
  obtain ⟨-, -, h0, h1⟩ := abelian_heights_prop_lem_628 hs X hind (hM a a) (hM a a)
  have hM' : ∀ p q, AlgOfSize (G d) X.y (M p q) := fun p q => artin_galois_prop_lem_3028 (hM p q) hd
  have artin_galois_le_lem_3434 : ∀ p q, AlgOfSize (G d) X.y (M.updateRow b (Pi.single a 1) p q) := by
    intro p q
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne q a with rfl | hq
      · simpa using h1
      · simpa [Pi.single_apply, hq] using h0
    · exact hM' p q
  have hadj := det_prop_of_matrix_lem_6 hs X hind (hr.trans hd) _ artin_galois_le_lem_3434
  have diff_det_eq_of_matrix_lem_6 := det_prop_of_matrix_lem_6 hs X hind (hr.trans hd) M hM'
  have hinv := (abelian_heights_prop_lem_628 hs X hind diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6).2.1
  have := (abelian_heights_prop_lem_628 hs X hind hinv (artin_galois_prop_lem_3028 hadj (h_step_hyp_55074.core_arithmetic_le_lem_36 _).le)).1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  exact this

private theorem mvpoly_poly_mem_of_sum_lem {σ ι : Type} (s : Finset ι) (l : ι → σ) (p : ι → ℕ) {d : ℕ}
    (hd : ∑ j ∈ s, p j ≤ d) :
    Bounded2 d (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) := by
  classical
  have e : (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (l j) (p j)) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ j ∈ s, ((MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      _ ≤ d := hd
  · rw [e, MvPolynomial.support_monomial]
    simpa [MvPolynomial.coeff_monomial] using Nat.one_le_two_pow

private theorem prod_prop_of_sum_lem_8 {G : ℕ → ℕ} (hs : PolynomialRingsNs10.CoreArithmeticNs134 G) (E : ArtinGaloisNs758) {n d : ℕ}
    (t : Fin n → E.K) (matrix_linear_exists_lem_1318 : ∀ j, t j ≠ 0) (htd : ∀ j, AlgOfSize d E.y (t j)) (p q : Fin n → ℕ)
    (hp : ∑ j, p j ≤ d) (hq : ∑ j, q j ≤ d) :
    AlgOfSize (G d) E.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := by
  have coeff_ne_zero_of_val_lem : (∏ j, t j ^ q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (matrix_linear_exists_lem_1318 j)
  refine (hs.2.1 E d (Fin n)).1 t _ htd
    ⟨_, _, mvpoly_poly_mem_of_sum_lem Finset.univ id p hp, mvpoly_poly_mem_of_sum_lem Finset.univ id q hq, ?_, ?_⟩
  · simpa only [map_prod, map_pow, MvPolynomial.aeval_X, id] using coeff_ne_zero_of_val_lem
  · simp only [map_prod, map_pow, MvPolynomial.aeval_X, id]
    field_simp

private theorem abs_mem_lem_276 {G : ℕ → ℕ} (h_step_hyp_38392 : IsMatrixLinearEqZeroPred20 G) (X : ComplexAnalyticNs64) {L e r m : ℕ}
    (log_height_finrank_log_le_lem_8 : X.PolynomialRingsNs10 L) (h_log_supp_eq_hyp_4 : m ≤ L) (h_eq_hyp_9156 : G L ≤ e) (hgen : IsWittSubspaceMemPred14 e X.y X.z)
    (v : Fin r → Derivation ℚ X.K X.K) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 L v) {x : X.K} (hx : AlgOfSize L X.y x) :
    ∀ n ≤ m, ∀ a : Fin n → Fin r, abs_sum_exists_of_deg_lem (v ∘ a) x ∈ X.z.A := fun n hn a =>
  hgen _ (artin_galois_prop_lem_3028 (h_step_hyp_38392 X L n (v ∘ a) x log_height_finrank_log_le_lem_8 (hn.trans h_log_supp_eq_hyp_4)
    (fun b => ⟨core_arithmetic_eq_lem_15176.1 (a b), fun i => core_arithmetic_eq_lem_15176.2.2 (a b) i⟩) hx) h_eq_hyp_9156)

private theorem prod_mem_lem_38 {K : Type} [Field K] (z : CoreArithmeticNs62 K ℚ) {n : ℕ} (t : Fin n → K)
    (ht : ∀ j, t j ∈ z.A) (k : ℕ) (T : Finset (Fin n)) :
    prodDef_116 t k T ∈ z.A ∧
      z.val (prodDef_116 t k T) = ∏ j, if j ∈ T then z.val (t j) ^ k else 1 := by
  unfold prodDef_116
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if j ∈ T then t j ^ k else 1) ∈ z.A :=
    fun j _ => by
      split_ifs
      · exact z.A.pow_mem (ht j) k
      · exact z.A.one_mem
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [CoreArithmeticNs1714.prod_mem_lem_162 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact CoreArithmeticNs1714.artin_galois_eq_zero_lem_8 z (ht j) k
  · exact CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2 z

private theorem prod_mem_lem_50 {K : Type} [Field K] (z : CoreArithmeticNs62 K ℚ) (hz : MatrixLinearNs82 z)
    {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ∈ z.A) (h0 : ∀ j, z.val (t j) ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) (b : Fin n → Fin k) :
    mvpolyPolyDef_610 t k T b ∈ z.A ∧ z.val (mvpolyPolyDef_610 t k T b) =
      ∏ j, if j ∈ T then (z.val (t j))⁻¹ ^ (k - (b j : ℕ)) else z.val (t j) ^ (b j : ℕ) := by
  unfold mvpolyPolyDef_610
  have hinv := fun j => CoreArithmeticNs1714.abs_ne_zero_lem z hz (ht j) (h0 j)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ T then (t j)⁻¹ ^ (k - (b j : ℕ)) else t j ^ (b j : ℕ)) ∈ z.A := fun j _ => by
    split_ifs
    · exact z.A.pow_mem (hinv j).1 _
    · exact z.A.pow_mem (ht j) _
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [CoreArithmeticNs1714.prod_mem_lem_162 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [CoreArithmeticNs1714.artin_galois_eq_zero_lem_8 z (hinv j).1, (hinv j).2]
  · exact CoreArithmeticNs1714.artin_galois_eq_zero_lem_8 z (ht j) _

private theorem matrix_linear_eq_of_matrix_lem_472 {K : Type} [Field K] (z : CoreArithmeticNs62 K ℚ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) K) (hA : ∀ i j, A i j ∈ z.A) (hB : ∀ i j, B i j ∈ z.A) :
    (A * B).map z.val = A.map z.val * B.map z.val := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [CoreArithmeticNs1714.sum_mem_lem_4 z _ _ fun l _ => z.A.mul_mem (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => CoreArithmeticNs1714.artin_galois_mem_lem_24 z (hA i l) (hB l j)

private theorem exp_prime_lt_lem (μ : ℝ) (w : Option Nat.Primes) : 0 < MatrixLinearNs768.bound μ w := by
  cases w <;> simp [MatrixLinearNs768.bound, Real.exp_pos]

private theorem abelian_heights_eq_of_prime_lem_42 (Λ μ : ℝ) (m : ℕ) (w : Option Nat.Primes) :
    MatrixLinearNs768.bound (-Λ) w ^ m * MatrixLinearNs768.bound μ w = MatrixLinearNs768.bound (μ - m * Λ) w ^ 1 := by
  cases w with
  | none =>
    simp only [MatrixLinearNs768.bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [MatrixLinearNs768.bound]

private theorem log_supp_sum_le_lem_2 (card_le_lem_860 : WittSubspaceNs188) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (padicNormAbsPrimeDef w x))).Finite ∧
      ∑ᶠ w, Real.log (max 1 (padicNormAbsPrimeDef w x)) ≤ ht x := by
  obtain ⟨zmodDef_48, -, mvpoly_poly_tot_deg_le_lem_206⟩ := card_le_lem_860
  obtain ⟨hfin, hsum, hle⟩ := mvpoly_poly_tot_deg_le_lem_206 x hx
  have hpos : ∀ w, 0 < padicNormAbsPrimeDef w x := fun w => by rw [← zmodDef_48]; exact (norm_iff_lem w).pos hx
  have key : ∀ w, Real.log (max 1 (padicNormAbsPrimeDef w x)) =
      (Real.log (padicNormAbsPrimeDef w x) + |Real.log (padicNormAbsPrimeDef w x)|) / 2 := by
    intro w
    rcases le_total (padicNormAbsPrimeDef w x) 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, abs_of_nonpos (Real.log_nonpos (hpos w).le h1)]
      ring
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
  have h1 : (Function.support fun w => Real.log (max 1 (padicNormAbsPrimeDef w x))) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hw ⊢
    intro h0
    apply hw
    rw [key, h0]
    simp
  have h2 : (Function.support fun w => |Real.log (padicNormAbsPrimeDef w x)|) ⊆ hfin.toFinset := by
    intro w hw
    simpa [Function.mem_support] using hw
  have h3 : (Function.support fun w => Real.log (padicNormAbsPrimeDef w x)) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hfin.toFinset.finite_toSet.subset h1, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h1]
  rw [finsum_eq_sum_of_support_subset _ h3] at hsum
  rw [finsum_eq_sum_of_support_subset _ h2] at hle
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
  linarith

theorem abelian_heights_eq_lem_1322 : IsMatrixLinearEqPred706 := by
  intro card_le_lem_860 leading G G' hG hs zmodDef_48 diff_deriv_eq_lem_12 hvol h_step_hyp_38392 h_step_hyp_59630 X E Φ r n k m g v i y Λ η J h_le_hyp_4028 hΦ
    h_supp_mem_hyp_54 h_le_hyp_6000 h_step_hyp_29848 h_step_hyp_61588 hy polynomial_rings_le_of_mvpoly_poly_lem_152 coeff_ne_zero_of_val_lem
  classical
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := hG.1
  have h_step_hyp_24042 : ∀ j ≤ 99, G^[j] g ≤ G' g := fun j hj => hG.le le_rfl hj
  have hmono : ∀ {j j' : ℕ}, j ≤ j' → G^[j] g ≤ G^[j'] g := fun h => h_step_hyp_55074.core_arithmetic_le_lem_2330 h le_rfl
  have log_height_finrank_log_le_lem_8 : X.PolynomialRingsNs10 g := h_le_hyp_4028.1
  have hind : AlgebraicIndependent ℚ X.y := (log_height_finrank_log_le_lem_8 : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w).indep
  have hsg : X.s ≤ g := by have := (log_height_finrank_log_le_lem_8 : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w).card_le; omega
  have hgen : IsWittSubspaceMemPred14 (G' g) X.y X.z := h_le_hyp_4028.2.2.2
  have h_le_hyp_12846 : ∀ j ≤ 98, X.SchemesCurvesNs180 (G^[j] g) (G (G^[j] g)) J := fun j hj =>
    matrix_linear_prop_lem_1478 X h_le_hyp_4028 (h_step_hyp_55074.core_arithmetic_le_lem_262 j g)
      (by rw [← Function.iterate_succ_apply' G j g]; exact h_step_hyp_24042 _ (by omega))
  have h_step_hyp_14188 : X.SchemesCurvesNs180 g (G g) J := h_le_hyp_12846 0 (by omega)
  have h_poly_deriv_ne_zero_hyp := diff_deriv_eq_lem_12 X g (Fin r) v log_height_finrank_log_le_lem_8 h_supp_mem_hyp_54
  have hrs : r ≤ X.s := by simpa using h_poly_deriv_ne_zero_hyp.1
  set t : Fin n → X.K := X.T ∘ i with h_step_hyp_45322
  have h_mem_hyp_1160 : ∀ j, t j ∈ Φ := fun j => (hΦ.2.2 (i j)).1
  have matrix_linear_exists_lem_1318 : ∀ j, t j ≠ 0 := fun j => hΦ.2.1 _ (h_mem_hyp_1160 j)
  have core_arithmetic_eq_lem_3266 : ∀ j, AlgOfSize g X.y (t j) := fun j => hΦ.1.2 _ (h_mem_hyp_1160 j)
  have htA : ∀ j, t j ∈ X.z.A := fun j => X.mem.2.2 (i j)
  have h_ne_zero_hyp_1096 : ∀ j, X.z.val (t j) ≠ 0 := fun j => ((zmodDef_48 X g J).2 h_step_hyp_14188 (t j) (core_arithmetic_eq_lem_3266 j)).1 (matrix_linear_exists_lem_1318 j)
  have hnk : n * k ≤ G^[1] g := h_step_hyp_55074.tensor_liouville_le_lem_8 (i := 0) (by simp; omega) (by simp; omega)
  have hsum : ∀ p : Fin n → ℕ, (∀ j, p j ≤ k) → ∑ j, p j ≤ G^[1] g := fun p hp =>
    le_trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp j) hnk
  have h_step_hyp_35102 : ∀ j, AlgOfSize (G^[1] g) X.y (t j) := fun j =>
    artin_galois_prop_lem_3028 (core_arithmetic_eq_lem_3266 j) (h_step_hyp_55074.core_arithmetic_le_lem_262 1 g)
  have h_step_hyp_34872 : ∀ p q : Fin n → ℕ, (∀ j, p j ≤ k) → (∀ j, q j ≤ k) →
      AlgOfSize (G^[7] g) X.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := fun p q hp hq =>
    artin_galois_prop_lem_3028 (prod_prop_of_sum_lem_8 hs (matrixLinearDef_606 X hind) t matrix_linear_exists_lem_1318 h_step_hyp_35102 p q (hsum p hp) (hsum q hq))
      (by rw [← Function.iterate_succ_apply' G 1 g]; exact hmono (by norm_num))
  have h_step_hyp_13238 : ∀ b : Fin n → Fin k, AlgOfSize (G^[7] g) X.y (power_2 t b) := fun b => by
    have := h_step_hyp_34872 (fun j => b j) (fun _ => 0) (fun j => (b j).isLt.le) (fun _ => Nat.zero_le _)
    simpa [power_2] using this
  have h_step_hyp_42390 : ∀ T : Finset (Fin n), AlgOfSize (G^[7] g) X.y (prodDef_116 t k T)⁻¹ := fun T => by
    have := h_step_hyp_34872 (fun _ => 0) (fun j => if j ∈ T then k else 0) (fun _ => Nat.zero_le _)
      (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then k else 0)) = prodDef_116 t k T := by
      unfold prodDef_116
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    simpa using this
  have h_step_hyp_46150 : ∀ (T : Finset (Fin n)) (b : Fin n → Fin k),
      AlgOfSize (G^[7] g) X.y (mvpolyPolyDef_610 t k T b) := fun T b => by
    have := h_step_hyp_34872 (fun j => if j ∈ T then 0 else b j) (fun j => if j ∈ T then k - b j else 0)
      (fun j => by have := (b j).isLt; split_ifs <;> omega) (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then 0 else (b j : ℕ))) /
        (∏ j, t j ^ (if j ∈ T then k - (b j : ℕ) else 0)) = mvpolyPolyDef_610 t k T b := by
      unfold mvpolyPolyDef_610
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [inv_pow]
    rwa [e] at this
  have hMf : ∀ f : X.K, f ∈ Φ → ∀ a, AlgOfSize (G^[3] g) X.y (v a f / f) := fun f hf a =>
    combinatorics_graph_prop_lem_818 hs h_step_hyp_55074 X hind (h_poly_deriv_ne_zero_hyp.2.1 a f (hΦ.1.2 f hf))
      (artin_galois_prop_lem_3028 (hΦ.1.2 f hf) (h_step_hyp_55074.core_arithmetic_le_lem_36 g).le)
  have val_fld_3896 : G^[7] g ≤ G' g := h_step_hyp_24042 7 (by norm_num)
  have h_ideal_mem_hyp_64 : g ≤ G^[7] g := h_step_hyp_55074.core_arithmetic_le_lem_262 7 g
  have h_step_hyp_34608 : ∀ x, AlgOfSize (G^[7] g) X.y x → x ∈ X.z.A := fun x hx =>
    hgen x (artin_galois_prop_lem_3028 hx val_fld_3896)
  have h_step_hyp_35986 : X.PolynomialRingsNs10 (G^[7] g) := polynomial_rings_le_lem_1326 X log_height_finrank_log_le_lem_8 h_ideal_mem_hyp_64
  have h_step_hyp_53748 : X.MatrixLinearNs220 (G^[7] g) v := combinatorics_graph_prop_lem_842 X h_supp_mem_hyp_54 h_ideal_mem_hyp_64
  have val_fld_650 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have h_step_hyp_19600 : ∀ {x : X.K}, AlgOfSize (G^[7] g) X.y x → ∀ n' ≤ m, ∀ a : Fin n' → Fin r,
      abs_sum_exists_of_deg_lem (v ∘ a) x ∈ X.z.A := fun hx =>
    abs_mem_lem_276 h_step_hyp_38392 X h_step_hyp_35986 (by omega) (by rw [val_fld_650]; exact h_step_hyp_24042 8 (by norm_num)) hgen v h_step_hyp_53748 hx
  obtain ⟨e, he, h_coeff_eq_hyp_48⟩ := h_step_hyp_61588
  obtain ⟨I, hI⟩ := Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Order.sum_exists_of_matrix_det_lem_2 e he
    (fun a : Fin m → Fin r => ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 t b))) coeff_ne_zero_of_val_lem
  set θ : ℚ :=
    ∑ a : Fin m → Fin r, (∏ j, e (I j) (a j)) * ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 t b))
    with hθ
  have h_ne_zero_hyp_2022 : θ ≠ 0 := hI
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => mvpolyPolyDef_610 t k p.1 p.2
  have h_step_hyp_35856 : S.card ≤ G^[7] g := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    exact (h_step_hyp_55074.tensor_liouville_le_lem_8 (i := 1) (h_step_hyp_55074.core_arithmetic_le_lem_770 (i := 0) (by simp; omega))
      (h_step_hyp_55074.artin_galois_le_of_nat_deg_lem (i := 0) (by simp; omega) (by simp; omega))).trans (hmono (by norm_num))
  obtain ⟨Φ', h_step_hyp_48670, hsub, h_eq_hyp_6708⟩ := h_step_hyp_59630 X E Φ S r m (G^[7] g) v J (h_le_hyp_12846 7 (by norm_num))
    (abelian_heights_le_lem_194 X hΦ h_ideal_mem_hyp_64) h_step_hyp_53748 ⟨h_step_hyp_35856, fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact h_step_hyp_46150 p.1 p.2⟩ (by omega)
  obtain ⟨hv₁, h_supp_eq_hyp_34, -, -⟩ := hvol X E Φ g (Fin r) v J h_step_hyp_14188 hΦ h_supp_mem_hyp_54
  obtain ⟨hv', h_prod_hyp_16, -, -⟩ := hvol X E Φ' (G (G^[7] g)) (Fin r) v J
    (by rw [val_fld_650]; exact h_le_hyp_12846 8 (by norm_num)) h_step_hyp_48670
    (combinatorics_graph_prop_lem_842 X h_supp_mem_hyp_54 (by rw [val_fld_650]; exact h_step_hyp_55074.core_arithmetic_le_lem_262 8 g))
  refine ⟨Φ', abelian_heights_le_lem_194 X h_step_hyp_48670 (by rw [val_fld_650]; exact h_step_hyp_24042 8 (by norm_num)), hsub, ?_⟩
  have h_step_hyp_14294 : ∀ w x, norm_iff_lem w x = padicNormAbsPrimeDef w x := card_le_lem_860.1
  have matrix_linear_eq_lem_414 : ∀ w x, 0 ≤ padicNormAbsPrimeDef w x := fun w x => by rw [← h_step_hyp_14294]; exact (norm_iff_lem w).nonneg _
  let matrix_linear_iff_lem_906 : Option Nat.Primes → ℝ := fun w => X.IsMatrixDetPrimeMemPred E Φ v w ^ 2 ^ m
  let h_prime_hyp_8 : Option Nat.Primes → ℝ := fun w =>
    X.IsMatrixDetPrimeMemPred E Φ' v w ^ 2 ^ m * ∏ j, max 1 (padicNormAbsPrimeDef w (X.z.val (t j))) ^ k
  have hM : ∀ w, 0 < ∏ j, max 1 (padicNormAbsPrimeDef w (X.z.val (t j))) ^ k :=
    fun w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hloc : ∀ w, 0 < matrix_linear_iff_lem_906 w ∧ 0 < h_prime_hyp_8 w ∧ padicNormAbsPrimeDef w θ * matrix_linear_iff_lem_906 w ≤
      matrixLinearDef_886 (norm_iff_lem w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        MatrixLinearNs768.bound (k * J - m * Λ) w ^ 1 * h_prime_hyp_8 w := by
    intro w
    have hV₁ := (hv₁ w).1
    have hV' := (hv' w).1
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM w), ?_⟩
    obtain ⟨f, C, hf, h_step_hyp_39844, hW⟩ := h_eq_hyp_6708 w
    set Mf : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a q => v a (f q) / f q with h_step_hyp_43832
    have h_step_hyp_61744 : ∀ p q, AlgOfSize (G^[3] g) X.y (Mf p q) := fun p q => hMf (f q) (hf q).1 p
    have h_step_hyp_21268 : Mf⁻¹ = C := Matrix.inv_eq_left_inv h_step_hyp_39844
    have h_step_hyp_490 : ∀ p q, AlgOfSize (G^[7] g) X.y (C p q) := fun p q => by
      rw [← h_step_hyp_21268]
      have := abelian_heights_prop_of_matrix_lem_2 hs h_step_hyp_55074 X hind (d := G^[3] g)
        ((hrs.trans hsg).trans (h_step_hyp_55074.core_arithmetic_le_lem_262 3 g)) Mf h_step_hyp_61744 p q
      rwa [← Function.iterate_add_apply] at this
    have h_mem_hyp_444 : ∀ p q, Mf p q ∈ X.z.A := fun p q =>
      h_step_hyp_34608 _ (artin_galois_prop_lem_3028 (h_step_hyp_61744 p q) (hmono (by norm_num)))
    have hCA : ∀ p q, C p q ∈ X.z.A := fun p q => h_step_hyp_34608 _ (h_step_hyp_490 p q)
    set s : Matrix (Fin r) (Fin r) ℚ := e * Mf.map X.z.val with h_step_hyp_21154
    have hsq : ∀ I' q, s I' q = Matrix.mulVec e (X.row v (f q)) I' := by
      intro I' q
      simp [h_step_hyp_21154, h_step_hyp_43832, Matrix.mul_apply, Matrix.mulVec, dotProduct, ComplexAnalyticNs64.row]
    have core_arithmetic_eq_lem_4516 : e = s * C.map X.z.val := by
      rw [h_step_hyp_21154, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_472 X.z Mf C h_mem_hyp_444 hCA, mul_eq_one_comm.1 h_step_hyp_39844,
        Matrix.map_one _ (CoreArithmeticNs1714.artin_galois_eq_zero_lem_6 X.z) (CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2 X.z), Matrix.mul_one]
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < padicNormAbsPrimeDef w (X.z.val (t j))
    have h_step_hyp_1460 : ∀ j, j ∈ T ↔ 1 < padicNormAbsPrimeDef w (X.z.val (t j)) := fun j => by simp [T]
    have h_eq_hyp_2804 := prod_mem_lem_38 X.z t htA k T
    have h_step_hyp_9422 : X.z.val (prodDef_116 t k T) ≠ 0 := by
      rw [h_eq_hyp_2804.2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact pow_ne_zero _ (h_ne_zero_hyp_1096 j)
        · exact one_ne_zero
    have h_eq_hyp_9432 := CoreArithmeticNs1714.abs_ne_zero_lem X.z X.isLocal h_eq_hyp_2804.1 h_step_hyp_9422
    have polynomial_rings_eq_lem_148 : ∀ b, (prodDef_116 t k T)⁻¹ * power_2 t b = mvpolyPolyDef_610 t k T b := fun b => by
      rw [Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Order.tensor_liouville_eq_lem_692 t matrix_linear_exists_lem_1318 T b,
        inv_mul_cancel_left₀ (Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Order.tensor_liouville_ne_zero_lem_30 t matrix_linear_exists_lem_1318 k T)]
    have h_eq_hyp_322 : ∀ κ : Fin m → Fin r, ∑ α : Fin m → Fin r, (∏ j, C.map X.z.val (κ j) (α j)) *
        ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ α) (power_2 t b)) = X.z.val (prodDef_116 t k T) *
          ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (fun j => ∑ q, C (κ j) q • v q) (mvpolyPolyDef_610 t k T b)) := by
      intro κ
      have hmem : ∀ n' ≤ m, ∀ α : Fin n' → Fin r, abs_sum_exists_of_deg_lem (v ∘ α) (prodDef_116 t k T)⁻¹ ∈ X.z.A ∧
          (∀ j q, abs_sum_exists_of_deg_lem (v ∘ α) (C (κ j) q) ∈ X.z.A) ∧ ∀ b, abs_sum_exists_of_deg_lem (v ∘ α) (power_2 t b) ∈ X.z.A :=
        fun n' hn' α => ⟨h_step_hyp_19600 (h_step_hyp_42390 T) n' hn' α, fun j q => h_step_hyp_19600 (h_step_hyp_490 _ _) n' hn' α,
          fun b => h_step_hyp_19600 (h_step_hyp_13238 b) n' hn' α⟩
      have hlead := leading X.K (Fin n → Fin k) X.z r m v (fun j q => C (κ j) q)
        (prodDef_116 t k T)⁻¹ (fun b => power_2 t b) y hmem polynomial_rings_le_of_mvpoly_poly_lem_152
      simp only [polynomial_rings_eq_lem_148, h_eq_hyp_9432.2] at hlead
      simp only [Matrix.map_apply]
      rw [hlead, mul_inv_cancel_left₀ h_step_hyp_9422]
    have matrix_linear_eq_lem_5150 : θ = ∑ κ : Fin m → Fin r, (∏ j, s (I j) (κ j)) * (X.z.val (prodDef_116 t k T) *
        ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (fun j => ∑ q, C (κ j) q • v q) (mvpolyPolyDef_610 t k T b))) := by
      rw [hθ, core_arithmetic_eq_lem_4516]
      refine (Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Order.prod_prop_of_matrix_sum_lem s (C.map X.z.val)
        (fun α => ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ α) (power_2 t b))) I).trans ?_
      exact Finset.sum_congr rfl fun κ _ => congrArg ((∏ j, s (I j) (κ j)) * ·) (h_eq_hyp_322 κ)
    have h_le_hyp_15230 : ∀ b, padicNormAbsPrimeDef w (X.z.val (mvpolyPolyDef_610 t k T b)) ≤ 1 := by
      intro b
      rw [(prod_mem_lem_50 X.z X.isLocal t htA h_ne_zero_hyp_1096 k T b).2, ← h_step_hyp_14294, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (norm_iff_lem w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, map_inv₀, h_step_hyp_14294]
        exact pow_le_one₀ (inv_nonneg.2 (matrix_linear_eq_lem_414 _ _)) (inv_le_one_of_one_le₀ ((h_step_hyp_1460 j).1 hj).le)
      · rw [map_pow, h_step_hyp_14294]
        exact pow_le_one₀ (matrix_linear_eq_lem_414 _ _) (not_lt.1 fun h1 => hj ((h_step_hyp_1460 j).2 h1))
    have hG : norm_iff_lem w (X.z.val (prodDef_116 t k T)) =
        ∏ j, max 1 (padicNormAbsPrimeDef w (X.z.val (t j))) ^ k := by
      rw [h_eq_hyp_2804.2, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, h_step_hyp_14294, max_eq_right ((h_step_hyp_1460 j).1 hj).le]
      · rw [map_one, max_eq_left (not_lt.1 fun h1 => hj ((h_step_hyp_1460 j).2 h1)), one_pow]
    have h_le_hyp_9018 : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        norm_iff_lem w (X.z.val (abs_sum_exists_of_deg_lem (fun j => ∑ q, C (κ j) q • v q) (mvpolyPolyDef_610 t k T b))) ≤
          X.IsMatrixDetPrimeMemPred E Φ' v w ^ 2 ^ m / X.IsMatrixDetPrimeMemPred E Φ v w ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), h_step_hyp_14294]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (h_le_hyp_15230 b) κ
    have hP : ∀ (κ : Fin m → Fin r) j, norm_iff_lem w (s (I j) (κ j)) ≤ MatrixLinearNs768.bound (-Λ) w :=
      fun κ j => by
        rw [hsq, h_step_hyp_14294]
        exact h_coeff_eq_hyp_48 w (f (κ j)) (hf _).1 (hf _).2 (I j)
    have hY : ∀ b, norm_iff_lem w (y b) ≤ MatrixLinearNs768.bound (k * J) w := fun b => by
      rw [h_step_hyp_14294]
      exact hy w b
    have hb := Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Order.card_sum_prod_le_lem (norm_iff_lem w) (fun κ j => s (I j) (κ j))
      (X.z.val (prodDef_116 t k T)) y
      (fun κ b => X.z.val (abs_sum_exists_of_deg_lem (fun j => ∑ q, C (κ j) q • v q) (mvpolyPolyDef_610 t k T b)))
      _ _ _ (exp_prime_lt_lem _ w).le (exp_prime_lt_lem _ w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY h_le_hyp_9018
    rw [hG] at hb
    have hV0 : X.IsMatrixDetPrimeMemPred E Φ v w ^ 2 ^ m ≠ 0 := (pow_pos hV₁ _).ne'
    show padicNormAbsPrimeDef w θ * X.IsMatrixDetPrimeMemPred E Φ v w ^ 2 ^ m ≤
      matrixLinearDef_886 (norm_iff_lem w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        MatrixLinearNs768.bound (k * J - m * Λ) w ^ 1 *
          (X.IsMatrixDetPrimeMemPred E Φ' v w ^ 2 ^ m * ∏ j, max 1 (padicNormAbsPrimeDef w (X.z.val (t j))) ^ k)
    rw [← h_step_hyp_14294, matrix_linear_eq_lem_5150, ← abelian_heights_eq_of_prime_lem_42]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = _ := by
        field_simp
  have h_log_supp_eq_hyp_2 : (Function.support fun w => Real.log (matrix_linear_iff_lem_906 w)).Finite := h_supp_eq_hyp_34.subset fun w hw => by
    simp only [Function.mem_support, matrix_linear_iff_lem_906, Real.log_pow] at hw ⊢
    exact fun h0 => hw (by rw [h0, mul_zero])
  have h_step_hyp_14410 := fun j => log_supp_sum_le_lem_2 card_le_lem_860 (h_ne_zero_hyp_1096 j)
  have h_eq_hyp_9734 : (fun w => Real.log (h_prime_hyp_8 w)) = fun w =>
      ((2 ^ m : ℕ) : ℝ) * Real.log (X.IsMatrixDetPrimeMemPred E Φ' v w) +
        (k : ℝ) * ∑ j, Real.log (max 1 (padicNormAbsPrimeDef w (X.z.val (t j)))) := by
    funext w
    simp only [h_prime_hyp_8]
    rw [Real.log_mul (pow_ne_zero _ (hv' w).1.ne') (hM w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  obtain ⟨h_step_hyp_5436, h_step_hyp_26388⟩ := Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Order.supp_sum_eq_lem_2 _ _ (((2 ^ m : ℕ) : ℝ))
    (k : ℝ) h_prod_hyp_16 fun j => (h_step_hyp_14410 j).1
  rw [← h_eq_hyp_9734] at h_step_hyp_5436 h_step_hyp_26388
  have h_sum_hyp_348 : ∑ᶠ w, Real.log (matrix_linear_iff_lem_906 w) = ((2 ^ m : ℕ) : ℝ) * X.convex_measure_eq_lem_7024 E Φ v := by
    simp only [matrix_linear_iff_lem_906, Real.log_pow]
    rw [ComplexAnalyticNs64.convex_measure_eq_lem_7024, mul_finsum]
  have key := core_arithmetic_eq_lem_12572 card_le_lem_860 matrix_linear_iff_lem_906 h_prime_hyp_8 _ _ 1 θ h_ne_zero_hyp_2022 h_log_supp_eq_hyp_2 h_step_hyp_5436 hloc
  rw [h_sum_hyp_348, h_step_hyp_26388] at key
  have h_log_sum_hyp_2 : ∑ j, ∑ᶠ w, Real.log (max 1 (padicNormAbsPrimeDef w (X.z.val (t j)))) ≤ n * (η * J) := by
    calc _ ≤ ∑ _j : Fin n, η * J := Finset.sum_le_sum fun j _ => (h_step_hyp_14410 j).2.trans (h_step_hyp_29848 (i j))
      _ = n * (η * J) := by simp
  have hN : ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) ≤ G' g := by
    have h1 : r ^ m * k ^ n ≤ G' g :=
      (h_step_hyp_55074.tensor_liouville_le_lem_8 (i := 1) (h_step_hyp_55074.artin_galois_le_of_nat_deg_lem (i := 0) (by simp; omega) (by simp; omega))
        (h_step_hyp_55074.artin_galois_le_of_nat_deg_lem (i := 0) (by simp; omega) (by simp; omega))).trans (h_step_hyp_24042 2 (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * (1 + n * η) * J = k * J + k * (n * (η * J)) := by ring
  have h_step_hyp_19796 : ∑ᶠ w, Real.log (X.IsMatrixDetPrimeMemPred E Φ' v w) = X.convex_measure_eq_lem_7024 E Φ' v := rfl
  rw [h_step_hyp_19796] at key
  rw [e1, mul_sub]
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left h_log_sum_hyp_2 hk]

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
