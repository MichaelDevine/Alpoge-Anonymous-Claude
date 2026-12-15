module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
import Proofs.MatrixLinear.MatrixLinearAlgebraNs2AlgebraMatrixLinearEq
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem WittSubspaceNs188)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearAlgebraNs2 (matrix_linear_prop_of_matrix_det_lem_30 matrix_linear_prop_of_matrix_det_lem_72 matrix_linear_eq_of_submodule_lem_120
  sum_eq_lem_2106 IsMatrixLinearExistsPred114 matrixLinearDef_542 matrix_linear_eq_lem_4798 matrix_linear_eq_zero_lem_484
  matrix_linear_eq_lem_5896 matrix_linear_eq_lem_13532)
open Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714 (artin_galois_eq_zero_lem_6 tensor_liouville_eq_zero_lem_2 artin_galois_mem_lem_22 artin_galois_mem_lem_24 artin_galois_mem_lem_14 sum_mem_lem_4 polynomial_rings_mem_lem_6
  det_mem_of_matrix_lem_30)

section ConvexMeasureNs2232

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

variable {G : ℕ → ℕ}

private theorem matrix_linear_prop_lem_828 (core_arithmetic_eq_lem_13166 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (E : ArtinGaloisNs758) {i h : ℕ} {a b : E.K}
    (ha : AlgOfSize (G^[i] h) E.y a) (hb : AlgOfSize (G^[i] h) E.y b) :
    AlgOfSize (G^[i + 1] h) E.y (a + b) ∧ AlgOfSize (G^[i + 1] h) E.y (a * b) ∧
      AlgOfSize (G^[i + 1] h) E.y (-a) ∧ AlgOfSize (G^[i + 1] h) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4, -⟩ := core_arithmetic_eq_lem_13166 E _ a b ha hb
  exact ⟨h1, h2, h3, h4⟩

private theorem artin_galois_prop_lem_166 (hG : CoreArithmeticNs3170 G) {τ K : Type} [CommRing K] {y : τ → K} {x : K} {i j h : ℕ}
    (hij : i ≤ j) (hx : AlgOfSize (G^[i] h) y x) : AlgOfSize (G^[j] h) y x :=
  artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 hij le_rfl) hx

private theorem matrix_linear_prop_lem_736 (hG : CoreArithmeticNs3170 G) (core_arithmetic_eq_lem_13166 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (E : ArtinGaloisNs758) (h : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ 1) : AlgOfSize (G^[2] h) E.y (m : E.K) := by
  have h0 : AlgOfSize (G^[1] h) E.y (0 : E.K) :=
    matrix_linear_le_lem_1434 E.y ((Nat.le_add_left 1 h).trans (hG.artin_galois_le_lem_3310 1 h))
  have := (core_arithmetic_eq_lem_13166 E (G^[1] h) 0 0 h0 h0).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  rwa [← Function.iterate_succ_apply' G 1 h] at this

private theorem card_sum_mem_lem_58 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (E : ArtinGaloisNs758) {n h : ℕ} (hn : n ≤ h)
    (a : Fin n → E.K) (ha : ∀ i, AlgOfSize h E.y (a i)) : AlgOfSize (G^[5] h) E.y (∑ i, a i) := by
  classical
  have ha' : ∀ i, AlgOfSize (G^[2] h) E.y (a i) := fun i =>
    artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 2 h) (ha i)
  have h1 : AlgOfSize (G^[2] h) E.y (1 : E.K) := by
    simpa using matrix_linear_prop_lem_736 hG witt_subspace_eq_of_mvpoly_poly_lem_350.1 E h 1 (by norm_num)
  have hm1 : AlgOfSize (G^[2] h) E.y (-1 : E.K) := by
    simpa using matrix_linear_prop_lem_736 hG witt_subspace_eq_of_mvpoly_poly_lem_350.1 E h (-1) (by norm_num)
  set M : Matrix (Fin n) (Fin n) E.K :=
    1 + Matrix.replicateCol Unit (fun _ => (1 : E.K)) * Matrix.replicateRow Unit a with h_step_hyp_22732
  have hM : ∀ i j, AlgOfSize (G^[3] h) E.y (M i j) := by
    intro i j
    have e : M i j = (if i = j then 1 else 0) + a j := by
      simp [h_step_hyp_22732, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol,
        Matrix.replicateRow]
    rw [e]
    split_ifs
    · exact (matrix_linear_prop_lem_828 witt_subspace_eq_of_mvpoly_poly_lem_350.1 E h1 (ha' j)).1
    · rw [zero_add]; exact artin_galois_prop_lem_166 hG (by norm_num) (ha' j)
  have diff_det_eq_of_matrix_lem_6 : AlgOfSize (G^[4] h) E.y M.det := by
    have := (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G^[3] h) (Fin n)).2 M (by simpa using hn.trans (hG.core_arithmetic_le_lem_262 3 h)) hM
    rwa [← Function.iterate_succ_apply' G 3 h] at this
  have zmodDef_48 : M.det = 1 + ∑ i, a i := by
    rw [h_step_hyp_22732, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  have hs : ∑ i, a i = M.det + -1 := by rw [zmodDef_48]; ring
  rw [hs]
  exact (matrix_linear_prop_lem_828 witt_subspace_eq_of_mvpoly_poly_lem_350.1 E diff_det_eq_of_matrix_lem_6 (artin_galois_prop_lem_166 hG (by norm_num) hm1)).1

end ConvexMeasureNs2232

section WittSubspaceNs1084
variable {G : ℕ → ℕ}

private abbrev artinGaloisDef_576 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem log_height_le_lem_88 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem polynomial_rings_le_lem_1326 (X : ComplexAnalyticNs64) {g g' : ℕ} (h : g ≤ g') (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => artin_galois_prop_lem_3028 h (hX.size.1 j),
    fun l => artin_galois_prop_lem_3028 h (hX.size.2.1 l), fun i => artin_galois_prop_lem_3028 h (hX.size.2.2 i)⟩

private theorem matrix_linear_prop_lem_1478 (X : ComplexAnalyticNs64) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.SchemesCurvesNs180 g e J) : X.SchemesCurvesNs180 g' e' J := by
  obtain ⟨hs, ⟨hw, hT⟩, ⟨matrix_eq_zero_lem_168, hc⟩, hgen⟩ := hX
  have h_lt_hyp_1466 : 0 ≤ J := (Nat.cast_nonneg _).trans matrix_eq_zero_lem_168
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) h_lt_hyp_1466
  have hee : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨polynomial_rings_le_lem_1326 X hg hs, ⟨fun l => (hw l).trans hgg, fun i => (hT i).trans hgg⟩,
    ⟨hee.trans matrix_eq_zero_lem_168, fun k => (mul_le_mul_of_nonneg_right hee (log_height_le_lem_88 _)).trans (hc k)⟩,
    fun f hf => hgen f (artin_galois_prop_lem_3028 he hf)⟩

private theorem matrix_linear_eq_of_inj_lem_26 (X : ComplexAnalyticNs64) {g : ℕ} {κ κ' : Type} {v : κ → Derivation ℚ X.K X.K}
    (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) {e : κ' → κ} (he : Function.Injective e) : X.MatrixLinearNs220 g (fun x => v (e x)) :=
  ⟨fun a => core_arithmetic_eq_lem_15176.1 (e a), core_arithmetic_eq_lem_15176.2.1.comp e he, fun a i => core_arithmetic_eq_lem_15176.2.2 (e a) i⟩

private theorem matrix_linear_prop_lem_2492 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (X : ComplexAnalyticNs64) {g n : ℕ}
    (hX : X.PolynomialRingsNs10 g) (hn : n ≤ g) (D : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, AlgOfSize g X.y (f i))
    (hγ : ∀ i, AlgOfSize g X.y (γ i)) (hD : ∀ i, AlgOfSize (G g) X.y (D (f i))) :
    AlgOfSize (G^[8] g) X.y (sumDef_378 f γ D) := by
  have h_abs_hyp_36 : ∀ i, AlgOfSize (G^[3] g) X.y (γ i * (D (f i) / f i)) := by
    intro i
    have hinv := (matrix_linear_prop_lem_828 (i := 0) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) (hf i) (hf i)).2.2.2
    have hq := (matrix_linear_prop_lem_828 (i := 1) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) (hD i) hinv).2.1
    rw [div_eq_mul_inv]
    exact (matrix_linear_prop_lem_828 (i := 2) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) (artin_galois_prop_lem_166 hG (i := 0) (by norm_num) (hγ i)) hq).2.1
  have := card_sum_mem_lem_58 hG witt_subspace_eq_of_mvpoly_poly_lem_350 (artinGaloisDef_576 X hX) (hn.trans (hG.core_arithmetic_le_lem_262 3 g)) _ h_abs_hyp_36
  rwa [← Function.iterate_add_apply] at this

private theorem matrix_linear_prop_lem_130 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (X : ComplexAnalyticNs64) {g n : ℕ}
    (hX : X.PolynomialRingsNs10 g) (hn : n ≤ g) (x y : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, AlgOfSize g X.y (f i))
    (hx : ∀ i, AlgOfSize (G g) X.y (x (f i)) ∧ AlgOfSize (G g) X.y (x (γ i)))
    (hy : ∀ i, AlgOfSize (G g) X.y (y (f i)) ∧ AlgOfSize (G g) X.y (y (γ i))) :
    AlgOfSize (G^[10] g) X.y (submoduleSumDef_2 f γ x y) := by
  have h_abs_hyp_36 : ∀ i,
      AlgOfSize (G^[5] g) X.y (y (γ i) * (x (f i) / f i) - x (γ i) * (y (f i) / f i)) := by
    intro i
    have hinv := (matrix_linear_prop_lem_828 (i := 0) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) (hf i) (hf i)).2.2.2
    have h_ideal_hyp_46 := (matrix_linear_prop_lem_828 (i := 1) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) (hx i).1 hinv).2.1
    have h_step_hyp_36240 := (matrix_linear_prop_lem_828 (i := 1) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) (hy i).1 hinv).2.1
    have hp := (matrix_linear_prop_lem_828 (i := 2) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX)
      (artin_galois_prop_lem_166 hG (i := 1) (by norm_num) (hy i).2) h_ideal_hyp_46).2.1
    have hp' := (matrix_linear_prop_lem_828 (i := 2) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX)
      (artin_galois_prop_lem_166 hG (i := 1) (by norm_num) (hx i).2) h_step_hyp_36240).2.1
    have hn' := (matrix_linear_prop_lem_828 (i := 3) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) hp' hp').2.2.1
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
    exact (matrix_linear_prop_lem_828 (i := 4) witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) (artin_galois_prop_lem_166 hG (by norm_num) hp) hn').1
  have := card_sum_mem_lem_58 hG witt_subspace_eq_of_mvpoly_poly_lem_350 (artinGaloisDef_576 X hX) (hn.trans (hG.core_arithmetic_le_lem_262 5 g)) _ h_abs_hyp_36
  rwa [← Function.iterate_add_apply] at this

open Classical in
private def primeDef_82 (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : Φ → κ → ℚ :=
  fun f => if X.MatrixLinearNs2364 E w f then X.row v f else 0

private theorem matrix_linear_eq_of_prime_lem_22 (X : ComplexAnalyticNs64) {E : Finset Nat.Primes} {Φ : Finset X.K}
    {κ : Type} {v : κ → Derivation ℚ X.K X.K} {w : Option Nat.Primes} {f : X.K} (hf : f ∈ Φ)
    (h : X.MatrixLinearNs2364 E w f) (a : κ) : primeDef_82 X E Φ v w ⟨f, hf⟩ a = X.z.val (v a f / f) := by
  simp [primeDef_82, h, ComplexAnalyticNs64.row]

private theorem matrix_linear_eq_of_prime_lem_42 (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ κ' : Type}
    [Fintype κ'] [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (e : κ' → κ)
    (w : Option Nat.Primes) :
    X.IsMatrixDetPrimeMemPred E Φ (fun x => v (e x)) w =
      combinatorics_graph_le_lem_16 (norm_iff_lem w) (fun f => primeDef_82 X E Φ v w f ∘ e) := by
  unfold ComplexAnalyticNs64.IsMatrixDetPrimeMemPred
  congr 1
  funext f
  unfold primeDef_82
  split_ifs <;> rfl

private theorem sum_eq_lem_562 {K : Type} [Field K] (z : CoreArithmeticNs62 K ℚ) {n : ℕ}
    (a p q p' q' : Fin n → K) (ha : ∀ k, a k ∈ z.A) (hp : ∀ k, p k ∈ z.A) (hq : ∀ k, q k ∈ z.A)
    (hp' : ∀ k, p' k ∈ z.A)
    (hq' : ∀ k, q' k ∈ z.A) :
    z.val (∑ k, a k * (p k * q k - p' k * q' k)) =
      ∑ k, z.val (a k) * (z.val (p k) * z.val (q k) - z.val (p' k) * z.val (q' k)) := by
  have hm : ∀ k, p k * q k ∈ z.A := fun k => z.A.mul_mem (hp k) (hq k)
  have hm' : ∀ k, p' k * q' k ∈ z.A := fun k => z.A.mul_mem (hp' k) (hq' k)
  rw [sum_mem_lem_4 z _ _ fun k _ => z.A.mul_mem (ha k) (z.A.sub_mem (hm k) (hm' k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [artin_galois_mem_lem_24 z (ha k) (z.A.sub_mem (hm k) (hm' k)), artin_galois_mem_lem_14 z (hm k) (hm' k),
    artin_galois_mem_lem_24 z (hp k) (hq k), artin_galois_mem_lem_24 z (hp' k) (hq' k)]

end WittSubspaceNs1084

theorem matrix_linear_eq_lem_12722 : WittSubspaceNs1070 := by
  intro card_le_lem_860 val_fld_5104 bracket G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 values IsAbsProdExistsPred4 val_fld_2906 forms h_step_hyp_32452 X E Φ g n r c
    f₀ γ₀ b t Λ J h_le_hyp_4028 hΦ hb hn hsize matrix_linear_exists_lem_1318 hinv det_exists_lem_30 hlast h_integral_hyp_2 diff_det_eq_of_matrix_lem_6 hloc
  classical
  have hG : CoreArithmeticNs3170 G := hGG'.1
  obtain ⟨matrix_linear_eq_lem_8968, hnon, -⟩ := card_le_lem_860
  have log_height_finrank_log_le_lem_8 : X.PolynomialRingsNs10 g := h_le_hyp_4028.1
  have polynomial_rings_prop_lem_952 : ∀ k, k ≤ 98 → G (G^[k] g) ≤ G' g := fun k hk =>
    hGG'.le (i := k + 1) (by rw [Function.iterate_succ_apply']) (by omega)
  have mem : ∀ k, k ≤ 98 → ∀ x, AlgOfSize (G^[k] g) X.y x → x ∈ X.z.A := fun k hk x hx =>
    h_le_hyp_4028.2.2.2 x (artin_galois_prop_lem_3028 ((hG.core_arithmetic_le_lem_36 _).le.trans (polynomial_rings_prop_lem_952 k hk)) hx)
  have nz : ∀ k, k ≤ 98 → ∀ x, AlgOfSize (G^[k] g) X.y x → x ≠ 0 → X.z.val x ≠ 0 :=
    fun k hk x hx hx0 =>
      ((values X (G^[k] g) J).2 (matrix_linear_prop_lem_1478 X (hG.core_arithmetic_le_lem_262 k g) (polynomial_rings_prop_lem_952 k hk) h_le_hyp_4028) x hx).1 hx0
  have hR : X.SchemesCurvesNs180 g (G g) J := matrix_linear_prop_lem_1478 X le_rfl (polynomial_rings_prop_lem_952 0 (by norm_num)) h_le_hyp_4028
  have hD := IsAbsProdExistsPred4 X g _ b log_height_finrank_log_le_lem_8 hb
  have hcard : r + c + 1 ≤ g := by
    have h1 := hD.1
    have h2 := log_height_finrank_log_le_lem_8.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  have h_step_hyp_18548 : ∀ z x, AlgOfSize g X.y x → AlgOfSize (G g) X.y (b z x) := hD.2.1
  have h_mem_hyp_1774 : ∀ f ∈ Φ, AlgOfSize g X.y f := hΦ.1.2
  have hq : ∀ z f, f ∈ Φ → b z f / f ∈ X.z.A := fun z f hf =>
    (polynomial_rings_mem_lem_6 X.z X.isLocal (mem 1 (by norm_num) _ (h_step_hyp_18548 z f (h_mem_hyp_1774 f hf)))
      (mem 0 (by norm_num) _ (h_mem_hyp_1774 f hf)) (nz 0 (by norm_num) _ (h_mem_hyp_1774 f hf) (hΦ.2.1 f hf))).1
  have hb₁ : X.MatrixLinearNs220 g fun x : Fin r ⊕ Fin c => b (.inl x) := matrix_linear_eq_of_inj_lem_26 X hb Sum.inl_injective
  have hu : X.MatrixLinearNs220 g fun a : Fin r => b (.inl (.inl a)) :=
    matrix_linear_eq_of_inj_lem_26 X hb (Sum.inl_injective.comp Sum.inl_injective)
  have convexMeasureDef_164 := val_fld_2906 X E Φ g _ b J hR hΦ hb
  have V₁ := val_fld_2906 X E Φ g _ (fun x : Fin r ⊕ Fin c => b (.inl x)) J hR hΦ hb₁
  have V₀ := val_fld_2906 X E Φ g _ (fun a : Fin r => b (.inl (.inl a))) J hR hΦ hu
  set N₁ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
    Fintype.card (Fin n)) : ℕ) : ℝ) with hN₁
  set N₂ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
    Fintype.card (Fin n ⊕ Fin n)) : ℕ) : ℝ) with hN₂
  have hy₁ : t * X.z.val (sumDef_378 f₀ γ₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero matrix_linear_exists_lem_1318 (nz 8 (by norm_num) _ (matrix_linear_prop_lem_2492 hG witt_subspace_eq_of_mvpoly_poly_lem_350 X log_height_finrank_log_le_lem_8 hn _ f₀ γ₀
      (fun i => (hsize i).1) (fun i => (hsize i).2) fun i => h_step_hyp_18548 _ _ (hsize i).1) hlast)
  set M : Matrix (Fin c) (Fin c) X.K :=
    Matrix.of fun a a' => sumDef_378 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆ with h_step_hyp_22732
  have h_step_hyp_11548 : ∀ a a', AlgOfSize (G^[10] g) X.y (M a a') := by
    intro a a'
    rw [h_step_hyp_22732, Matrix.of_apply, bracket _ _ f₀ γ₀ _ _ (det_exists_lem_30 (.inr a)) (det_exists_lem_30 (.inr a'))]
    exact matrix_linear_prop_lem_130 hG witt_subspace_eq_of_mvpoly_poly_lem_350 X log_height_finrank_log_le_lem_8 hn _ _ f₀ γ₀ (fun i => (hsize i).1)
      (fun i => ⟨h_step_hyp_18548 _ _ (hsize i).1, h_step_hyp_18548 _ _ (hsize i).2⟩)
      (fun i => ⟨h_step_hyp_18548 _ _ (hsize i).1, h_step_hyp_18548 _ _ (hsize i).2⟩)
  have hMdet : AlgOfSize (G^[11] g) X.y M.det := by
    have := (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 (artinGaloisDef_576 X log_height_finrank_log_le_lem_8) (G^[10] g) (Fin c)).2 M
      (by simpa using (show c ≤ g by omega).trans (hG.core_arithmetic_le_lem_262 10 g)) h_step_hyp_11548
    rwa [← Function.iterate_succ_apply' G 10 g] at this
  have h_step_hyp_36680 : X.z.val M.det = (M.map X.z.val).det :=
    det_mem_of_matrix_lem_30 X.z M fun a a' => mem 10 (by norm_num) _ (h_step_hyp_11548 a a')
  have hy₂ : t ^ c * (M.map X.z.val).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) (h_step_hyp_36680 ▸ nz 11 (by norm_num) _ hMdet diff_det_eq_of_matrix_lem_6)
  have IsCompactNormExistsPred : ∀ w, ∃ f γ : Fin n → X.K, (∀ x, sumDef_378 f γ (b x) = sumDef_378 f₀ γ₀ (b x)) ∧
      (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
      (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k) ∧ γ k ∈ X.z.A) ∧ ∃ l, γ l ≠ 0 ∧ X.z.val (γ l) ≠ 0 ∧
        t * X.z.val (γ l) ≠ 0 ∧ norm_iff_lem w (t * X.z.val (γ l)) ≤ bound (-Λ) w ∧
        ∀ k, norm_iff_lem w (t * X.z.val (γ k)) ≤ norm_iff_lem w (t * X.z.val (γ l)) := by
    intro w
    obtain ⟨f, γ, h_le_hyp_8424, log_height_finrank_le_lem_62, h_eq_hyp_6708⟩ := hloc w
    obtain ⟨k₀, hk₀⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hlast
      rw [← h_le_hyp_8424]
      simp [sumDef_378, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => norm_iff_lem w (t * X.z.val (γ k)))
      ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, norm_iff_lem w (t * X.z.val (γ k)) ≤ norm_iff_lem w (t * X.z.val (γ l)) := fun k =>
      hl k (Finset.mem_univ _)
    have hρ : t * X.z.val (γ l) ≠ 0 := by
      intro h0
      have h := hle k₀
      rw [h0, map_zero] at h
      exact mul_ne_zero matrix_linear_exists_lem_1318 (nz 0 (by norm_num) _ (h_eq_hyp_6708 k₀).2.2.1 hk₀)
        ((norm_iff_lem w).eq_zero.1 (le_antisymm h ((norm_iff_lem w).nonneg _)))
    have h_ne_zero_hyp_1462 : γ l ≠ 0 := fun h0 => hρ (by rw [h0, artin_galois_eq_zero_lem_6, mul_zero])
    exact ⟨f, γ, h_le_hyp_8424, log_height_finrank_le_lem_62, fun k => ⟨(h_eq_hyp_6708 k).1, (h_eq_hyp_6708 k).2.1, mem 0 (by norm_num) _ (h_eq_hyp_6708 k).2.2.1⟩,
      l, h_ne_zero_hyp_1462, nz 0 (by norm_num) _ (h_eq_hyp_6708 l).2.2.1 h_ne_zero_hyp_1462, hρ, by rw [matrix_linear_eq_lem_8968]; exact (h_eq_hyp_6708 l).2.2.2, hle⟩
  have SumStruct4 : ∀ w, padicNormAbsPrimeDef w (t * X.z.val (sumDef_378 f₀ γ₀ (b (.inr ())))) *
      X.IsMatrixDetPrimeMemPred E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ≤
        matrixLinearDef_886 (norm_iff_lem w) N₁ * bound (-Λ) w ^ 1 * X.IsMatrixDetPrimeMemPred E Φ b w := by
    intro w
    obtain ⟨f, γ, h_le_hyp_8424, -, h_eq_hyp_6708, l, -, -, hρ, h_eq_hyp_7468, hle⟩ := IsCompactNormExistsPred w
    have hsum : ∀ z, ∑ k, t * X.z.val (γ k) * primeDef_82 X E Φ b w ⟨f k, (h_eq_hyp_6708 k).1⟩ z =
        t * X.z.val (sumDef_378 f₀ γ₀ (b z)) := by
      intro z
      rw [← h_le_hyp_8424 z, sumDef_378, sum_mem_lem_4 X.z _ _ fun k _ => X.z.A.mul_mem (h_eq_hyp_6708 k).2.2 (hq z _ (h_eq_hyp_6708 k).1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [matrix_linear_eq_of_prime_lem_22 X (h_eq_hyp_6708 k).1 (h_eq_hyp_6708 k).2.1,
        artin_galois_mem_lem_24 X.z (h_eq_hyp_6708 k).2.2 (hq z _ (h_eq_hyp_6708 k).1)]
      ring
    have h := matrix_linear_prop_of_matrix_det_lem_30 (norm_iff_lem w) N₁
      (fun A c' l' => forms Φ (Fin r ⊕ Fin c) Unit (Fin n) ℚ (norm_iff_lem w) A c' l')
      (primeDef_82 X E Φ b w) (fun k => t * X.z.val (γ k)) (fun k => ⟨f k, (h_eq_hyp_6708 k).1⟩) _ _
      (convexMeasureDef_164.1 w).1 hρ hle h_eq_hyp_7468 (fun a => (hsum (.inl a)).trans (by rw [det_exists_lem_30 a, artin_galois_eq_zero_lem_6, mul_zero]))
    rw [hsum (.inr ())] at h
    have e₁ : X.IsMatrixDetPrimeMemPred E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w =
        combinatorics_graph_le_lem_16 (norm_iff_lem w) (fun α => primeDef_82 X E Φ b w α ∘ Sum.inl) :=
      matrix_linear_eq_of_prime_lem_42 X E Φ b Sum.inl w
    rw [pow_one, ← matrix_linear_eq_lem_8968, e₁]
    exact h
  have h_step_hyp_19076 : ∀ w, padicNormAbsPrimeDef w (t ^ c * (M.map X.z.val).det) *
      X.IsMatrixDetPrimeMemPred E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2 ≤
        matrixLinearDef_886 (norm_iff_lem w) N₂ * bound (-Λ) w ^ c *
          X.IsMatrixDetPrimeMemPred E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2 := by
    intro w
    obtain ⟨f, γ, h_le_hyp_8424, log_height_finrank_le_lem_62, h_eq_hyp_6708, l, h_ne_zero_hyp_1462, h_step_hyp_914, hρ, h_eq_hyp_7468, hle⟩ := IsCompactNormExistsPred w
    have h_lt_hyp_184 : 0 < norm_iff_lem w (t * X.z.val (γ l)) := (norm_iff_lem w).pos hρ
    set R := primeDef_82 X E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w with h_eq_hyp_7114
    have h_step_hyp_55240 : ∀ k, γ k / γ l ∈ X.z.A ∧ X.z.val (γ k / γ l) = X.z.val (γ k) / X.z.val (γ l) :=
      fun k => polynomial_rings_mem_lem_6 X.z X.isLocal (h_eq_hyp_6708 k).2.2 (h_eq_hyp_6708 l).2.2 h_step_hyp_914
    have h_mem_hyp_4138 : ∀ k, 1 + γ k / γ l ∈ X.z.A ∧ X.z.val (1 + γ k / γ l) = 1 + X.z.val (γ k / γ l) :=
      fun k => ⟨X.z.A.add_mem X.z.A.one_mem (h_step_hyp_55240 k).1,
        by rw [artin_galois_mem_lem_22 X.z X.z.A.one_mem (h_step_hyp_55240 k).1, tensor_liouville_eq_zero_lem_2]⟩
    have norm_le_lem_26 : ∀ k, ¬ X.MatrixLinearNs2364 E w (γ k / γ l) → (∃ q, w = some q) ∧ 1 + γ k / γ l ∈ Φ ∧
        X.MatrixLinearNs2364 E w (1 + γ k / γ l) ∧ 1 + γ k / γ l ≠ 0 := by
      intro k hna
      simp only [ComplexAnalyticNs64.MatrixLinearNs2364, not_forall] at hna
      obtain ⟨q, hwq, -, hne1⟩ := hna
      subst hwq
      have e : t * X.z.val (γ k) = t * X.z.val (γ l) * X.z.val (γ k / γ l) := by
        rw [(h_step_hyp_55240 k).2]; field_simp
      have hg1 : norm_iff_lem (some q) (X.z.val (γ k / γ l)) ≤ 1 := by
        have h := hle k
        rw [e, map_mul] at h
        exact (mul_le_iff_le_one_right h_lt_hyp_184).1 h
      have hlt : norm_iff_lem (some q) (X.z.val (γ k / γ l)) < 1 :=
        lt_of_le_of_ne hg1 (by rw [matrix_linear_eq_lem_8968]; exact hne1)
      have h1 : norm_iff_lem (some q) (X.z.val (1 + γ k / γ l)) = 1 := by
        rw [(h_mem_hyp_4138 k).2]; exact matrix_linear_eq_lem_5896 (hnon q) hlt
      have h_step_hyp_11710 : 1 + γ k / γ l ≠ 0 := by
        intro h0; rw [h0, artin_galois_eq_zero_lem_6, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨q, rfl⟩, ((log_height_finrank_le_lem_62 k l).2.resolve_left h_step_hyp_11710), ?_, h_step_hyp_11710⟩
      intro q' hq' _
      cases hq'
      rw [← matrix_linear_eq_lem_8968]; exact h1
    obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
        if γ k / γ l = 0 then 0 else if X.MatrixLinearNs2364 E w (γ k / γ l) then 1 else 2 := ⟨_, rfl⟩
    have h_mem_hyp_3830 : ∀ k, (χ k = 0 ∧ γ k / γ l = 0) ∨
        (χ k = 1 ∧ γ k / γ l ≠ 0 ∧ X.MatrixLinearNs2364 E w (γ k / γ l)) ∨
        (χ k = 2 ∧ γ k / γ l ≠ 0 ∧ ¬ X.MatrixLinearNs2364 E w (γ k / γ l)) := by
      intro k; subst hχ
      by_cases h0 : γ k / γ l = 0
      · exact Or.inl ⟨by simp [h0], h0⟩
      · by_cases h1 : X.MatrixLinearNs2364 E w (γ k / γ l)
        · exact Or.inr (Or.inl ⟨by simp [h0, h1], h0, h1⟩)
        · exact Or.inr (Or.inr ⟨by simp [h0, h1], h0, h1⟩)
    have ex := fun k => matrix_linear_eq_zero_lem_484 f (fun k => γ k / γ l) χ k
    set e := IsMatrixLinearExistsPred114 (fun k => γ k / γ l) χ with h_step_hyp_48986
    set φ := matrixLinearDef_542 f (fun k => γ k / γ l) χ with h_step_hyp_7710
    have h0 : ∀ k, χ k = 0 → γ k / γ l = 0 := fun k h => by
      rcases h_mem_hyp_3830 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
    have h1 : ∀ k, χ k = 1 → γ k / γ l ≠ 0 := fun k h => by
      rcases h_mem_hyp_3830 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
      · exact absurd (h.symm.trans h') (by decide)
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
    have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + γ k / γ l ≠ 0 := fun k c0 c1 => by
      rcases h_mem_hyp_3830 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, -, hna⟩
      · exact absurd h' c0
      · exact absurd h' c1
      · exact (norm_le_lem_26 k hna).2.2.2
    have hφ' : ∀ k, φ k ∈ Φ ∧ X.MatrixLinearNs2364 E w (φ k) := by
      intro k
      rcases h_mem_hyp_3830 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).2]; exact ⟨(h_eq_hyp_6708 k).1, (h_eq_hyp_6708 k).2.1⟩
      · rw [((ex k).2.1 h).2]; exact ⟨(log_height_finrank_le_lem_62 k l).1.resolve_left hg, ha⟩
      · rw [((ex k).2.2 h).2]; exact ⟨(norm_le_lem_26 k hna).2.1, (norm_le_lem_26 k hna).2.2.1⟩
    have h_step_hyp_44916 : ∀ k, e k ∈ X.z.A := by
      intro k
      rcases h_mem_hyp_3830 k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [((ex k).1 h).1]; exact X.z.A.zero_mem
      · rw [((ex k).2.1 h).1]; exact (h_step_hyp_55240 k).1
      · rw [((ex k).2.2 h).1]; exact (h_mem_hyp_4138 k).1
    have h_le_hyp_12114 : ∀ k, γ l * e k ∈ X.z.A := fun k => X.z.A.mul_mem (h_eq_hyp_6708 l).2.2 (h_step_hyp_44916 k)
    have h_le_hyp_9172 : ∀ k, norm_iff_lem w (t * X.z.val (γ l * e k)) ≤ norm_iff_lem w (t * X.z.val (γ l)) := by
      intro k
      rcases h_mem_hyp_3830 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).1, mul_zero, artin_galois_eq_zero_lem_6, mul_zero, map_zero]; exact h_lt_hyp_184.le
      · rw [((ex k).2.1 h).1, mul_div_cancel₀ _ h_ne_zero_hyp_1462]; exact hle k
      · obtain ⟨⟨q, hq'⟩, -⟩ := norm_le_lem_26 k hna
        rw [((ex k).2.2 h).1, mul_add, mul_one, mul_div_cancel₀ _ h_ne_zero_hyp_1462,
          artin_galois_mem_lem_22 X.z (h_eq_hyp_6708 l).2.2 (h_eq_hyp_6708 k).2.2, mul_add]
        subst hq'
        exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
    have he : ∀ k (D : Derivation ℚ X.K X.K), D (γ k / γ l) = e k * (D (φ k) / φ k) := fun k D =>
      matrix_linear_eq_lem_4798 f (fun k => γ k / γ l) χ k (h0 k) (h1 k) (h2 k) D
    have hmem : ∀ x y : Fin r ⊕ Fin c,
        ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
      hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
    have h_step_hyp_55884 : ∀ x, sumDef_378 f γ (b (.inl x)) = 0 := fun x => (h_le_hyp_8424 _).trans (det_exists_lem_30 x)
    have h_poly_hyp_88 : ∀ k x, R ⟨f k, (h_eq_hyp_6708 k).1⟩ x = X.z.val (b (.inl x) (f k) / f k) := fun k x =>
      matrix_linear_eq_of_prime_lem_22 X (h_eq_hyp_6708 k).1 (h_eq_hyp_6708 k).2.1 x
    have h_step_hyp_31040 : ∀ k x, R ⟨φ k, (hφ' k).1⟩ x = X.z.val (b (.inl x) (φ k) / φ k) := fun k x =>
      matrix_linear_eq_of_prime_lem_22 X (hφ' k).1 (hφ' k).2 x
    have hB : ∀ x y : Fin r ⊕ Fin c,
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (h_eq_hyp_6708 k).1⟩ x * R ⟨φ k, (hφ' k).1⟩ y -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ x * R ⟨f k, (h_eq_hyp_6708 k).1⟩ y) =
        t * X.z.val (sumDef_378 f₀ γ₀ ⁅b (.inl x), b (.inl y)⁆) := by
      intro x y
      rw [← matrix_linear_eq_of_submodule_lem_120 h_le_hyp_8424 (hmem x y),
        sum_eq_lem_2106 bracket f γ e φ h_ne_zero_hyp_1462 he _ _ (h_step_hyp_55884 x) (h_step_hyp_55884 y),
        sum_eq_lem_562 X.z _ _ _ _ _ h_le_hyp_12114 (fun k => hq _ _ (h_eq_hyp_6708 k).1) (fun k => hq _ _ (hφ' k).1)
          (fun k => hq _ _ (hφ' k).1) (fun k => hq _ _ (h_eq_hyp_6708 k).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h_poly_hyp_88, h_poly_hyp_88, h_step_hyp_31040, h_step_hyp_31040]
      ring
    have h := matrix_linear_prop_of_matrix_det_lem_72 (norm_iff_lem w) N₂
      (fun A c' l' r' => h_step_hyp_32452 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n) ℚ (norm_iff_lem w) A c' l' r')
      R (fun k => t * X.z.val (γ l * e k)) (fun k => ⟨f k, (h_eq_hyp_6708 k).1⟩) (fun k => ⟨φ k, (hφ' k).1⟩)
      _ _ (V₁.1 w).1 hρ h_le_hyp_9172 h_eq_hyp_7468
      (fun a x => ⟨(hB (.inl a) x).trans (by rw [h_integral_hyp_2 a x, artin_galois_eq_zero_lem_6, mul_zero]),
        (hB x (.inl a)).trans
          (by rw [← lie_skew, matrix_linear_eq_lem_13532, h_integral_hyp_2 a x, neg_zero, artin_galois_eq_zero_lem_6, mul_zero])⟩)
    have h_eq_hyp_8270 : (Matrix.of fun a a' : Fin c =>
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (h_eq_hyp_6708 k).1⟩ (.inr a) * R ⟨φ k, (hφ' k).1⟩ (.inr a') -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ (.inr a) * R ⟨f k, (h_eq_hyp_6708 k).1⟩ (.inr a'))) =
        t • M.map X.z.val := by
      ext a a'
      rw [Matrix.of_apply, hB (.inr a) (.inr a')]
      rfl
    rw [h_eq_hyp_8270, Matrix.det_smul, Fintype.card_fin] at h
    have e₀ : X.IsMatrixDetPrimeMemPred E Φ (fun a : Fin r => b (.inl (.inl a))) w =
        combinatorics_graph_le_lem_16 (norm_iff_lem w) (fun α => R α ∘ Sum.inl) :=
      matrix_linear_eq_of_prime_lem_42 X E Φ (fun x => b (.inl x)) Sum.inl w
    rw [← matrix_linear_eq_lem_8968, e₀]
    exact h
  have lin := val_fld_5104 (fun w => X.IsMatrixDetPrimeMemPred E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w)
    (fun w => X.IsMatrixDetPrimeMemPred E Φ b w) (-Λ) N₁ 1 _ hy₁ V₁.2.1 convexMeasureDef_164.2.1
    fun w => ⟨(V₁.1 w).1, (convexMeasureDef_164.1 w).1, SumStruct4 w⟩
  have matrix_linear_eq_lem_10708 := val_fld_5104 (fun w => X.IsMatrixDetPrimeMemPred E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2)
    (fun w => X.IsMatrixDetPrimeMemPred E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2) (-Λ) N₂ c _ hy₂
    (V₀.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    (V₁.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    fun w => ⟨pow_pos (V₀.1 w).1 2, pow_pos (V₁.1 w).1 2, h_step_hyp_19076 w⟩
  simp only [Real.log_pow] at matrix_linear_eq_lem_10708
  rw [← mul_finsum, ← mul_finsum] at matrix_linear_eq_lem_10708
  have h4 : 4 * g ≤ G^[2] g := by
    have h1 : g + g ≤ G^[1] g := hG.log_le_lem_14 (i := 0) le_rfl le_rfl
    have h2 : g + g + (g + g) ≤ G^[2] g := hG.log_le_lem_14 (i := 1) h1 h1
    omega
  have h_cont_hyp_42 : Fintype.card Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hN : 2 * N₁ + N₂ ≤ G' g := by
    have a₁ : G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
        Fintype.card (Fin n)) ≤ G^[3] g := hG.abelian_heights_le_lem_2 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    have a₂ : G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
        Fintype.card (Fin n ⊕ Fin n)) ≤ G^[3] g := hG.abelian_heights_le_lem_2 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have s₁ := hG.log_le_lem_14 a₁ a₁
    have s₂ := hG.log_le_lem_14 (i := 4) s₁ (hG.up a₂ (by norm_num))
    have := hGG'.le s₂ (by norm_num)
    rw [hN₁, hN₂]
    exact_mod_cast (show 2 * _ + _ ≤ G' g by omega)
  unfold ComplexAnalyticNs64.convex_measure_eq_lem_7024
  push_cast at lin matrix_linear_eq_lem_10708
  linarith

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
