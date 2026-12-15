module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.MatrixLinear.CoreArithmeticNs524AlgebraMatrix186
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.Variants.PolynomialRingsNs966
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem WittSubspaceNs188)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.CoreArithmeticNs524 (matrixDef_186 det_sum_exists_lem deriv_eq_of_mvpoly_poly_lem_28 det_eq_lem_372 matrix_linear_le_lem_1700 matrix_linear_eq_of_prime_lem_60)

variable {G : ℕ → ℕ}

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨H, hH, ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩, h3⟩

private theorem log_height_le_lem_50 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g n : ℕ} (hgn : g ≤ n) (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 n :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans hgn,
    ⟨fun j => artin_galois_prop_lem_3028 hgn (hX.size.1 j), fun l => artin_galois_prop_lem_3028 hgn (hX.size.2.1 l),
      fun i => artin_galois_prop_lem_3028 hgn (hX.size.2.2 i)⟩⟩

private theorem combinatorics_graph_prop_lem_842 {X : ComplexAnalyticNs64} {g n r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hgn : g ≤ n)
    (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) : X.MatrixLinearNs220 n v :=
  ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun a i => artin_galois_prop_lem_3028 hgn (core_arithmetic_eq_lem_15176.2.2 a i)⟩

private theorem matrix_linear_prop_lem_1478 {X : ComplexAnalyticNs64} {g n e e' : ℕ} {J : ℝ} (hgn : g ≤ n) (he : e' ≤ e)
    (hX : X.SchemesCurvesNs180 g e J) : X.SchemesCurvesNs180 n e' J := by
  obtain ⟨hS, hT, h_step_hyp_18126, h_step_hyp_20206⟩ := hX
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_step_hyp_18126.1
  have h_eq_hyp_3922 : (g : ℝ) ≤ n := Nat.cast_le.2 hgn
  have matrix_linear_eq_zero_lem_1192 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  refine ⟨polynomial_rings_le_lem_1326 hgn hS, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_eq_hyp_3922 matrix_eq_zero_lem_168),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_eq_hyp_3922 matrix_eq_zero_lem_168)⟩,
    ⟨matrix_linear_eq_zero_lem_1192.trans h_step_hyp_18126.1, fun k => le_trans (mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 (log_height_le_lem_50 _)) (h_step_hyp_18126.2 k)⟩,
    fun f hf => h_step_hyp_20206 f (artin_galois_prop_lem_3028 he hf)⟩

private def artinGaloisDef_576 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) : ArtinGaloisNs758 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.indep }

private theorem combinatorics_graph_prop_lem_1058 (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hD : IsSumExistsPred128 G) {X : ComplexAnalyticNs64} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.PolynomialRingsNs10 g) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) (hgn : g ≤ n) {h : X.K}
    (hh : AlgOfSize n X.y h) (a : Fin r) : AlgOfSize (G^[2] n) X.y (v a h / h) := by
  have h_le_hyp_13642 := polynomial_rings_le_lem_1326 hgn hX
  have h1 : AlgOfSize (G n) X.y (v a h) := (hD X n (Fin r) v h_le_hyp_13642 (combinatorics_graph_prop_lem_842 hgn core_arithmetic_eq_lem_15176)).2.1 a h hh
  have h2 : AlgOfSize (G n) X.y h⁻¹ := (hS.1 (artinGaloisDef_576 X h_le_hyp_13642) n h h hh hh).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 (artinGaloisDef_576 X h_le_hyp_13642) (G n) _ _ h1 h2).2.1

private theorem combinatorics_graph_prop_lem_1498 (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hD : IsSumExistsPred128 G) {X : ComplexAnalyticNs64} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.PolynomialRingsNs10 g) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, AlgOfSize n X.y (f k)) : AlgOfSize (G^[3] n) X.y (abelianHeightsDef_608 v f) := by
  have h_le_hyp_13642 := polynomial_rings_le_lem_1326 hgn hX
  have hr : r ≤ X.s := by simpa using (hD X g (Fin r) v hX core_arithmetic_eq_lem_15176).1
  have hs : X.s ≤ g := by have := hX.card_le; omega
  have norm_le_lem_480 : Fintype.card (Fin r) ≤ G^[2] n := by
    rw [Fintype.card_fin]; exact (hr.trans hs).trans (hgn.trans (hG.core_arithmetic_le_lem_262 2 n))
  exact (hS.2.1 (artinGaloisDef_576 X h_le_hyp_13642) (G^[2] n) (Fin r)).2 _ norm_le_lem_480 fun a k => combinatorics_graph_prop_lem_1058 hS hD hX core_arithmetic_eq_lem_15176 hgn (hf k) a

private theorem combinatorics_graph_eq_zero_lem_12 {X : ComplexAnalyticNs64} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (core_arithmetic_eq_lem_15176 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (f : Fin r → X.K) (b : Fin r) : ∀ x ∈ X.κ, det_sum_exists_lem v f b x = 0 := by
  intro x hx
  rw [deriv_eq_of_mvpoly_poly_lem_28]
  simp [core_arithmetic_eq_lem_15176 _ x hx]

private theorem combinatorics_graph_prop_lem_264 (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hD : IsSumExistsPred128 G) {X : ComplexAnalyticNs64} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.PolynomialRingsNs10 g) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, AlgOfSize n X.y (f k)) (core_arithmetic_eq_zero_lem_46 : abelianHeightsDef_608 v f ≠ 0) (b : Fin r) {h : X.K} (infPlaceFinPlaceDiscrDef : h ≠ 0)
    (hh : AlgOfSize n X.y h) : AlgOfSize (G^[5] n) X.y (det_sum_exists_lem v f b h) := by
  have h_le_hyp_13642 := polynomial_rings_le_lem_1326 hgn hX
  have coreArithmeticDef_2274 : det_sum_exists_lem v f b h * abelianHeightsDef_608 v f = h * abelianHeightsDef_608 v (Function.update f b h) := det_eq_lem_372 v f core_arithmetic_eq_zero_lem_46 b infPlaceFinPlaceDiscrDef
  have heq : det_sum_exists_lem v f b h = h * abelianHeightsDef_608 v (Function.update f b h) * (abelianHeightsDef_608 v f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ core_arithmetic_eq_zero_lem_46]; exact coreArithmeticDef_2274
  have h1 := combinatorics_graph_prop_lem_1498 hG hS hD hX core_arithmetic_eq_lem_15176 hgn (f := Function.update f b h) (fun k => by
    by_cases hk : k = b
    · subst hk; simpa using hh
    · simpa [Function.update_apply, hk] using hf k)
  have h2 := combinatorics_graph_prop_lem_1498 hG hS hD hX core_arithmetic_eq_lem_15176 hgn hf
  have h3 : AlgOfSize (G^[3] n) X.y h := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 3 n) hh
  have h4 : AlgOfSize (G^[4] n) X.y (h * abelianHeightsDef_608 v (Function.update f b h)) :=
    (hS.1 (artinGaloisDef_576 X h_le_hyp_13642) _ _ _ h3 h1).2.1
  have h5 : AlgOfSize (G^[4] n) X.y (abelianHeightsDef_608 v f)⁻¹ := (hS.1 (artinGaloisDef_576 X h_le_hyp_13642) _ _ _ h2 h2).2.2.2.1
  rw [heq]
  exact (hS.1 (artinGaloisDef_576 X h_le_hyp_13642) _ _ _ h4 h5).2.1

private theorem core_arithmetic_le_lem_2830 (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hD : IsSumExistsPred128 G) (hW : IsMatrixLinearEqZeroPred20 G)
    {X : ComplexAnalyticNs64} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.PolynomialRingsNs10 g) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v)
    (hT : ∀ i, X.T i ≠ 0) {f : Fin r → X.K} (hf : ∀ k, AlgOfSize g X.y (f k)) (core_arithmetic_eq_zero_lem_46 : abelianHeightsDef_608 v f ≠ 0) {j : ℕ}
    (hj : j ≤ g) (a : Fin j → Fin r) {x : X.K} (hx : AlgOfSize g X.y x) :
    AlgOfSize (G^[6] g) X.y (abs_sum_exists_of_deg_lem (det_sum_exists_lem v f ∘ a) x) := by
  have h5 : g ≤ G^[5] g := hG.core_arithmetic_le_lem_262 5 g
  exact hW X (G^[5] g) j (det_sum_exists_lem v f ∘ a) x (polynomial_rings_le_lem_1326 h5 hX) (hj.trans h5)
    (fun l => ⟨combinatorics_graph_eq_zero_lem_12 core_arithmetic_eq_lem_15176.1 f (a l),
      fun i => combinatorics_graph_prop_lem_264 hG hS hD hX core_arithmetic_eq_lem_15176 le_rfl hf core_arithmetic_eq_zero_lem_46 (a l) (hT i) (hX.size.2.2 i)⟩)
    (artin_galois_prop_lem_3028 h5 hx)

private theorem padic_norm_prime_abs_eq_lem (card_le_lem_860 : WittSubspaceNs188) (w : Option Nat.Primes) (x y : ℚ) :
    padicNormAbsPrimeDef w (x * y) = padicNormAbsPrimeDef w x * padicNormAbsPrimeDef w y := by
  rw [← card_le_lem_860.1, map_mul, card_le_lem_860.1, card_le_lem_860.1]

private theorem prime_ne_zero_lem_26 (card_le_lem_860 : WittSubspaceNs188) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ padicNormAbsPrimeDef w x := by
  rw [← card_le_lem_860.1]; exact (norm_iff_lem w).nonneg x

private theorem combinatorics_graph_le_of_prime_lem_40 (X : ComplexAnalyticNs64) (card_le_lem_860 : WittSubspaceNs188) (E : Finset Nat.Primes) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (h_eq_hyp_322 : ∀ h ∈ Φ', X.MatrixLinearNs2364 E w h → padicNormAbsPrimeDef w (X.z.val (D h)) * V ≤ padicNormAbsPrimeDef w (X.z.val h) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (hyA : y ∈ X.z.A) (hDA : y ≠ 0 → D (1 + y⁻¹) ∈ X.z.A) :
    padicNormAbsPrimeDef w (X.z.val (D y)) * V ≤ max 1 (padicNormAbsPrimeDef w (X.z.val y)) ^ 2 * V' := by
  have hab : ∀ x, padicNormAbsPrimeDef w x = norm_iff_lem w x := fun x => (card_le_lem_860.1 w x).symm
  simp only [hab] at h_eq_hyp_322 ⊢
  obtain ⟨t, htv⟩ : ∃ t, X.z.val y = t := ⟨_, rfl⟩
  rw [htv]
  have hM : 1 ≤ max 1 (norm_iff_lem w t) := le_max_left _ _
  have h_step_hyp_15548 : norm_iff_lem w t ≤ max 1 (norm_iff_lem w t) := le_max_right _ _
  have hM2 : max 1 (norm_iff_lem w t) ≤ max 1 (norm_iff_lem w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, map_zero, CoreArithmeticNs1714.artin_galois_eq_zero_lem_6, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_step_hyp_35642, h2Φ⟩ := hmem hy
  have h_eq_hyp_5626 : X.z.val (1 + y) = 1 + t := by
    rw [CoreArithmeticNs1714.artin_galois_mem_lem_22 X.z X.z.A.one_mem hyA, CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2, htv]
  have h_step_hyp_22832 : y = -1 → t = -1 := fun h => by
    rw [← htv, h, CoreArithmeticNs1714.artin_galois_mem_lem_6 X.z X.z.A.one_mem, CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2]
  by_cases hw : ∃ q, w = some q ∧ q ∉ E
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := card_le_lem_860.2.1 q
    have h_step_hyp_57908 : ∀ h, norm_iff_lem (some q) (X.z.val h) = 1 → X.MatrixLinearNs2364 E (some q) h := by
      intro h h1 q' hq' _
      cases hq'
      rw [← card_le_lem_860.1]; exact h1
    rcases lt_trichotomy (norm_iff_lem (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_step_hyp_22832 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : norm_iff_lem (some q) (X.z.val (1 + y)) = 1 := by
        rw [h_eq_hyp_5626]; exact matrix_linear_eq_of_prime_lem_60 hna hlt
      have hk := h_eq_hyp_322 (1 + y) (h_step_hyp_35642 hne1) (h_step_hyp_57908 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := h_eq_hyp_322 y hyΦ (h_step_hyp_57908 _ (by rw [htv]; exact heq))
      rw [htv, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have matrix_linear_exists_lem_1318 : X.z.val y ≠ 0 := by
        intro h; rw [htv] at h; rw [h, map_zero] at hgt; linarith
      obtain ⟨h_step_hyp_3272, hiv⟩ := CoreArithmeticNs1714.abs_ne_zero_lem X.z X.isLocal hyA matrix_linear_exists_lem_1318
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_step_hyp_22832 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : norm_iff_lem (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have h_step_hyp_22702 : X.z.val (1 + y⁻¹) = 1 + t⁻¹ := by
        rw [CoreArithmeticNs1714.artin_galois_mem_lem_22 X.z X.z.A.one_mem h_step_hyp_3272, CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2, hiv, htv]
      have hg : norm_iff_lem (some q) (X.z.val (1 + y⁻¹)) = 1 := by
        rw [h_step_hyp_22702]; exact matrix_linear_eq_of_prime_lem_60 hna hinv
      have hk := h_eq_hyp_322 (1 + y⁻¹) (h2Φ hne1) (h_step_hyp_57908 _ hg)
      rw [hg, one_mul] at hk
      have hK : D y = -y ^ 2 * D (1 + y⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      have hy2 : y ^ 2 ∈ X.z.A := X.z.A.pow_mem hyA 2
      have h_step_hyp_7498 : X.z.val (D y) = -t ^ 2 * X.z.val (D (1 + y⁻¹)) := by
        rw [hK, CoreArithmeticNs1714.artin_galois_mem_lem_24 X.z (X.z.A.neg_mem hy2) (hDA hy), CoreArithmeticNs1714.artin_galois_mem_lem_6 X.z hy2,
          CoreArithmeticNs1714.artin_galois_eq_zero_lem_8 X.z hyA, htv]
      rw [h_step_hyp_7498, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := h_eq_hyp_322 y hyΦ (fun q hq h_ne_zero_hyp_1862 => absurd ⟨q, hq, h_ne_zero_hyp_1862⟩ hw)
    rw [htv] at hk
    calc _ ≤ norm_iff_lem w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (h_step_hyp_15548.trans hM2) hV'

theorem combinatorics_graph_eq_lem_6380 : IsMatrixLinearEqPred1778 := by
  intro card_le_lem_860 _ G G' hL hS _ hD h_step_hyp_54660 hW X E Φ S r m g v J hR hΦ core_arithmetic_eq_lem_15176 h_finite_hyp_88 hm
  classical
  have hG := hL.1
  have hX := hR.1
  have val_fld_2864 : ∀ i, X.T i ≠ 0 := fun i => hΦ.2.1 _ (hΦ.2.2 i).1
  have hΦs : ∀ h ∈ Φ, AlgOfSize g X.y h := hΦ.1.2
  have core_arithmetic_le_of_exp_norm_lem : ∀ i j, G^[i] (G^[j] g) = G^[i + j] g := fun i j => (Function.iterate_add_apply G i j g).symm
  have hAn : ∀ (k : ℕ) (x : X.K), AlgOfSize (G^[k] g) X.y x → k ≤ 99 → x ∈ X.z.A :=
    fun k x hx hk => hR.2.2.2 x (artin_galois_prop_lem_3028 (hL.le le_rfl hk) hx)
  have hr : r ≤ g := by
    have h1 : r ≤ X.s := by simpa using (hD X g (Fin r) v hX core_arithmetic_eq_lem_15176).1
    have := hX.card_le; omega
  let P : Finset (Fin r → X.K) := (Fintype.piFinset fun _ => Φ).filter fun f => abelianHeightsDef_608 v f ≠ 0
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => abs_sum_exists_of_deg_lem (det_sum_exists_lem v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hP : ∀ f ∈ P, (∀ k, f k ∈ Φ) ∧ abelianHeightsDef_608 v f ≠ 0 := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf; exact hf
  have h_ne_zero_hyp_496 : ∀ h ∈ Φ', h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact hΦ.2.1 h h1
    · exact (Finset.mem_filter.1 h1).2
  have h_mem_hyp_1052 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_lt_hyp_550 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, abs_sum_exists_of_deg_lem (det_sum_exists_lem v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  have h_mem_hyp_3702 : ∀ y ∈ Y, AlgOfSize (G^[6] g) X.y y := by
    intro y hy
    simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hy
    obtain ⟨f, hf, j, hj, a, x, hx, rfl⟩ := hy
    exact core_arithmetic_le_lem_2830 hG hS hD hW hX core_arithmetic_eq_lem_15176 val_fld_2864 (fun k => hΦs _ ((hP f hf).1 k)) (hP f hf).2 (by omega) a
      (h_finite_hyp_88.2 x hx)
  have h_mem_hyp_4006 : ∀ h ∈ Φ', AlgOfSize (G^[8] g) X.y h := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 8 g) (hΦs h h1)
    · obtain ⟨h2, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      have core_arithmetic_eq_lem_5898 := h_mem_hyp_3702 y hy
      have PolynomialRingsNs2206 := hS.1 (artinGaloisDef_576 X hX) (G^[6] g) y y core_arithmetic_eq_lem_5898 core_arithmetic_eq_lem_5898
      have s1 : AlgOfSize (G^[7] g) X.y 1 := by
        have h1 : ((1 : ℤ) : X.K) = 1 := Int.cast_one
        rw [← h1]
        exact PolynomialRingsNs2206.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
      have h_step_hyp_56670 : AlgOfSize (G^[7] g) X.y y⁻¹ := PolynomialRingsNs2206.2.2.2.1
      have val_mem_lem_44 : AlgOfSize (G^[7] g) X.y y := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) core_arithmetic_eq_lem_5898
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) core_arithmetic_eq_lem_5898
      · exact (hS.1 (artinGaloisDef_576 X hX) _ _ _ s1 val_mem_lem_44).1
      · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) h_step_hyp_56670
      · exact (hS.1 (artinGaloisDef_576 X hX) _ _ _ s1 h_step_hyp_56670).1
  have hinner : ∀ f : Fin r → X.K, ((Finset.range m).biUnion fun j =>
      (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => abs_sum_exists_of_deg_lem (det_sum_exists_lem v f ∘ a) x).card ≤
      m * ((r + 1) ^ m * S.card) := by
    intro f
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range m, (r + 1) ^ m * S.card := Finset.sum_le_sum fun j hj => by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ a : Fin j → Fin r, S.card := Finset.sum_le_sum fun a _ => Finset.card_image_le
            _ = r ^ j * S.card := by simp
            _ ≤ (r + 1) ^ m * S.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans
                (Nat.pow_le_pow_right (Nat.succ_pos r) (Finset.mem_range.1 hj).le))
      _ = m * ((r + 1) ^ m * S.card) := by simp
  have h_card_le_hyp_228 : P.card ≤ Φ.card ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  have h_card_le_hyp_222 : Y.card ≤ Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun f _ => hinner f).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h_card_le_hyp_228
  have hcard : Φ'.card ≤ G^[8] g := by
    have h1 : Φ'.card ≤ Φ.card + 4 * Y.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      calc _ ≤ ∑ y ∈ Y, 4 := Finset.sum_le_sum fun y _ => Finset.card_le_four
        _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hN : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    have h_cont_hyp_42 : Φ.card ≤ g := hΦ.1.1
    have hSc : S.card ≤ g := h_finite_hyp_88.1
    have a1 : Φ.card ^ r ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a2 : (r + 1) ^ m ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) m)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a3 : S.card ≤ G^[1] g := hSc.trans (hG.core_arithmetic_le_lem_262 1 g)
    have polynomial_rings_le_lem_1128 : (r + 1) ^ m * S.card ≤ G^[2] g := hG.tensor_liouville_le_lem_8 a2 a3
    have polynomial_rings_le_lem_1056 : m * ((r + 1) ^ m * S.card) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (hm.trans (hG.core_arithmetic_le_lem_262 2 g)) polynomial_rings_le_lem_1128
    have polynomial_rings_exists_lem_148 : Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 (hG.up a1 (by norm_num)) polynomial_rings_le_lem_1056
    have a7 : 4 * Y.card ≤ G^[5] g :=
      hG.tensor_liouville_le_lem_8 ((Nat.le_add_left 4 g).trans (hG.artin_galois_le_lem_3310 4 g)) (h_card_le_hyp_222.trans polynomial_rings_exists_lem_148)
    have core_arithmetic_le_lem_6554 : Φ.card + 4 * Y.card ≤ G^[6] g := hG.log_le_lem_14 (h_cont_hyp_42.trans (hG.core_arithmetic_le_lem_262 5 g)) a7
    exact h1.trans (hG.up core_arithmetic_le_lem_6554 (by norm_num))
  have h_step_hyp_24042 : ∀ n, G^[8] g ≤ n → X.CombinatoricsGraphNs372 n Φ' := fun n hn =>
    ⟨⟨hcard.trans hn, fun h hh => artin_galois_prop_lem_3028 hn (h_mem_hyp_4006 h hh)⟩, h_ne_zero_hyp_496,
      fun i => ⟨hsub (hΦ.2.2 i).1, hsub (hΦ.2.2 i).2.1, hsub (hΦ.2.2 i).2.2⟩⟩
  have h_le_hyp_1140 : X.SchemesCurvesNs180 g (G g) J := matrix_linear_prop_lem_1478 le_rfl (hL.le (i := 1) le_rfl (by norm_num)) hR
  have h_le_hyp_15456 : X.SchemesCurvesNs180 (G^[8] g) (G (G^[8] g)) J := by
    refine matrix_linear_prop_lem_1478 (hG.core_arithmetic_le_lem_262 8 g) ?_ hR
    have : G (G^[8] g) = G^[9] g := by rw [← Function.iterate_succ_apply' G 8 g]
    rw [this]; exact hL.le le_rfl (by norm_num)
  have matrix_linear_eq_lem_1604 := (h_step_hyp_54660 X E Φ g (Fin r) v J h_le_hyp_1140 hΦ core_arithmetic_eq_lem_15176).1
  have h_eq_hyp_3308 := (h_step_hyp_54660 X E Φ' (G^[8] g) (Fin r) v J h_le_hyp_15456 (h_step_hyp_24042 _ le_rfl) (combinatorics_graph_prop_lem_842 (hG.core_arithmetic_le_lem_262 8 g) core_arithmetic_eq_lem_15176)).1
  refine ⟨Φ', h_step_hyp_24042 _ (hL.le le_rfl (by norm_num)), hsub, ?_⟩
  intro w
  obtain ⟨h_lt_hyp_1538, ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46, h_matrix_det_eq_zero_hyp, hV0⟩, -⟩ := matrix_linear_eq_lem_1604 w
  obtain ⟨-, -, hle'⟩ := h_eq_hyp_3308 w
  have h_mem_hyp_3496 : linear_recurrence_eq_lem_96 ∈ P := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (core_arithmetic_eq_zero_lem_46 k).1, h_matrix_det_eq_zero_hyp⟩
  have h_step_hyp_16032 : ∀ k, AlgOfSize (G^[8] g) X.y (linear_recurrence_eq_lem_96 k) :=
    fun k => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 8 g) (hΦs _ (core_arithmetic_eq_zero_lem_46 k).1)
  have h_det_prod_eq_hyp : (matrixDef_186 v linear_recurrence_eq_lem_96).det ≠ 0 := h_matrix_det_eq_zero_hyp
  refine ⟨linear_recurrence_eq_lem_96, (matrixDef_186 v linear_recurrence_eq_lem_96)⁻¹, core_arithmetic_eq_zero_lem_46, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_det_prod_eq_hyp), ?_⟩
  intro x hx hx1 a
  change padicNormAbsPrimeDef w (X.z.val (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x)) * X.IsMatrixDetPrimeMemPred E Φ v w ^ 2 ^ m ≤
    X.IsMatrixDetPrimeMemPred E Φ' v w ^ 2 ^ m
  obtain ⟨V, h_mem_hyp_744⟩ : ∃ V, X.IsMatrixDetPrimeMemPred E Φ v w = V := ⟨_, rfl⟩
  obtain ⟨V', h_step_hyp_18040⟩ : ∃ V', X.IsMatrixDetPrimeMemPred E Φ' v w = V' := ⟨_, rfl⟩
  rw [h_mem_hyp_744] at h_lt_hyp_1538 hV0
  rw [h_mem_hyp_744, h_step_hyp_18040]
  simp only [h_step_hyp_18040] at hle'
  have h_exp_le_hyp_62 : V ≤ V' := by
    rw [hV0]; exact hle' linear_recurrence_eq_lem_96 fun k => ⟨hsub (core_arithmetic_eq_zero_lem_46 k).1, (core_arithmetic_eq_zero_lem_46 k).2⟩
  have h_submodule_mem_hyp_80 : ∀ b, ∀ h ∈ Φ', det_sum_exists_lem v linear_recurrence_eq_lem_96 b h ∈ X.z.A := by
    intro b h hh
    have hs := combinatorics_graph_prop_lem_264 hG hS hD hX core_arithmetic_eq_lem_15176 (hG.core_arithmetic_le_lem_262 8 g) h_step_hyp_16032 h_matrix_det_eq_zero_hyp b (h_ne_zero_hyp_496 h hh) (h_mem_hyp_4006 h hh)
    rw [core_arithmetic_le_of_exp_norm_lem] at hs
    exact hAn (5 + 8) _ hs (by norm_num)
  have h_eq_hyp_322 : ∀ b : Fin r, ∀ h ∈ Φ', X.MatrixLinearNs2364 E w h →
      padicNormAbsPrimeDef w (X.z.val (det_sum_exists_lem v linear_recurrence_eq_lem_96 b h)) * V ≤ padicNormAbsPrimeDef w (X.z.val h) * V' := by
    intro b h hh h_lt_hyp_1910
    have infPlaceFinPlaceDiscrDef := h_ne_zero_hyp_496 h hh
    have h_det_eq_hyp_6 : ∀ k, AlgOfSize (G^[8] g) X.y (Function.update linear_recurrence_eq_lem_96 b h k) := fun k => by
      by_cases hk : k = b
      · subst hk; simpa using h_mem_hyp_4006 h hh
      · simpa [Function.update_apply, hk] using h_step_hyp_16032 k
    have log_sum_prod_exists_lem : abelianHeightsDef_608 v linear_recurrence_eq_lem_96 ∈ X.z.A :=
      hAn 3 _ (combinatorics_graph_prop_lem_1498 hG hS hD hX core_arithmetic_eq_lem_15176 le_rfl fun k => hΦs _ (core_arithmetic_eq_zero_lem_46 k).1) (by norm_num)
    have abelian_heights_eq_lem_2914 : h ∈ X.z.A := hAn 8 _ (h_mem_hyp_4006 h hh) (by norm_num)
    have val_fld_1812 : abelianHeightsDef_608 v (Function.update linear_recurrence_eq_lem_96 b h) ∈ X.z.A := by
      have hs := combinatorics_graph_prop_lem_1498 hG hS hD hX core_arithmetic_eq_lem_15176 (hG.core_arithmetic_le_lem_262 8 g) h_det_eq_hyp_6
      rw [core_arithmetic_le_of_exp_norm_lem] at hs
      exact hAn (3 + 8) _ hs (by norm_num)
    have coreArithmeticDef_2274 : det_sum_exists_lem v linear_recurrence_eq_lem_96 b h * abelianHeightsDef_608 v linear_recurrence_eq_lem_96 = h * abelianHeightsDef_608 v (Function.update linear_recurrence_eq_lem_96 b h) :=
      det_eq_lem_372 v linear_recurrence_eq_lem_96 h_matrix_det_eq_zero_hyp b infPlaceFinPlaceDiscrDef
    have hv' := congrArg (fun z => padicNormAbsPrimeDef w (X.z.val z)) coreArithmeticDef_2274
    simp only [CoreArithmeticNs1714.artin_galois_mem_lem_24 X.z (h_submodule_mem_hyp_80 b h hh) log_sum_prod_exists_lem, CoreArithmeticNs1714.artin_galois_mem_lem_24 X.z abelian_heights_eq_lem_2914 val_fld_1812, padic_norm_prime_abs_eq_lem card_le_lem_860] at hv'
    have mvpoly_poly_ideal_exists_lem_42 : padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v (Function.update linear_recurrence_eq_lem_96 b h))) ≤ V' := by
      refine hle' _ fun k => ?_
      by_cases hk : k = b
      · subst hk; simpa using ⟨hh, h_lt_hyp_1910⟩
      · simpa [Function.update_apply, hk] using (⟨hsub (core_arithmetic_eq_zero_lem_46 k).1, (core_arithmetic_eq_zero_lem_46 k).2⟩ : linear_recurrence_eq_lem_96 k ∈ Φ' ∧ X.MatrixLinearNs2364 E w (linear_recurrence_eq_lem_96 k))
    rw [hV0, hv']
    exact mul_le_mul_of_nonneg_left mvpoly_poly_ideal_exists_lem_42 (prime_ne_zero_lem_26 card_le_lem_860 _ _)
  have core_arithmetic_exists_lem_630 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      padicNormAbsPrimeDef w (X.z.val (det_sum_exists_lem v linear_recurrence_eq_lem_96 b (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x))) ≤
        V' / V * max 1 (padicNormAbsPrimeDef w (X.z.val (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x))) ^ 2 := by
    intro j hj a b
    have h_eq_hyp_3080 := h_lt_hyp_550 linear_recurrence_eq_lem_96 h_mem_hyp_3496 j hj a x hx
    have hyA : abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x ∈ X.z.A := hAn 6 _ (h_mem_hyp_3702 _ h_eq_hyp_3080) (by norm_num)
    have hDA : abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x ≠ 0 → det_sum_exists_lem v linear_recurrence_eq_lem_96 b (1 + (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x)⁻¹) ∈ X.z.A := by
      intro hy0
      by_cases h1 : 1 + (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x)⁻¹ = 0
      · rw [h1, map_zero]; exact X.z.A.zero_mem
      · exact h_submodule_mem_hyp_80 b _ ((h_mem_hyp_1052 _ h_eq_hyp_3080 hy0).2.2 h1)
    have h := combinatorics_graph_le_of_prime_lem_40 X card_le_lem_860 E w Φ' (det_sum_exists_lem v linear_recurrence_eq_lem_96 b) V V' (h_lt_hyp_1538.le.trans h_exp_le_hyp_62) (h_eq_hyp_322 b) _ (h_mem_hyp_1052 _ h_eq_hyp_3080) hyA hDA
    rw [div_mul_eq_mul_div, le_div_iff₀ h_lt_hyp_1538]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ h_lt_hyp_1538, one_mul]; exact h_exp_le_hyp_62
  have hch := matrix_linear_le_lem_1700 (det_sum_exists_lem v linear_recurrence_eq_lem_96) (fun z => padicNormAbsPrimeDef w (X.z.val z)) (fun z => prime_ne_zero_lem_26 card_le_lem_860 _ _) he
    hx1 core_arithmetic_exists_lem_630 m le_rfl a
  have h_ne_zero_hyp_1368 := prime_ne_zero_lem_26 card_le_lem_860 w (X.z.val (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x))
  have h1 : padicNormAbsPrimeDef w (X.z.val (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x)) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1368 he) hch
  calc padicNormAbsPrimeDef w (X.z.val (abs_sum_exists_of_deg_lem (det_sum_exists_lem v linear_recurrence_eq_lem_96 ∘ a) x)) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (pow_pos h_lt_hyp_1538 _).le
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (pow_pos h_lt_hyp_1538 _).ne']

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
