module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.MatrixLinear.CoreArithmeticNs56AbelianHeights496
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem WittSubspaceNs188)
open Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714 (det_mem_of_matrix_lem_30 det_card_mem_of_submodule_matrix_lem artin_galois_mem_lem_24 artin_galois_mem_lem_22 tensor_liouville_eq_zero_lem_2 artin_galois_eq_zero_lem_6 abs_ne_zero_lem)
open Fintype (card)

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : AlgOfSize g y x) : AlgOfSize h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans hgh, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩, he⟩

private theorem matrix_linear_le_lem_1844 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem matrix_linear_prop_lem_1478 {X : ComplexAnalyticNs64} {g h e e' : ℕ} {J : ℝ} (hgh : g ≤ h) (he : e' ≤ e)
    (hX : X.SchemesCurvesNs180 g e J) : X.SchemesCurvesNs180 h e' J := by
  obtain ⟨hS, hT, h_step_hyp_18126, hG⟩ := hX
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_step_hyp_18126.1
  have h_mem_hyp_1034 : (g : ℝ) ≤ h := Nat.cast_le.2 hgh
  have matrix_linear_eq_zero_lem_1192 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  unfold ComplexAnalyticNs64.PolynomialRingsNs10 at hS
  refine ⟨?_, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_mem_hyp_1034 matrix_eq_zero_lem_168),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_mem_hyp_1034 matrix_eq_zero_lem_168)⟩,
    ⟨matrix_linear_eq_zero_lem_1192.trans h_step_hyp_18126.1, fun k => le_trans (mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 (matrix_linear_le_lem_1844 _)) (h_step_hyp_18126.2 k)⟩,
    fun f hf => hG f (artin_galois_prop_lem_3028 he hf)⟩
  exact ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hgh, fun j => artin_galois_prop_lem_3028 hgh (hS.size.1 j),
    fun l => artin_galois_prop_lem_3028 hgh (hS.size.2.1 l), fun i => artin_galois_prop_lem_3028 hgh (hS.size.2.2 i)⟩

private theorem matrix_det_ne_zero_of_lin_indep_lem_10 (expansion : SumStruct56) (X : ComplexAnalyticNs64) {κ : Type} [Fintype κ]
    [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} (h0 : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hli : LinearIndependent X.K v) :
    ∃ σ : κ → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix κ (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have artin_galois_le_lem_3434 : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j, ∑ a, c a * v a (X.T j) = 0 := fun j => by
      have := congrFun hc j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, c a • v a) = 0 := by
      have h_deriv_hyp_28 : ∀ x ∈ X.κ, (∑ a, c a • v a) x = 0 := fun x hx => by
        rw [Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs56.sum_mem_lem_2000]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, h0 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ h_deriv_hyp_28]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs56.sum_mem_lem_2000]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [hcj j, zero_smul]
    exact Fintype.linearIndependent_iff.1 hli c hE
  have hr : V.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card artin_galois_le_lem_3434]
  obtain ⟨ι', p, hp, h_mem_hyp_2074, h_lin_indep_hyp_58⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : card ι' = card κ := by
    rw [← finrank_span_eq_card h_lin_indep_hyp_58, h_mem_hyp_2074, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : κ ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (h_lin_indep_hyp_58.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private def artinGaloisDef_804 (X : ComplexAnalyticNs64) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

private def absDef_446 (X : ComplexAnalyticNs64) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

private theorem matrix_linear_mem_lem_2288 (X : ComplexAnalyticNs64) {g : ℕ} {Φ : Finset X.K} (hΦ : X.CombinatoricsGraphNs372 g Φ) (m : Fin 3)
    (j : Fin X.s) : artinGaloisDef_804 X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2.2 j).1
  | 1 => exact (hΦ.2.2 j).2.1
  | 2 => exact (hΦ.2.2 j).2.2

private theorem matrix_linear_ne_zero_lem_692 (X : ComplexAnalyticNs64) {g : ℕ} {Φ : Finset X.K} (hΦ : X.CombinatoricsGraphNs372 g Φ) (m : Fin 3)
    (j : Fin X.s) : absDef_446 X m j ≠ 0 := by
  have h0 := hΦ.2.1 _ (hΦ.2.2 j).1
  have h1 := hΦ.2.1 _ (hΦ.2.2 j).2.1
  have h2 := hΦ.2.1 _ (hΦ.2.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

private theorem matrix_linear_eq_lem_2550 (X : ComplexAnalyticNs64) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (artinGaloisDef_804 X m j) / artinGaloisDef_804 X m j = absDef_446 X m j * d (X.T j) := by
  match m with
  | 0 => simp [artinGaloisDef_804, absDef_446, div_eq_inv_mul]
  | 1 => simp [artinGaloisDef_804, absDef_446, div_eq_inv_mul]
  | 2 =>
    simp only [artinGaloisDef_804, absDef_446, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

private theorem matrix_linear_ne_zero_of_matrix_det_lem_12 (X : ComplexAnalyticNs64) {g : ℕ} {Φ : Finset X.K} (hΦ : X.CombinatoricsGraphNs372 g Φ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} {σ : κ → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : κ → Fin 3) :
    abelianHeightsDef_608 v (fun k => artinGaloisDef_804 X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (artinGaloisDef_804 X (ch k) (σ k)) / artinGaloisDef_804 X (ch k) (σ k)) =
      Matrix.of fun a k => absDef_446 X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact matrix_linear_eq_lem_2550 X (v a) _ _
  rw [abelianHeightsDef_608, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => matrix_linear_ne_zero_lem_692 X hΦ _ _) hσ

private theorem matrix_linear_prop_of_prime_lem_34 (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (w : Option Nat.Primes) (j : Fin X.s)
    (h1 : X.z.val (1 + X.T j) = 1 + X.z.val (X.T j))
    (h2 : X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹) :
    ∃ m : Fin 3, X.MatrixLinearNs2364 E w (artinGaloisDef_804 X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs56.padic_norm_eq_of_prime_lem_4 q (X.z.val (X.T j)) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [padicNormAbsPrimeDef, artinGaloisDef_804, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [padicNormAbsPrimeDef, artinGaloisDef_804, h1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [padicNormAbsPrimeDef, artinGaloisDef_804, h2, h']

open Classical in
private def primeDef_192 (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) (F : κ → Φ) : ℝ :=
  padicNormAbsPrimeDef w (if ∀ k, X.MatrixLinearNs2364 E w (F k) then X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K)) else 0)

open Classical in
private theorem matrix_linear_prop_of_prime_lem_4 (card_le_lem_860 : WittSubspaceNs188) (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    [Fintype κ] [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes)
    (hA : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A) :
    X.IsMatrixDetPrimeMemPred E Φ v w = ⨆ F : κ → Φ, primeDef_192 X E Φ v w F := by
  simp only [ComplexAnalyticNs64.IsMatrixDetPrimeMemPred, combinatorics_graph_le_lem_16]
  refine iSup_congr fun F => ?_
  rw [card_le_lem_860.1, primeDef_192]
  congr 1
  split_ifs with h
  · rw [abelianHeightsDef_608, det_mem_of_matrix_lem_30 X.z (Matrix.of fun a k => v a (F k) / F k) (fun a k => hA a _ (F k).2),
      ← Matrix.det_transpose (Matrix.map _ _)]
    congr 1
    ext b a
    simp [h b, ComplexAnalyticNs64.row]
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]

private theorem prime_le_lem_68 (card_le_lem_860 : WittSubspaceNs188) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ padicNormAbsPrimeDef w x := by
  rw [← card_le_lem_860.1]
  exact AbsoluteValue.nonneg _ _

private theorem matrix_linear_eq_of_prime_lem_30 (card_le_lem_860 : WittSubspaceNs188) (w : Option Nat.Primes) (x y : ℚ) :
    padicNormAbsPrimeDef w (x * y) = padicNormAbsPrimeDef w x * padicNormAbsPrimeDef w y := by
  rw [← card_le_lem_860.1, ← card_le_lem_860.1, ← card_le_lem_860.1, map_mul]

private theorem prime_eq_zero_lem_24 (card_le_lem_860 : WittSubspaceNs188) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < padicNormAbsPrimeDef w x := by
  rw [← card_le_lem_860.1]
  exact (norm_iff_lem w).pos hx

private theorem prime_eq_zero_lem_30 (card_le_lem_860 : WittSubspaceNs188) (w : Option Nat.Primes) : padicNormAbsPrimeDef w 0 = 0 := by
  rw [← card_le_lem_860.1]
  exact map_zero _

private theorem matrix_linear_lt_of_prime_lem_6 (card_le_lem_860 : WittSubspaceNs188) (expansion : SumStruct56) {G G' : ℕ → ℕ}
    (h_step_hyp_40434 : Lift G G') (sizes : PolynomialRingsNs10.CoreArithmeticNs134 G) (values : SchemesCurvesNs258 G) (IsAbsProdExistsPred4 : IsSumExistsPred128 G) (X : ComplexAnalyticNs64)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (J : ℝ) (hX : X.SchemesCurvesNs180 g (G' g) J) (hΦ : X.CombinatoricsGraphNs372 g Φ)
    (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) :
    (∀ f : κ → X.K, (∀ k, f k ∈ Φ) → abelianHeightsDef_608 v f ∈ X.z.A) ∧
    (∀ w, 0 < X.IsMatrixDetPrimeMemPred E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k)) ∧ abelianHeightsDef_608 v f ≠ 0 ∧
        X.IsMatrixDetPrimeMemPred E Φ v w = padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k)) → padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v f)) ≤
        X.IsMatrixDetPrimeMemPred E Φ v w) ∧
    (Function.support fun w => Real.log (X.IsMatrixDetPrimeMemPred E Φ v w)).Finite ∧ |X.convex_measure_eq_lem_7024 E Φ v| ≤ G' g * J := by
  classical
  have hG : CoreArithmeticNs3170 G := h_step_hyp_40434.1
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hX.2.2.1.1
  have hS : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX.1
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_card_hyp_152 : card κ ≤ X.s := (IsAbsProdExistsPred4 X g κ v hX.1 core_arithmetic_eq_lem_15176).1
  let B : ArtinGaloisNs758 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have hentry : ∀ a, ∀ f ∈ Φ, AlgOfSize (G^[3] g) X.y (v a f / f) := by
    intro a f hf
    have core_arithmetic_eq_zero_lem_46 : AlgOfSize g X.y f := hΦ.1.2 f hf
    have hf1 : AlgOfSize (G g) X.y f := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 g).le core_arithmetic_eq_zero_lem_46
    have hd : AlgOfSize (G g) X.y (v a f) := (IsAbsProdExistsPred4 X g κ v hX.1 core_arithmetic_eq_lem_15176).2.1 a f core_arithmetic_eq_zero_lem_46
    have hi : AlgOfSize (G (G g)) X.y f⁻¹ := (sizes.1 B (G g) f f hf1 hf1).2.2.2.1
    have hd' : AlgOfSize (G (G g)) X.y (v a f) := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le hd
    rw [div_eq_mul_inv]
    exact (sizes.1 B (G (G g)) (v a f) f⁻¹ hd' hi).2.1
  have h_step_hyp_45948 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → AlgOfSize (G^[4] g) X.y (abelianHeightsDef_608 v f) := fun f hf =>
    (sizes.2.1 B (G^[3] g) κ).2 (Matrix.of fun a k => v a (f k) / f k)
      ((h_card_hyp_152.trans hsg).trans (hG.core_arithmetic_le_lem_262 3 g)) fun a k => hentry a (f k) (hf k)
  have h_iff_hyp_24 : ∀ x, ∀ i ≤ 99, AlgOfSize (G^[i] g) X.y x → x ∈ X.z.A := fun x i hi hx =>
    hX.2.2.2 x (artin_galois_prop_lem_3028 (h_step_hyp_40434.le le_rfl hi) hx)
  have h_mem_hyp_1040 : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A := fun a f hf =>
    h_iff_hyp_24 _ 3 (by norm_num) (hentry a f hf)
  have h_step_hyp_13952 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → abelianHeightsDef_608 v f ∈ X.z.A := fun f hf =>
    h_iff_hyp_24 _ 4 (by norm_num) (h_step_hyp_45948 f hf)
  have h_step_hyp_59874 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_le_hyp_4028 : X.SchemesCurvesNs180 (G^[4] g) (G (G^[4] g)) J :=
    matrix_linear_prop_lem_1478 (hG.core_arithmetic_le_lem_262 4 g) (h_step_hyp_40434.le (le_of_eq h_step_hyp_59874) (by norm_num)) hX
  have zmodDef_48 := (values X (G^[4] g) J).2 h_le_hyp_4028
  have hT : ∀ j, X.z.val (1 + X.T j) = 1 + X.z.val (X.T j) ∧
      X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹ := fun j => by
    have h_mem_hyp_672 := X.mem.2.2 j
    have val_fld_2864 : X.z.val (X.T j) ≠ 0 :=
      (zmodDef_48 _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 4 g) (hΦ.1.2 _ (hΦ.2.2 j).1))).1 (hΦ.2.1 _ (hΦ.2.2 j).1)
    obtain ⟨h_step_hyp_3272, hiv⟩ := abs_ne_zero_lem X.z X.isLocal h_mem_hyp_672 val_fld_2864
    refine ⟨by rw [artin_galois_mem_lem_22 X.z X.z.A.one_mem h_mem_hyp_672, tensor_liouville_eq_zero_lem_2], ?_⟩
    rw [artin_galois_mem_lem_22 X.z X.z.A.one_mem h_step_hyp_3272, tensor_liouville_eq_zero_lem_2, hiv]
  obtain ⟨σ, hσ⟩ := matrix_det_ne_zero_of_lin_indep_lem_10 expansion X core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1
  have hpos : ∀ w, ∃ F : κ → Φ, (∀ k, X.MatrixLinearNs2364 E w (F k)) ∧
      X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K)) ≠ 0 := fun w => by
    choose m hm using fun j => matrix_linear_prop_of_prime_lem_34 X E w j (hT j).1 (hT j).2
    have hf : ∀ k, artinGaloisDef_804 X (m (σ k)) (σ k) ∈ Φ := fun k => matrix_linear_mem_lem_2288 X hΦ _ _
    exact ⟨fun k => ⟨artinGaloisDef_804 X (m (σ k)) (σ k), hf k⟩, fun k => hm _,
      (zmodDef_48 _ (h_step_hyp_45948 _ hf)).1 (matrix_linear_ne_zero_of_matrix_det_lem_12 X hΦ hσ fun k => m (σ k))⟩
  have hvol := fun w => matrix_linear_prop_of_prime_lem_4 card_le_lem_860 X E Φ v w h_mem_hyp_1040
  have hbdd : ∀ w, BddAbove (Set.range (primeDef_192 X E Φ v w)) := fun w => (Set.finite_range _).bddAbove
  have artin_galois_exists_of_submodule_matrix_lem : ∀ w (F : κ → Φ), (∀ k, X.MatrixLinearNs2364 E w (F k)) →
      primeDef_192 X E Φ v w F = padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K))) := fun w F h => by
    simp only [primeDef_192, h, implies_true, ↓reduceIte]
  have hlocal : ∀ w, 0 < X.IsMatrixDetPrimeMemPred E Φ v w ∧ ∃ F : κ → Φ, (∀ k, X.MatrixLinearNs2364 E w (F k)) ∧
      X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K)) ≠ 0 ∧
      X.IsMatrixDetPrimeMemPred E Φ v w = padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K))) := fun w => by
    obtain ⟨F₀, hF₀, h_ne_zero_hyp_1954⟩ := hpos w
    have hlt : 0 < X.IsMatrixDetPrimeMemPred E Φ v w := by
      rw [hvol w]
      exact lt_of_lt_of_le (by rw [artin_galois_exists_of_submodule_matrix_lem w F₀ hF₀]; exact prime_eq_zero_lem_24 card_le_lem_860 w h_ne_zero_hyp_1954) (le_ciSup (hbdd w) F₀)
    refine ⟨hlt, ?_⟩
    have : Nonempty (κ → Φ) := ⟨F₀⟩
    obtain ⟨F, hF⟩ := exists_eq_ciSup_of_finite (f := primeDef_192 X E Φ v w)
    have h_step_hyp_38258 : X.IsMatrixDetPrimeMemPred E Φ v w = primeDef_192 X E Φ v w F := by rw [hvol w, hF]
    have hFa : ∀ k, X.MatrixLinearNs2364 E w (F k) := by
      by_contra hn
      have h0 : primeDef_192 X E Φ v w F = 0 := by simp only [primeDef_192, hn, ↓reduceIte, prime_eq_zero_lem_30 card_le_lem_860]
      rw [h_step_hyp_38258, h0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨F, hFa, fun h0 => ?_, by rw [h_step_hyp_38258, artin_galois_exists_of_submodule_matrix_lem w F hFa]⟩
    rw [h_step_hyp_38258, artin_galois_exists_of_submodule_matrix_lem w F hFa, h0, prime_eq_zero_lem_30 card_le_lem_860] at hlt
    exact lt_irrefl _ hlt
  have h_lt_hyp_1576 : ∀ w, 0 < X.IsMatrixDetPrimeMemPred E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k)) ∧
      abelianHeightsDef_608 v f ≠ 0 ∧ X.IsMatrixDetPrimeMemPred E Φ v w = padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k)) → padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v f)) ≤
        X.IsMatrixDetPrimeMemPred E Φ v w := fun w => by
    obtain ⟨hlt, F, hFa, hF0, h_step_hyp_38258⟩ := hlocal w
    refine ⟨hlt, ⟨fun k => F k, fun k => ⟨(F k).2, hFa k⟩, fun h0 => hF0 (by rw [h0, artin_galois_eq_zero_lem_6]), h_step_hyp_38258⟩, ?_⟩
    intro f hf
    rw [hvol w]
    refine le_ciSup_of_le (hbdd w) (fun k => ⟨f k, (hf k).1⟩) ?_
    rw [artin_galois_exists_of_submodule_matrix_lem w _ fun k => (hf k).2]
  let N : Finset (κ → Φ) := Finset.univ.filter fun F => X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K)) ≠ 0
  obtain ⟨hfin, hsum, hbound⟩ := Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs56.log_supp_sum_eq_lem N
    (fun w => X.IsMatrixDetPrimeMemPred E Φ v w) (fun _ => 1) (fun w => X.IsMatrixDetPrimeMemPred E Φ v w)
    (fun F w => padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K))))
    (fun F => 2 * ht (X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K))))
    (fun w => (one_mul _).symm) (fun _ => one_pos) (fun w => (hlocal w).1)
    (fun w => by
      obtain ⟨-, F, -, hF0, h_step_hyp_38258⟩ := hlocal w
      exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF0⟩, h_step_hyp_38258⟩)
    (by simp) (by simp)
    (fun F hF => (card_le_lem_860.2.2 _ (Finset.mem_filter.1 hF).2).1)
    (fun F hF => (card_le_lem_860.2.2 _ (Finset.mem_filter.1 hF).2).2.2)
  refine ⟨h_step_hyp_13952, h_lt_hyp_1576, hfin, ?_⟩
  have hx : card (κ → Φ) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact hG.artin_galois_le_of_nat_deg_lem (i := 0) hΦ.1.1 (h_card_hyp_152.trans hsg)
  have h2 : 2 ≤ G^[5] g := by have := hG.artin_galois_le_lem_3310 5 g; omega
  have mvpoly_poly_tot_deg_le_lem_206 : card (κ → Φ) * (2 * G^[5] g) ≤ G' g :=
    h_step_hyp_40434.le (hG.tensor_liouville_le_lem_8 (i := 6) (hG.up hx (by norm_num)) (hG.tensor_liouville_le_lem_8 (i := 5) h2 le_rfl)) (by norm_num)
  have h_eq_hyp_7622 : ∀ F ∈ N, 2 * ht (X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K))) ≤ 2 * ((G^[5] g : ℕ) * J) := by
    intro F _
    have := (zmodDef_48 _ (h_step_hyp_45948 _ fun k => (F k).2)).2.1
    rw [h_step_hyp_59874] at this
    linarith
  calc |X.convex_measure_eq_lem_7024 E Φ v| = |∑ᶠ w, Real.log (X.IsMatrixDetPrimeMemPred E Φ v w)| := rfl
    _ ≤ ∑ F ∈ N, 2 * ht (X.z.val (abelianHeightsDef_608 v fun k => (F k : X.K))) := hbound
    _ ≤ ∑ F ∈ N, 2 * ((G^[5] g : ℕ) * J) := Finset.sum_le_sum h_eq_hyp_7622
    _ = N.card * (2 * ((G^[5] g : ℕ) * J)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ card (κ → Φ) * (2 * ((G^[5] g : ℕ) * J)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ N)
    _ = ((card (κ → Φ) * (2 * G^[5] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast mvpoly_poly_tot_deg_le_lem_206) matrix_eq_zero_lem_168

private theorem matrix_det_eq_of_sum_lem_4 {K : Type} [Field K] [CharZero K] {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (u : κ' → Derivation ℚ K K) (v : κ → Derivation ℚ K K) (e : κ' ≃ κ)
    (C : κ' → κ → K) (hC : ∀ a', ∑ a, C a' a • v a = u a') (f : κ' → K) :
    abelianHeightsDef_608 u f = (Matrix.of fun a' b' => C a' (e b')).det * abelianHeightsDef_608 v (f ∘ e.symm) := by
  have hM : (Matrix.of fun a' i => u a' (f i) / f i) =
      (Matrix.of fun a' b' => C a' (e b')) * Matrix.of fun b' i => v (e b') (f i) / f i := by
    ext a' i
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hC a', Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs56.sum_mem_lem_2000, Finset.sum_div]
    refine (Fintype.sum_equiv e _ _ fun b' => ?_).symm
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  have hN : (Matrix.of fun b' i => v (e b') (f i) / f i).det = abelianHeightsDef_608 v (f ∘ e.symm) := by
    rw [abelianHeightsDef_608, ← Matrix.det_submatrix_equiv_self e.symm (Matrix.of fun b' i => v (e b') (f i) / f i)]
    congr 1
    ext a k
    simp
  rw [abelianHeightsDef_608, hM, Matrix.det_mul, hN]

private theorem log_card_le_of_matrix_lem_8 (card_le_lem_860 : WittSubspaceNs188) (expansion : SumStruct56) {G G' : ℕ → ℕ}
    (h_step_hyp_40434 : Lift G G') (sizes : PolynomialRingsNs10.CoreArithmeticNs134 G) (values : SchemesCurvesNs258 G) (IsAbsProdExistsPred4 : IsSumExistsPred128 G) (X : ComplexAnalyticNs64)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (u : κ' → Derivation ℚ X.K X.K) (J : ℝ)
    (hX : X.SchemesCurvesNs180 g (G' g) J) (hΦ : X.CombinatoricsGraphNs372 g Φ) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) (hu : X.MatrixLinearNs220 g u)
    (h_mem_hyp_2074 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    X.convex_measure_eq_lem_7024 E Φ u ≤ X.convex_measure_eq_lem_7024 E Φ v := by
  classical
  obtain ⟨hAv, h_step_hyp_62280, h_step_hyp_31584, -⟩ := matrix_linear_lt_of_prime_lem_6 card_le_lem_860 expansion h_step_hyp_40434 sizes values IsAbsProdExistsPred4 X E Φ g v J hX hΦ core_arithmetic_eq_lem_15176
  obtain ⟨-, h_step_hyp_10218, h_step_hyp_38710, -⟩ := matrix_linear_lt_of_prime_lem_6 card_le_lem_860 expansion h_step_hyp_40434 sizes values IsAbsProdExistsPred4 X E Φ g u J hX hΦ hu
  have hcard : card κ' = card κ := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) h_mem_hyp_2074
    simp only [finrank_span_eq_card hu.2.1, finrank_span_eq_card core_arithmetic_eq_lem_15176.2.1] at h
    exact h
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  have hmem : ∀ a', ∃ c : κ → X.K, ∑ a, c a • v a = u a' := fun a' =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (h_mem_hyp_2074 ▸ Submodule.subset_span ⟨a', rfl⟩)
  choose C hC using hmem
  have h_step_hyp_20954 : ∀ a' a, AlgOfSize (G g) X.y (C a' a) := fun a' =>
    (IsAbsProdExistsPred4 X g κ v hX.1 core_arithmetic_eq_lem_15176).2.2.1 (C a') fun i => by rw [hC a']; exact hu.2.2 a' i
  have hCA : ∀ a' a, C a' a ∈ X.z.A := fun a' a =>
    hX.2.2.2 _ (artin_galois_prop_lem_3028 (h_step_hyp_40434.le (i := 1) le_rfl (by norm_num)) (h_step_hyp_20954 a' a))
  have h_det_hyp_18 := det_card_mem_of_submodule_matrix_lem X.z (Matrix.of fun a' b' => C a' (e b')) fun a' b' => hCA a' (e b')
  set c : ℚ := X.z.val (Matrix.of fun a' b' => C a' (e b')).det with hc
  have hlocal : ∀ w, X.IsMatrixDetPrimeMemPred E Φ u w ≤ padicNormAbsPrimeDef w c * X.IsMatrixDetPrimeMemPred E Φ v w ∧ c ≠ 0 := fun w => by
    obtain ⟨hlt, ⟨f, hf, -, hfv⟩, -⟩ := h_step_hyp_10218 w
    have hfe : ∀ k, (f ∘ e.symm) k ∈ Φ ∧ X.MatrixLinearNs2364 E w ((f ∘ e.symm) k) := fun k => hf (e.symm k)
    have zmodDef_48 : X.z.val (abelianHeightsDef_608 u f) = c * X.z.val (abelianHeightsDef_608 v (f ∘ e.symm)) := by
      rw [matrix_det_eq_of_sum_lem_4 u v e C hC f, artin_galois_mem_lem_24 X.z h_det_hyp_18 (hAv _ fun k => (hfe k).1)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hfv, zmodDef_48, matrix_linear_eq_of_prime_lem_30 card_le_lem_860]
      exact mul_le_mul_of_nonneg_left ((h_step_hyp_62280 w).2.2 _ hfe) (prime_le_lem_68 card_le_lem_860 w c)
    · rw [hfv, zmodDef_48, h0, zero_mul, prime_eq_zero_lem_30 card_le_lem_860] at hlt
      exact lt_irrefl _ hlt
  have hc0 : c ≠ 0 := (hlocal none).2
  obtain ⟨h_fin_place_supp_eq_hyp_10, h_step_hyp_54984, -⟩ := card_le_lem_860.2.2 c hc0
  have hle : (fun w => Real.log (X.IsMatrixDetPrimeMemPred E Φ u w)) ≤
      fun w => Real.log (padicNormAbsPrimeDef w c) + Real.log (X.IsMatrixDetPrimeMemPred E Φ v w) := fun w => by
    dsimp only
    rw [← Real.log_mul (prime_eq_zero_lem_24 card_le_lem_860 w hc0).ne' (h_step_hyp_62280 w).1.ne']
    exact Real.log_le_log (h_step_hyp_10218 w).1 (hlocal w).1
  calc X.convex_measure_eq_lem_7024 E Φ u = ∑ᶠ w, Real.log (X.IsMatrixDetPrimeMemPred E Φ u w) := rfl
    _ ≤ ∑ᶠ w, (Real.log (padicNormAbsPrimeDef w c) + Real.log (X.IsMatrixDetPrimeMemPred E Φ v w)) :=
        finsum_le_finsum h_step_hyp_38710 ((h_fin_place_supp_eq_hyp_10.union h_step_hyp_31584).subset (Function.support_add _ _)) hle
    _ = ∑ᶠ w, Real.log (padicNormAbsPrimeDef w c) + ∑ᶠ w, Real.log (X.IsMatrixDetPrimeMemPred E Φ v w) := finsum_add_distrib h_fin_place_supp_eq_hyp_10 h_step_hyp_31584
    _ = X.convex_measure_eq_lem_7024 E Φ v := by rw [h_step_hyp_54984, zero_add]; rfl

theorem matrix_linear_eq_lem_8820 : IsMatrixLinearEqPred874 := by
  intro card_le_lem_860 expansion G G' h_step_hyp_40434 sizes values IsAbsProdExistsPred4 X E Φ g κ _ _ v J hX hΦ core_arithmetic_eq_lem_15176
  obtain ⟨-, h1, h2, h3⟩ := matrix_linear_lt_of_prime_lem_6 card_le_lem_860 expansion h_step_hyp_40434 sizes values IsAbsProdExistsPred4 X E Φ g v J hX hΦ core_arithmetic_eq_lem_15176
  refine ⟨h1, h2, h3, fun κ' _ _ v' hv' h_mem_hyp_2074 => le_antisymm ?_ ?_⟩
  · exact log_card_le_of_matrix_lem_8 card_le_lem_860 expansion h_step_hyp_40434 sizes values IsAbsProdExistsPred4 X E Φ g v v' J hX hΦ core_arithmetic_eq_lem_15176 hv' h_mem_hyp_2074
  · exact log_card_le_of_matrix_lem_8 card_le_lem_860 expansion h_step_hyp_40434 sizes values IsAbsProdExistsPred4 X E Φ g v' v J hX hΦ hv' core_arithmetic_eq_lem_15176 h_mem_hyp_2074.symm

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
