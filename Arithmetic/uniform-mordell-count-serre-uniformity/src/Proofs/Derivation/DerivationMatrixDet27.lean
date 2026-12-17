module
public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.Derivation.DerivationMatrixDet40
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195 AuxNs1230)
open aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937 (det_eq_of_matrix_lem_29 det_lem_55 aux_lem_585 aux_lem_530 aux_lem_319 aux_sym_290 aux_sym_63)
open Fintype (card)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : aux_sym_9536 g y x) : aux_sym_9536 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans hgh, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩, he⟩

private theorem aux_le_lem_7899 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem aux_lem_20275 {X : AuxStruct121} {g h e e' : ℕ} {J : ℝ} (hgh : g ≤ h) (he : e' ≤ e)
    (hX : X.AuxNs1374 g e J) : X.AuxNs1374 h e' J := by
  obtain ⟨hS, hT, h_step_16026, hG⟩ := hX
  have aux_sym_5952 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_step_16026.1
  have h_step_12783 : (g : ℝ) ≤ h := Nat.cast_le.2 hgh
  have aux_sym_7719 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  unfold AuxStruct121.AuxNs32 at hS
  refine ⟨?_, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_step_12783 aux_sym_5952),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_step_12783 aux_sym_5952)⟩,
    ⟨aux_sym_7719.trans h_step_16026.1, fun k => le_trans (mul_le_mul_of_nonneg_right aux_sym_7719 (aux_le_lem_7899 _)) (h_step_16026.2 k)⟩,
    fun f hf => hG f (aux_sym_10705 he hf)⟩
  exact ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hgh, fun j => aux_sym_10705 hgh (hS.size.1 j),
    fun l => aux_sym_10705 hgh (hS.size.2.1 l), fun i => aux_sym_10705 hgh (hS.size.2.2 i)⟩

private theorem matrix_det_ne_zero_of_derivation_lem_3 (expansion : intermediateFieldDerivationSumDef_2) (X : AuxStruct121) {κ : Type} [Fintype κ]
    [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} (h0 : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hli : LinearIndependent X.K v) :
    ∃ σ : κ → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix κ (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have aux_sym_10077 : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j, ∑ a, c a * v a (X.T j) = 0 := fun j => by
      have := congrFun hc j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, c a • v a) = 0 := by
      have h_step_51736 : ∀ x ∈ X.κ, (∑ a, c a • v a) x = 0 := fun x hx => by
        rw [aux_sym_5167.V.aux_sym_6479.aux_sym_66.aux_sym_116.sum_eq_of_derivation_lem_32]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, h0 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ h_step_51736]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [aux_sym_5167.V.aux_sym_6479.aux_sym_66.aux_sym_116.sum_eq_of_derivation_lem_32]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [hcj j, zero_smul]
    exact Fintype.linearIndependent_iff.1 hli c hE
  have hr : V.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card aux_sym_10077]
  obtain ⟨ι', p, hp, h_step_26873, h_step_21558⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : card ι' = card κ := by
    rw [← finrank_span_eq_card h_step_21558, h_step_26873, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : κ ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (h_step_21558.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private def auxDef_6836 (X : AuxStruct121) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

private def auxDef_10662 (X : AuxStruct121) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

private theorem mem_of_finset_lem_95 (X : AuxStruct121) {g : ℕ} {Φ : Finset X.K} (hΦ : X.AuxNs2493 g Φ) (m : Fin 3)
    (j : Fin X.s) : auxDef_6836 X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2.2 j).1
  | 1 => exact (hΦ.2.2 j).2.1
  | 2 => exact (hΦ.2.2 j).2.2

private theorem ne_zero_of_finset_lem_27 (X : AuxStruct121) {g : ℕ} {Φ : Finset X.K} (hΦ : X.AuxNs2493 g Φ) (m : Fin 3)
    (j : Fin X.s) : auxDef_10662 X m j ≠ 0 := by
  have h0 := hΦ.2.1 _ (hΦ.2.2 j).1
  have h1 := hΦ.2.1 _ (hΦ.2.2 j).2.1
  have h2 := hΦ.2.1 _ (hΦ.2.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

private theorem eq_of_derivation_lem_129 (X : AuxStruct121) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (auxDef_6836 X m j) / auxDef_6836 X m j = auxDef_10662 X m j * d (X.T j) := by
  match m with
  | 0 => simp [auxDef_6836, auxDef_10662, div_eq_inv_mul]
  | 1 => simp [auxDef_6836, auxDef_10662, div_eq_inv_mul]
  | 2 =>
    simp only [auxDef_6836, auxDef_10662, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

private theorem ne_zero_of_derivation_matrix_lem_3 (X : AuxStruct121) {g : ℕ} {Φ : Finset X.K} (hΦ : X.AuxNs2493 g Φ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} {σ : κ → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : κ → Fin 3) :
    aux_sym_7846 v (fun k => auxDef_6836 X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (auxDef_6836 X (ch k) (σ k)) / auxDef_6836 X (ch k) (σ k)) =
      Matrix.of fun a k => auxDef_10662 X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact eq_of_derivation_lem_129 X (v a) _ _
  rw [aux_sym_7846, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ne_zero_of_finset_lem_27 X hΦ _ _) hσ

private theorem exists_of_option_lem_3 (X : AuxStruct121) (E : Finset Nat.Primes) (w : Option Nat.Primes) (j : Fin X.s)
    (h1 : X.z.val (1 + X.T j) = 1 + X.z.val (X.T j))
    (h2 : X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹) :
    ∃ m : Fin 3, X.aux_sym_9047 E w (auxDef_6836 X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases aux_sym_5167.V.aux_sym_6479.aux_sym_66.aux_sym_116.aux_sym_10670 q (X.z.val (X.T j)) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [aux_sym_5179, auxDef_6836, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [aux_sym_5179, auxDef_6836, h1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [aux_sym_5179, auxDef_6836, h2, h']

open Classical in
private def derivationFinsetOptionDef_2 (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) (F : κ → Φ) : ℝ :=
  aux_sym_5179 w (if ∀ k, X.aux_sym_9047 E w (F k) then X.z.val (aux_sym_7846 v fun k => (F k : X.K)) else 0)

open Classical in
private theorem i_sup_eq_of_derivation_finset_lem (aux_sym_7738 : AuxNs1230) (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    [Fintype κ] [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes)
    (hA : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A) :
    X.finsetOptionDef_6 E Φ v w = ⨆ F : κ → Φ, derivationFinsetOptionDef_2 X E Φ v w F := by
  simp only [AuxStruct121.finsetOptionDef_6, aux_sym_219]
  refine iSup_congr fun F => ?_
  rw [aux_sym_7738.1, derivationFinsetOptionDef_2]
  congr 1
  split_ifs with h
  · rw [aux_sym_7846, det_eq_of_matrix_lem_29 X.z (Matrix.of fun a k => v a (F k) / F k) (fun a k => hA a _ (F k).2),
      ← Matrix.det_transpose (Matrix.map _ _)]
    congr 1
    ext b a
    simp [h b, AuxStruct121.row]
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]

private theorem le_of_option_lem_13 (aux_sym_7738 : AuxNs1230) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ aux_sym_5179 w x := by
  rw [← aux_sym_7738.1]
  exact AbsoluteValue.nonneg _ _

private theorem eq_of_option_lem_42 (aux_sym_7738 : AuxNs1230) (w : Option Nat.Primes) (x y : ℚ) :
    aux_sym_5179 w (x * y) = aux_sym_5179 w x * aux_sym_5179 w y := by
  rw [← aux_sym_7738.1, ← aux_sym_7738.1, ← aux_sym_7738.1, map_mul]

private theorem lt_of_option_lem_5 (aux_sym_7738 : AuxNs1230) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < aux_sym_5179 w x := by
  rw [← aux_sym_7738.1]
  exact (aux_sym_195 w).pos hx

private theorem eq_zero_of_option_lem_6 (aux_sym_7738 : AuxNs1230) (w : Option Nat.Primes) : aux_sym_5179 w 0 = 0 := by
  rw [← aux_sym_7738.1]
  exact map_zero _

private theorem log_ne_zero_of_derivation_finset_lem (aux_sym_7738 : AuxNs1230) (expansion : intermediateFieldDerivationSumDef_2) {G G' : ℕ → ℕ}
    (h_step_35702 : Lift G G') (sizes : AuxNs32.AuxNs263 G) (values : AuxNs1781 G) (aux_sym_4798 : derivationDef_119 G) (X : AuxStruct121)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (J : ℝ) (hX : X.AuxNs1374 g (G' g) J) (hΦ : X.AuxNs2493 g Φ)
    (aux_sym_6589 : X.AuxNs670 g v) :
    (∀ f : κ → X.K, (∀ k, f k ∈ Φ) → aux_sym_7846 v f ∈ X.z.A) ∧
    (∀ w, 0 < X.finsetOptionDef_6 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k)) ∧ aux_sym_7846 v f ≠ 0 ∧
        X.finsetOptionDef_6 E Φ v w = aux_sym_5179 w (X.z.val (aux_sym_7846 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k)) → aux_sym_5179 w (X.z.val (aux_sym_7846 v f)) ≤
        X.finsetOptionDef_6 E Φ v w) ∧
    (Function.support fun w => Real.log (X.finsetOptionDef_6 E Φ v w)).Finite ∧ |X.aux_sym_10069 E Φ v| ≤ G' g * J := by
  classical
  have hG : aux_sym_8606 G := h_step_35702.1
  have aux_sym_5952 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hX.2.2.1.1
  have hS : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX.1
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_step_46564 : card κ ≤ X.s := (aux_sym_4798 X g κ v hX.1 aux_sym_6589).1
  let B : AuxNs1828 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have hentry : ∀ a, ∀ f ∈ Φ, aux_sym_9536 (G^[3] g) X.y (v a f / f) := by
    intro a f hf
    have aux_sym_706 : aux_sym_9536 g X.y f := hΦ.1.2 f hf
    have hf1 : aux_sym_9536 (G g) X.y f := aux_sym_10705 (hG.aux_sym_117 g).le aux_sym_706
    have hd : aux_sym_9536 (G g) X.y (v a f) := (aux_sym_4798 X g κ v hX.1 aux_sym_6589).2.1 a f aux_sym_706
    have hi : aux_sym_9536 (G (G g)) X.y f⁻¹ := (sizes.1 B (G g) f f hf1 hf1).2.2.2.1
    have hd' : aux_sym_9536 (G (G g)) X.y (v a f) := aux_sym_10705 (hG.aux_sym_117 _).le hd
    rw [div_eq_mul_inv]
    exact (sizes.1 B (G (G g)) (v a f) f⁻¹ hd' hi).2.1
  have h_step_40564 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → aux_sym_9536 (G^[4] g) X.y (aux_sym_7846 v f) := fun f hf =>
    (sizes.2.1 B (G^[3] g) κ).2 (Matrix.of fun a k => v a (f k) / f k)
      ((h_step_46564.trans hsg).trans (hG.aux_sym_582 3 g)) fun a k => hentry a (f k) (hf k)
  have h_step_11608 : ∀ x, ∀ i ≤ 99, aux_sym_9536 (G^[i] g) X.y x → x ∈ X.z.A := fun x i hi hx =>
    hX.2.2.2 x (aux_sym_10705 (h_step_35702.le le_rfl hi) hx)
  have h_step_12885 : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A := fun a f hf =>
    h_step_11608 _ 3 (by norm_num) (hentry a f hf)
  have h_step_12302 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → aux_sym_7846 v f ∈ X.z.A := fun f hf =>
    h_step_11608 _ 4 (by norm_num) (h_step_40564 f hf)
  have h_step_52989 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_step_14730 : X.AuxNs1374 (G^[4] g) (G (G^[4] g)) J :=
    aux_lem_20275 (hG.aux_sym_582 4 g) (h_step_35702.le (le_of_eq h_step_52989) (by norm_num)) hX
  have aux_sym_1515 := (values X (G^[4] g) J).2 h_step_14730
  have hT : ∀ j, X.z.val (1 + X.T j) = 1 + X.z.val (X.T j) ∧
      X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹ := fun j => by
    have h_step_8167 := X.mem.2.2 j
    have aux_sym_4786 : X.z.val (X.T j) ≠ 0 :=
      (aux_sym_1515 _ (aux_sym_10705 (hG.aux_sym_582 4 g) (hΦ.1.2 _ (hΦ.2.2 j).1))).1 (hΦ.2.1 _ (hΦ.2.2 j).1)
    obtain ⟨h_step_2835, hiv⟩ := aux_sym_63 X.z X.isLocal h_step_8167 aux_sym_4786
    refine ⟨by rw [aux_lem_530 X.z X.z.A.one_mem h_step_8167, aux_lem_319], ?_⟩
    rw [aux_lem_530 X.z X.z.A.one_mem h_step_2835, aux_lem_319, hiv]
  obtain ⟨σ, hσ⟩ := matrix_det_ne_zero_of_derivation_lem_3 expansion X aux_sym_6589.1 aux_sym_6589.2.1
  have hpos : ∀ w, ∃ F : κ → Φ, (∀ k, X.aux_sym_9047 E w (F k)) ∧
      X.z.val (aux_sym_7846 v fun k => (F k : X.K)) ≠ 0 := fun w => by
    choose m hm using fun j => exists_of_option_lem_3 X E w j (hT j).1 (hT j).2
    have hf : ∀ k, auxDef_6836 X (m (σ k)) (σ k) ∈ Φ := fun k => mem_of_finset_lem_95 X hΦ _ _
    exact ⟨fun k => ⟨auxDef_6836 X (m (σ k)) (σ k), hf k⟩, fun k => hm _,
      (aux_sym_1515 _ (h_step_40564 _ hf)).1 (ne_zero_of_derivation_matrix_lem_3 X hΦ hσ fun k => m (σ k))⟩
  have hvol := fun w => i_sup_eq_of_derivation_finset_lem aux_sym_7738 X E Φ v w h_step_12885
  have hbdd : ∀ w, BddAbove (Set.range (derivationFinsetOptionDef_2 X E Φ v w)) := fun w => (Set.finite_range _).bddAbove
  have aux_sym_2099 : ∀ w (F : κ → Φ), (∀ k, X.aux_sym_9047 E w (F k)) →
      derivationFinsetOptionDef_2 X E Φ v w F = aux_sym_5179 w (X.z.val (aux_sym_7846 v fun k => (F k : X.K))) := fun w F h => by
    simp only [derivationFinsetOptionDef_2, h, implies_true, ↓reduceIte]
  have hlocal : ∀ w, 0 < X.finsetOptionDef_6 E Φ v w ∧ ∃ F : κ → Φ, (∀ k, X.aux_sym_9047 E w (F k)) ∧
      X.z.val (aux_sym_7846 v fun k => (F k : X.K)) ≠ 0 ∧
      X.finsetOptionDef_6 E Φ v w = aux_sym_5179 w (X.z.val (aux_sym_7846 v fun k => (F k : X.K))) := fun w => by
    obtain ⟨F₀, hF₀, h_step_52465⟩ := hpos w
    have hlt : 0 < X.finsetOptionDef_6 E Φ v w := by
      rw [hvol w]
      exact lt_of_lt_of_le (by rw [aux_sym_2099 w F₀ hF₀]; exact lt_of_option_lem_5 aux_sym_7738 w h_step_52465) (le_ciSup (hbdd w) F₀)
    refine ⟨hlt, ?_⟩
    have : Nonempty (κ → Φ) := ⟨F₀⟩
    obtain ⟨F, hF⟩ := exists_eq_ciSup_of_finite (f := derivationFinsetOptionDef_2 X E Φ v w)
    have h_step_33782 : X.finsetOptionDef_6 E Φ v w = derivationFinsetOptionDef_2 X E Φ v w F := by rw [hvol w, hF]
    have hFa : ∀ k, X.aux_sym_9047 E w (F k) := by
      by_contra hn
      have h0 : derivationFinsetOptionDef_2 X E Φ v w F = 0 := by simp only [derivationFinsetOptionDef_2, hn, ↓reduceIte, eq_zero_of_option_lem_6 aux_sym_7738]
      rw [h_step_33782, h0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨F, hFa, fun h0 => ?_, by rw [h_step_33782, aux_sym_2099 w F hFa]⟩
    rw [h_step_33782, aux_sym_2099 w F hFa, h0, eq_zero_of_option_lem_6 aux_sym_7738] at hlt
    exact lt_irrefl _ hlt
  have h_step_38280 : ∀ w, 0 < X.finsetOptionDef_6 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k)) ∧
      aux_sym_7846 v f ≠ 0 ∧ X.finsetOptionDef_6 E Φ v w = aux_sym_5179 w (X.z.val (aux_sym_7846 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k)) → aux_sym_5179 w (X.z.val (aux_sym_7846 v f)) ≤
        X.finsetOptionDef_6 E Φ v w := fun w => by
    obtain ⟨hlt, F, hFa, hF0, h_step_33782⟩ := hlocal w
    refine ⟨hlt, ⟨fun k => F k, fun k => ⟨(F k).2, hFa k⟩, fun h0 => hF0 (by rw [h0, aux_sym_290]), h_step_33782⟩, ?_⟩
    intro f hf
    rw [hvol w]
    refine le_ciSup_of_le (hbdd w) (fun k => ⟨f k, (hf k).1⟩) ?_
    rw [aux_sym_2099 w _ fun k => (hf k).2]
  let N : Finset (κ → Φ) := Finset.univ.filter fun F => X.z.val (aux_sym_7846 v fun k => (F k : X.K)) ≠ 0
  obtain ⟨hfin, hsum, hbound⟩ := aux_sym_5167.V.aux_sym_6479.aux_sym_66.aux_sym_116.log_sum_le_of_finset_lem_43 N
    (fun w => X.finsetOptionDef_6 E Φ v w) (fun _ => 1) (fun w => X.finsetOptionDef_6 E Φ v w)
    (fun F w => aux_sym_5179 w (X.z.val (aux_sym_7846 v fun k => (F k : X.K))))
    (fun F => 2 * ht (X.z.val (aux_sym_7846 v fun k => (F k : X.K))))
    (fun w => (one_mul _).symm) (fun _ => one_pos) (fun w => (hlocal w).1)
    (fun w => by
      obtain ⟨-, F, -, hF0, h_step_33782⟩ := hlocal w
      exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF0⟩, h_step_33782⟩)
    (by simp) (by simp)
    (fun F hF => (aux_sym_7738.2.2 _ (Finset.mem_filter.1 hF).2).1)
    (fun F hF => (aux_sym_7738.2.2 _ (Finset.mem_filter.1 hF).2).2.2)
  refine ⟨h_step_12302, h_step_38280, hfin, ?_⟩
  have hx : card (κ → Φ) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact hG.aux_sym_32 (i := 0) hΦ.1.1 (h_step_46564.trans hsg)
  have h2 : 2 ≤ G^[5] g := by have := hG.aux_le_lem_9459 5 g; omega
  have aux_sym_8200 : card (κ → Φ) * (2 * G^[5] g) ≤ G' g :=
    h_step_35702.le (hG.aux_sym_351 (i := 6) (hG.up hx (by norm_num)) (hG.aux_sym_351 (i := 5) h2 le_rfl)) (by norm_num)
  have h_step_43670 : ∀ F ∈ N, 2 * ht (X.z.val (aux_sym_7846 v fun k => (F k : X.K))) ≤ 2 * ((G^[5] g : ℕ) * J) := by
    intro F _
    have := (aux_sym_1515 _ (h_step_40564 _ fun k => (F k).2)).2.1
    rw [h_step_52989] at this
    linarith
  calc |X.aux_sym_10069 E Φ v| = |∑ᶠ w, Real.log (X.finsetOptionDef_6 E Φ v w)| := rfl
    _ ≤ ∑ F ∈ N, 2 * ht (X.z.val (aux_sym_7846 v fun k => (F k : X.K))) := hbound
    _ ≤ ∑ F ∈ N, 2 * ((G^[5] g : ℕ) * J) := Finset.sum_le_sum h_step_43670
    _ = N.card * (2 * ((G^[5] g : ℕ) * J)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ card (κ → Φ) * (2 * ((G^[5] g : ℕ) * J)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ N)
    _ = ((card (κ → Φ) * (2 * G^[5] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_8200) aux_sym_5952

private theorem matrix_det_eq_of_derivation_lem_7 {K : Type} [Field K] [CharZero K] {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (u : κ' → Derivation ℚ K K) (v : κ → Derivation ℚ K K) (e : κ' ≃ κ)
    (C : κ' → κ → K) (hC : ∀ a', ∑ a, C a' a • v a = u a') (f : κ' → K) :
    aux_sym_7846 u f = (Matrix.of fun a' b' => C a' (e b')).det * aux_sym_7846 v (f ∘ e.symm) := by
  have hM : (Matrix.of fun a' i => u a' (f i) / f i) =
      (Matrix.of fun a' b' => C a' (e b')) * Matrix.of fun b' i => v (e b') (f i) / f i := by
    ext a' i
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hC a', aux_sym_5167.V.aux_sym_6479.aux_sym_66.aux_sym_116.sum_eq_of_derivation_lem_32, Finset.sum_div]
    refine (Fintype.sum_equiv e _ _ fun b' => ?_).symm
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  have hN : (Matrix.of fun b' i => v (e b') (f i) / f i).det = aux_sym_7846 v (f ∘ e.symm) := by
    rw [aux_sym_7846, ← Matrix.det_submatrix_equiv_self e.symm (Matrix.of fun b' i => v (e b') (f i) / f i)]
    congr 1
    ext a k
    simp
  rw [aux_sym_7846, hM, Matrix.det_mul, hN]

private theorem aux_le_lem_2273 (aux_sym_7738 : AuxNs1230) (expansion : intermediateFieldDerivationSumDef_2) {G G' : ℕ → ℕ}
    (h_step_35702 : Lift G G') (sizes : AuxNs32.AuxNs263 G) (values : AuxNs1781 G) (aux_sym_4798 : derivationDef_119 G) (X : AuxStruct121)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (u : κ' → Derivation ℚ X.K X.K) (J : ℝ)
    (hX : X.AuxNs1374 g (G' g) J) (hΦ : X.AuxNs2493 g Φ) (aux_sym_6589 : X.AuxNs670 g v) (hu : X.AuxNs670 g u)
    (h_step_26873 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    X.aux_sym_10069 E Φ u ≤ X.aux_sym_10069 E Φ v := by
  classical
  obtain ⟨hAv, h_step_55136, h_step_27853, -⟩ := log_ne_zero_of_derivation_finset_lem aux_sym_7738 expansion h_step_35702 sizes values aux_sym_4798 X E Φ g v J hX hΦ aux_sym_6589
  obtain ⟨-, h_step_8996, h_step_34187, -⟩ := log_ne_zero_of_derivation_finset_lem aux_sym_7738 expansion h_step_35702 sizes values aux_sym_4798 X E Φ g u J hX hΦ hu
  have hcard : card κ' = card κ := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) h_step_26873
    simp only [finrank_span_eq_card hu.2.1, finrank_span_eq_card aux_sym_6589.2.1] at h
    exact h
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  have hmem : ∀ a', ∃ c : κ → X.K, ∑ a, c a • v a = u a' := fun a' =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (h_step_26873 ▸ Submodule.subset_span ⟨a', rfl⟩)
  choose C hC using hmem
  have h_step_18535 : ∀ a' a, aux_sym_9536 (G g) X.y (C a' a) := fun a' =>
    (aux_sym_4798 X g κ v hX.1 aux_sym_6589).2.2.1 (C a') fun i => by rw [hC a']; exact hu.2.2 a' i
  have hCA : ∀ a' a, C a' a ∈ X.z.A := fun a' a =>
    hX.2.2.2 _ (aux_sym_10705 (h_step_35702.le (i := 1) le_rfl (by norm_num)) (h_step_18535 a' a))
  have h_step_8530 := det_lem_55 X.z (Matrix.of fun a' b' => C a' (e b')) fun a' b' => hCA a' (e b')
  set c : ℚ := X.z.val (Matrix.of fun a' b' => C a' (e b')).det with hc
  have hlocal : ∀ w, X.finsetOptionDef_6 E Φ u w ≤ aux_sym_5179 w c * X.finsetOptionDef_6 E Φ v w ∧ c ≠ 0 := fun w => by
    obtain ⟨hlt, ⟨f, hf, -, hfv⟩, -⟩ := h_step_8996 w
    have hfe : ∀ k, (f ∘ e.symm) k ∈ Φ ∧ X.aux_sym_9047 E w ((f ∘ e.symm) k) := fun k => hf (e.symm k)
    have aux_sym_1515 : X.z.val (aux_sym_7846 u f) = c * X.z.val (aux_sym_7846 v (f ∘ e.symm)) := by
      rw [matrix_det_eq_of_derivation_lem_7 u v e C hC f, aux_lem_585 X.z h_step_8530 (hAv _ fun k => (hfe k).1)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hfv, aux_sym_1515, eq_of_option_lem_42 aux_sym_7738]
      exact mul_le_mul_of_nonneg_left ((h_step_55136 w).2.2 _ hfe) (le_of_option_lem_13 aux_sym_7738 w c)
    · rw [hfv, aux_sym_1515, h0, zero_mul, eq_zero_of_option_lem_6 aux_sym_7738] at hlt
      exact lt_irrefl _ hlt
  have hc0 : c ≠ 0 := (hlocal none).2
  obtain ⟨h_step_54472, h_step_48676, -⟩ := aux_sym_7738.2.2 c hc0
  have hle : (fun w => Real.log (X.finsetOptionDef_6 E Φ u w)) ≤
      fun w => Real.log (aux_sym_5179 w c) + Real.log (X.finsetOptionDef_6 E Φ v w) := fun w => by
    dsimp only
    rw [← Real.log_mul (lt_of_option_lem_5 aux_sym_7738 w hc0).ne' (h_step_55136 w).1.ne']
    exact Real.log_le_log (h_step_8996 w).1 (hlocal w).1
  calc X.aux_sym_10069 E Φ u = ∑ᶠ w, Real.log (X.finsetOptionDef_6 E Φ u w) := rfl
    _ ≤ ∑ᶠ w, (Real.log (aux_sym_5179 w c) + Real.log (X.finsetOptionDef_6 E Φ v w)) :=
        finsum_le_finsum h_step_34187 ((h_step_54472.union h_step_27853).subset (Function.support_add _ _)) hle
    _ = ∑ᶠ w, Real.log (aux_sym_5179 w c) + ∑ᶠ w, Real.log (X.finsetOptionDef_6 E Φ v w) := finsum_add_distrib h_step_54472 h_step_27853
    _ = X.aux_sym_10069 E Φ v := by rw [h_step_48676, zero_add]; rfl

theorem aux_lem_20716 : auxDef_6389 := by
  intro aux_sym_7738 expansion G G' h_step_35702 sizes values aux_sym_4798 X E Φ g κ _ _ v J hX hΦ aux_sym_6589
  obtain ⟨-, h1, h2, h3⟩ := log_ne_zero_of_derivation_finset_lem aux_sym_7738 expansion h_step_35702 sizes values aux_sym_4798 X E Φ g v J hX hΦ aux_sym_6589
  refine ⟨h1, h2, h3, fun κ' _ _ v' hv' h_step_26873 => le_antisymm ?_ ?_⟩
  · exact aux_le_lem_2273 aux_sym_7738 expansion h_step_35702 sizes values aux_sym_4798 X E Φ g v v' J hX hΦ aux_sym_6589 hv' h_step_26873
  · exact aux_le_lem_2273 aux_sym_7738 expansion h_step_35702 sizes values aux_sym_4798 X E Φ g v' v J hX hΦ hv' aux_sym_6589 h_step_26873.symm

end aux_sym_5167.V.AuxNs1934.aux_sym_66
