module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldMvpolyLog6
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation22

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 Real

section Value
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_7242.aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

private theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_7242.aux_sym_6400 z z.A.one_mem]
  exact map_one z.φ

private theorem aux_lem_530 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [aux_sym_7242.aux_sym_6400 z ha, aux_sym_7242.aux_sym_6400 z hc, aux_sym_7242.aux_sym_6400 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem aux_eq_lem_77 {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [aux_sym_7242.aux_sym_6400 z ha, aux_sym_7242.aux_sym_6400 z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem aux_lem_14696 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, aux_sym_7242.aux_sym_6400 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (aux_sym_7242.aux_sym_6400 z (hf i)).symm

private theorem aux_eq_lem_12045 {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← aux_sym_7242.aux_lem_585 z ha hai, mul_inv_cancel₀ h0, aux_lem_319]

end Value

section Norms
variable (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
include hL

private theorem norm_eq_lem_7 : w.norm 1 = 1 := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h := ((hL F).1 w 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem aux_lem_467 (x y : F) : w.norm (x * y) = w.norm x * w.norm y := ((hL F).1 w x y).1

private theorem norm_eq_lem (x : F) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← aux_lem_467 hL, neg_mul_neg, one_mul, norm_eq_lem_7 hL]
  have h0 : 0 ≤ w.norm (-1) := ((hL F).1 w (-1) 0).2.2.1
  have hm : w.norm (-1) = 1 := by nlinarith
  rw [neg_eq_neg_one_mul, aux_lem_467 hL, hm, one_mul]

private theorem norm_prod_eq_lem {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  let φ : F →* ℝ := { toFun := w.norm, map_one' := norm_eq_lem_7 hL w, map_mul' := aux_lem_467 hL w }
  exact map_prod φ f Finset.univ

private theorem aux_le_lem_6726 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

private theorem aux_lem_10955 (N : ℕ+) (k : ℕ) : w.bound (N ^ k) = w.bound N ^ k := by
  induction k with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    have h1 : 1 ≤ w.bound 1 := ((hL F).2.1 w 1 1).1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, ((hL F).2.1 w _ N).2.1, ih, pow_succ]

private theorem norm_eq_lem_139 (h2 : w.bound 2 = 1) {y : F} (hy : w.norm y < 1) : w.norm (1 + y) = 1 := by
  have hu : ∀ a c : F, w.norm (a + c) ≤ max (w.norm a) (w.norm c) := fun a c => by
    have h := ((hL F).1 w a c).2.2.2.2
    rwa [h2, one_mul] at h
  refine le_antisymm ((hu 1 y).trans (by rw [norm_eq_lem_7 hL]; exact max_le le_rfl hy.le)) ?_
  have h := hu (1 + y) (-y)
  rw [add_neg_cancel_right, norm_eq_lem_7 hL, norm_eq_lem hL] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

end Norms

private theorem aux_lem_20107 (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem log_le_lem_820 {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem le_of_number_field_lem_21 {F ι : Type} [Field F] [NumberField F] (hL : AuxNs1230) (w : aux_sym_9762 F) (u : ι → F) :
    0 ≤ normDef_23 w u ∧ normDef_23 w u ≤ w.aux_sym_4393 := by
  have h0 : 0 ≤ w.aux_sym_4393 := ((hL F).2.1 w 1 1).2.2.1
  unfold normDef_23
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def auxDef_11115 {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private def auxDef_10418 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    AuxNs1828 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem aux_lem_21874 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) (l : Fin P.n) (c : Fin 3) :
    aux_sym_9536 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ aux_sym_9536 (G^[2] g) (P.x ∘ T) (AuxNs4047.auxDef_12486 (P.x (T l)) c) ∧
      aux_sym_9536 (G^[3] g) (P.x ∘ T) (AuxNs4047.auxDef_12486 (P.x (T l)) c)⁻¹ := by
  let E := auxDef_10418 P T hP.2.1
  have hτ : aux_sym_9536 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hS.1 E g _ _ hτ hτ
  have hinv : aux_sym_9536 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : aux_sym_9536 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_step_47354 : g ≤ G g := (hG.aux_sym_117 g).le
  have aux_sym_7803 : G^[2] g = G (G g) := rfl
  have aux_sym_7114 : G^[3] g = G (G (G g)) := rfl
  have hu : aux_sym_9536 (G^[2] g) E.y (AuxNs4047.auxDef_12486 (P.x (T l)) c) := by
    rw [aux_sym_7803]
    have ha := (hS.1 E (G g) _ _ h1 (aux_sym_7242.aux_sym_10705 h_step_47354 hτ)).1
    have hb := (hS.1 E (G g) _ _ h1 hinv).1
    have hc := aux_sym_7242.aux_sym_10705 (h_step_47354.trans (hG.aux_sym_117 (G g)).le) hτ
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  rw [aux_sym_7114]
  exact (hS.1 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem log_le_of_number_field_lem_7 (hL : AuxNs1230) {K F : Type} [Field K] [Field F] [NumberField F]
    (z : AuxStruct13 K F) (w : aux_sym_9762 F) (h2 : w.bound 2 = 1) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, w.norm (z.val (AuxNs4047.auxDef_12486 x c)) = 1 ∧ auxDef_11115 x c ∈ z.A ∧
      0 < w.norm (z.val (auxDef_11115 x c)) ∧ -log (w.norm (z.val (auxDef_11115 x c))) ≤ 2 * log⁺ (w.norm (z.val x)) := by
  have aux_sym_3753 : w.norm (z.val 1) = 1 := by rw [aux_lem_319, norm_eq_lem_7 hL]
  have aux_sym_7039 : 0 ≤ log⁺ (w.norm (z.val x)) := posLog_nonneg
  have hn : w.norm (z.val x) * w.norm (z.val x⁻¹) = 1 := by
    rw [← aux_lem_467 hL, aux_eq_lem_12045 z hx hxi hx0, norm_eq_lem_7 hL]
  rcases lt_trichotomy (w.norm (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show auxDef_11115 x 1 = 1 from rfl, aux_sym_3753]; norm_num, ?_⟩
    · change w.norm (z.val (1 + x)) = 1
      rw [aux_lem_530 z z.A.one_mem hx, aux_lem_319]
      exact norm_eq_lem_139 hL w h2 h
    · rw [show auxDef_11115 x 1 = 1 from rfl, aux_sym_3753, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show auxDef_11115 x 0 = 1 from rfl, aux_sym_3753]; norm_num, ?_⟩
    rw [show auxDef_11115 x 0 = 1 from rfl, aux_sym_3753, log_one]; linarith
  · have hpos : 0 < w.norm (z.val x) := zero_lt_one.trans h
    have hi : w.norm (z.val x⁻¹) = (w.norm (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have aux_sym_5033 : w.norm (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : auxDef_11115 x 2 = -(x⁻¹ * x⁻¹) := by simp [auxDef_11115, sq]
    have aux_sym_875 : w.norm (z.val (auxDef_11115 x 2)) = (w.norm (z.val x))⁻¹ * (w.norm (z.val x))⁻¹ := by
      rw [hf, aux_eq_lem_77 z (z.A.mul_mem hxi hxi), norm_eq_lem hL, aux_sym_7242.aux_lem_585 z hxi hxi, aux_lem_467 hL, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [aux_sym_875]; positivity, ?_⟩
    · change w.norm (z.val (1 + x⁻¹)) = 1
      rw [aux_lem_530 z z.A.one_mem hxi, aux_lem_319]
      exact norm_eq_lem_139 hL w h2 aux_sym_5033
    · rw [aux_sym_875, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_lem_820 (x := w.norm (z.val x))
      linarith

private theorem prod_lem_16 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : aux_sym_8946.auxDef_5423 P T)
    (c : Fin P.n → Fin 3) : P.aux_sym_10671 (fun l => AuxNs4047.auxDef_12486 (P.x (T l)) (c l)) =
      ∏ l, auxDef_11115 (P.x (T l)) (c l) * (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.aux_sym_10671, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [AuxNs4047.eq_of_derivation_lem_700, hD i j]
  split_ifs with h
  · subst h; simp [auxDef_11115, div_eq_mul_inv]
  · simp

private theorem log_sum_le_of_number_field_lem_7 (hL : AuxNs1230) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) (hD : aux_sym_8946.auxDef_5423 P T) {F : Type} [Field F]
    [NumberField F] (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G^[3] g) (P.x ∘ T) z) (w : aux_sym_9762 F) (h2 : w.bound 2 = 1) :
    ∃ u : Fin P.n → P.K, AuxNs564 (G^[2] g) P T u ∧ (∀ l, w.norm (z.val (u l)) = 1) ∧
      0 < w.norm (z.val (P.aux_sym_10671 u)) ∧
        -log (w.norm (z.val (P.aux_sym_10671 u))) ≤ 2 * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := by
  have h_step_24585 : g ≤ G^[3] g := hG.aux_sym_582 3 g
  have h_step_41473 : G g ≤ G^[3] g := hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl
  have h_step_39880 : G^[2] g ≤ G^[3] g := hG.aux_sym_3857 (by norm_num) le_rfl
  have h_step_18860 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (aux_sym_7242.aux_sym_10705 h_step_24585 (hP.2.2.1 (T l)))
  have h_step_11830 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (aux_sym_7242.aux_sym_10705 h_step_41473 (aux_lem_21874 hG hS hP l 0).1)
  choose c hc using fun l => log_le_of_number_field_lem_7 hL z w h2 (h_step_18860 l) (h_step_11830 l) (P.x_ne (T l))
  have aux_sym_2965 := fun l => aux_lem_21874 hG hS hP l (c l)
  have h_step_33724 : ∀ l, AuxNs4047.auxDef_12486 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (aux_sym_7242.aux_sym_10705 h_step_39880 (aux_sym_2965 l).2.1)
  have h_step_9321 : ∀ l, (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (aux_sym_2965 l).2.2
  have h_step_28807 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
  have hu0 : ∀ l, AuxNs4047.auxDef_12486 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, aux_sym_290, h_step_28807] at h
    exact zero_ne_one h
  have hfA : ∀ l, auxDef_11115 (P.x (T l)) (c l) * (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (h_step_9321 l)
  have hnorm : w.norm (z.val (P.aux_sym_10671 fun l => AuxNs4047.auxDef_12486 (P.x (T l)) (c l))) =
      ∏ l, w.norm (z.val (auxDef_11115 (P.x (T l)) (c l))) := by
    rw [prod_lem_16 hD c, aux_lem_14696 z _ hfA, norm_prod_eq_lem hL]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [aux_sym_7242.aux_lem_585 z (hc l).2.1 (h_step_9321 l), aux_lem_467 hL]
    have hinv : w.norm (z.val (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))) *
        w.norm (z.val (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← aux_lem_467 hL, aux_eq_lem_12045 z (h_step_33724 l) (h_step_9321 l) (hu0 l), norm_eq_lem_7 hL]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < w.norm (z.val (P.aux_sym_10671 fun l => AuxNs4047.auxDef_12486 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => AuxNs4047.auxDef_12486 (P.x (T l)) (c l), ⟨fun l => (aux_sym_2965 l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, aux_sym_290, h_step_28807] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem log_le_lem_478 {β j B₀ B c Q : ℝ} (e : ℕ) (hB₀ : 0 < B₀) (h : 1 ≤ B₀ * (β * j ^ e))
    (hc : e * c + log B₀ ≤ log B + Q) : -log β ≤ e * (log j - c) + log B + Q := by
  have hpos : 0 < B₀ * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB₀.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [mul_sub]
  linarith

private theorem log_le_lem_250 {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [sub_zero]
  linarith

private theorem log_le_of_exp_lem {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (aux_sym_1391 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_step_34892 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) aux_sym_1391) h
  rw [log_mul (exp_pos _).ne' aux_sym_1391.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_lem_820
  rw [sub_zero]
  nlinarith

theorem aux_lem_13240 : auxDef_2109 := by
  intro hL G G' hG hS h_step_13420 hR g P T e s t b hreg F _ _ z w hz ht
  obtain ⟨hP, hD, hs, he, htS, h_step_23559, aux_sym_989, aux_sym_2075⟩ := hreg
  have h_step_52168 := hG.1
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have h_step_34859 : g ≤ G^[2] g := h_step_52168.aux_sym_582 2 g
  have h_step_44023 : g + 1 ≤ G^[2] g := by have := h_step_52168.aux_le_lem_9459 2 g; omega
  have h_step_35149 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hGG' : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
  have h3 : G^[3] g ≤ G' g := hG.le le_rfl (by norm_num)
  have hmul : (e + 1) * G (G^[2] g) ≤ G' g := by
    have h1 : e + 1 ≤ G^[3] g := by have := h_step_52168.aux_le_lem_9459 3 g; omega
    exact hG.le (h_step_52168.aux_sym_351 h1 h_step_35149.le) (by norm_num)
  have hB1 : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have h_step_47213 : ∀ {N N' : ℕ+}, (N : ℕ) ∣ N' → log (w.bound N) ≤ log (w.bound N') := fun h =>
    log_le_log (zero_lt_one.trans_le (hB1 _)) (aux_le_lem_6726 hL w h)
  have h_step_19011 : log (w.bound (aux_decl_18 (G g))) ≤ log (w.bound (aux_decl_18 (G' g))) :=
    h_step_47213 (Nat.factorial_dvd_factorial hGG')
  have h_step_32739 : log (w.bound (aux_decl_18 (G g))) ≤ log (w.bound (aux_decl_18 (G (G^[2] g)))) :=
    h_step_47213 (Nat.factorial_dvd_factorial (h_step_52168.1 h_step_34859))
  have hNB : (e + 1) * log (w.bound (aux_decl_18 (G (G^[2] g)))) ≤ log (w.bound (aux_decl_18 (G' g))) := by
    have h := h_step_47213 (N := aux_decl_18 (G (G^[2] g)) ^ (e + 1)) (N' := aux_decl_18 (G' g))
      (by rw [PNat.pow_coe]
          exact (aux_lem_20107 (G (G^[2] g)) (e + 1)).trans (Nat.factorial_dvd_factorial hmul))
    rw [aux_lem_10955 hL, log_pow] at h
    push_cast at h
    exact h
  have h_step_37414 : 0 ≤ log (w.bound (aux_decl_18 (G' g))) := log_nonneg (hB1 _)
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) (by positivity)
  obtain ⟨aux_sym_9707, i₀, hsA, h_step_46070, hA⟩ := h_step_13420 g P T s 1 e t (fun _ => b) hP hD hs hg he htS (fun _ => h_step_23559) ⟨0, aux_sym_989⟩
    (fun O hO hc => by obtain ⟨u, -, hu⟩ := aux_sym_2075 O hO hc; exact ⟨u, 0, hu⟩) F z w
    (fun f hf => hz f (aux_sym_7242.aux_sym_10705 hGG' hf)) (fun j => (ht j).trans (hB1 _))
  have hfin : (e : ℝ) * normDef_23 w (z.val ∘ aux_sym_9707) + log (w.bound (aux_decl_18 (G g))) ≤
      log (w.bound (aux_decl_18 (G' g))) +
        (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) →
      ∃ u, AuxNs564 (G' g) P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u)) + log (w.bound (aux_decl_18 (G' g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    fun hc => ⟨aux_sym_9707, ⟨fun l => aux_sym_7242.aux_sym_10705 hGG' (hsA l), h_step_46070⟩,
      log_le_lem_478 e (zero_lt_one.trans_le (hB1 _)) hA hc⟩
  have hΛ := le_of_number_field_lem_21 hL w (z.val ∘ aux_sym_9707)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  cases w with
  | inl v =>
    apply hfin
    have h0 : normDef_23 (Sum.inl v : aux_sym_9762 F) (z.val ∘ aux_sym_9707) = 0 := by simp [normDef_23, aux_sym_9762.aux_sym_4393]
    rw [h0]
    linarith
  | inr v =>
    by_cases hN : aux_sym_9762.bound (.inr v) (aux_decl_18 (G (G^[2] g))) = 1
    ·
      have h2 : aux_sym_9762.bound (.inr v) 2 = 1 := by
        refine le_antisymm ((aux_le_lem_6726 hL _ ?_).trans hN.le) (hB1 2)
        show 2 ∣ (G (G^[2] g)).factorial
        exact Nat.dvd_factorial two_pos (by have := h_step_52168.aux_sym_117 (G^[2] g); omega)
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_step_40198⟩ := log_sum_le_of_number_field_lem_7 hL h_step_52168 hS hP hD z
        (fun f hf => hz f (aux_sym_7242.aux_sym_10705 h3 hf)) (.inr v) h2
      have h_step_49076 : auxDef_6837 (G^[2] g) P T e t b := ⟨aux_sym_7242.aux_sym_9639 h_step_34859 hP, hD, hs.trans h_step_34859,
        he.trans h_step_34859, fun j => aux_sym_7242.aux_sym_10705 h_step_34859 (htS j), aux_sym_7242.aux_sym_10705 h_step_34859 h_step_23559, aux_sym_989, aux_sym_2075⟩
      obtain ⟨u', hF', hU', aux_sym_6598⟩ := hR (G^[2] g) (g + 1) P T e s t b u₀ trivial h_step_44023 h_step_49076 hF₀ F z v
        (fun f hf => hz f (aux_sym_7242.aux_sym_10705 (h_step_35149.le.trans h3) hf)) hN (fun j => ht j) hU₀
      have hc' : normDef_23 (Sum.inr v : aux_sym_9762 F) (z.val ∘ u') = 0 := by
        unfold normDef_23
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      have h_step_43978 : AuxNs564 (G' g) P T u' :=
        ⟨fun l => aux_sym_7242.aux_sym_10705 (h_step_35149.le.trans h3) (hF'.1 l), hF'.2⟩
      rcases aux_sym_6598 with h1 | h1
      · exact ⟨u', h_step_43978, by rw [hc']; exact log_le_lem_250 e h_step_37414 hQ h1⟩
      · by_cases h_step_34892 : log⁺ (aux_sym_9762.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (aux_sym_9762.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((g + 1 : ℕ) : ℝ) * aux_sym_9762.aux_sym_4393 (.inr v)
        · exact ⟨u', h_step_43978, by rw [hc']; exact log_le_of_exp_lem e (g + 1) h_step_37414 hQ hJ₀ h_step_40198 h1 h_step_34892⟩
        ·
          apply hfin
          have hg0 : (0 : ℝ) < g + 1 := by positivity
          have h_step_16731 : (e : ℝ) * aux_sym_9762.aux_sym_4393 (.inr v) ≤
              (log⁺ (aux_sym_9762.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (aux_sym_9762.norm (.inr v) (z.val (P.x (T l))))) / (g + 1) := by
            rw [le_div_iff₀ hg0]
            push_cast at h_step_34892
            nlinarith
          have aux_sym_7728 := mul_le_mul_of_nonneg_left hΛ.2 he0
          linarith
    ·
      apply hfin
      have aux_sym_5417 := ((hL F).2.1 (.inr v) (aux_decl_18 (G (G^[2] g))) 1).2.2.2 hN
      have aux_sym_7728 := mul_le_mul_of_nonneg_left (hΛ.2.trans aux_sym_5417) he0
      push_cast at hNB
      nlinarith

end aux_sym_5167.aux_sym_6159
