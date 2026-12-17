module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation22

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159 Real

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

private theorem eq_of_number_field_place_lem_5 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F} (hy : v y < 1) :
    v (1 + y) = 1 := by
  refine le_antisymm ((FinitePlace.add_le v 1 y).trans (by rw [map_one]; exact max_le le_rfl hy.le)) ?_
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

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

private theorem aux_lem_21874 {a : ℕ} {G : ℕ → ℕ} (hT : AuxNs5212 a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : auxDef_11380 a P T) (hP : auxDef_4018 g P T) (l : Fin P.n) (c : Fin 3) :
    aux_sym_9536 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ aux_sym_9536 (G^[2] g) (P.x ∘ T) (AuxNs4047.auxDef_12486 (P.x (T l)) c) ∧
      aux_sym_9536 (G^[3] g) (P.x ∘ T) (AuxNs4047.auxDef_12486 (P.x (T l)) c)⁻¹ := by
  let E : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hF.1.1⟩
  have hτ : aux_sym_9536 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hT.aux_sym_5779 E g _ _ hτ hτ
  have hinv : aux_sym_9536 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : aux_sym_9536 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_step_47354 : g ≤ G g := hT.aux_sym_582 1 g
  have hu : aux_sym_9536 (G^[2] g) E.y (AuxNs4047.auxDef_12486 (P.x (T l)) c) := by
    have ha := (hT.aux_sym_5779 E (G g) _ _ h1 (aux_sym_7242.aux_sym_10705 h_step_47354 hτ)).1
    have hb := (hT.aux_sym_5779 E (G g) _ _ h1 hinv).1
    have hc := aux_sym_7242.aux_sym_10705 (hT.aux_sym_582 2 g) hτ
    change aux_sym_9536 (G (G g)) E.y _
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  change aux_sym_9536 (G (G (G g))) E.y _
  exact (hT.aux_sym_5779 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem log_le_of_number_field_lem_7 {K F : Type} [Field K] [Field F] [NumberField F] (z : AuxStruct13 K F)
    (v : FinitePlace F) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, v (z.val (AuxNs4047.auxDef_12486 x c)) = 1 ∧ auxDef_11115 x c ∈ z.A ∧
      0 < v (z.val (auxDef_11115 x c)) ∧ -log (v (z.val (auxDef_11115 x c))) ≤ 2 * log⁺ (v (z.val x)) := by
  have aux_sym_3753 : v (z.val 1) = 1 := by rw [aux_lem_319, map_one]
  have aux_sym_7039 : 0 ≤ log⁺ (v (z.val x)) := posLog_nonneg
  have hn : v (z.val x) * v (z.val x⁻¹) = 1 := by
    rw [← map_mul, aux_eq_lem_12045 z hx hxi hx0, map_one]
  rcases lt_trichotomy (v (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show auxDef_11115 x 1 = 1 from rfl, aux_sym_3753]; norm_num, ?_⟩
    · change v (z.val (1 + x)) = 1
      rw [aux_lem_530 z z.A.one_mem hx, aux_lem_319]
      exact eq_of_number_field_place_lem_5 v h
    · rw [show auxDef_11115 x 1 = 1 from rfl, aux_sym_3753, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show auxDef_11115 x 0 = 1 from rfl, aux_sym_3753]; norm_num, ?_⟩
    rw [show auxDef_11115 x 0 = 1 from rfl, aux_sym_3753, log_one]; linarith
  · have hpos : 0 < v (z.val x) := zero_lt_one.trans h
    have hi : v (z.val x⁻¹) = (v (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have aux_sym_5033 : v (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : auxDef_11115 x 2 = -(x⁻¹ * x⁻¹) := by simp [auxDef_11115, sq]
    have aux_sym_875 : v (z.val (auxDef_11115 x 2)) = (v (z.val x))⁻¹ * (v (z.val x))⁻¹ := by
      rw [hf, aux_eq_lem_77 z (z.A.mul_mem hxi hxi), map_neg_eq_map, aux_sym_7242.aux_lem_585 z hxi hxi, map_mul, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [aux_sym_875]; positivity, ?_⟩
    · change v (z.val (1 + x⁻¹)) = 1
      rw [aux_lem_530 z z.A.one_mem hxi, aux_lem_319]
      exact eq_of_number_field_place_lem_5 v aux_sym_5033
    · rw [aux_sym_875, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_lem_820 (x := v (z.val x))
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

private theorem log_sum_le_of_number_field_lem_7 {a : ℕ} {G : ℕ → ℕ} (hT : AuxNs5212 a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : auxDef_11380 a P T) (hP : auxDef_4018 g P T) (hD : aux_sym_8946.auxDef_5423 P T)
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G^[3] g) (P.x ∘ T) z)
    (v : FinitePlace F) :
    ∃ u : Fin P.n → P.K, AuxNs564 (G^[2] g) P T u ∧ (∀ l, v (z.val (u l)) = 1) ∧
      0 < v (z.val (P.aux_sym_10671 u)) ∧
        -log (v (z.val (P.aux_sym_10671 u))) ≤ 2 * ∑ l, log⁺ (v (z.val (P.x (T l)))) := by
  have h_step_24585 : g ≤ G^[3] g := hT.aux_sym_582 3 g
  have h_step_41473 : G g ≤ G^[3] g := hT.aux_le_lem_5421 (i := 1) (by norm_num) le_rfl
  have h_step_39880 : G^[2] g ≤ G^[3] g := hT.aux_le_lem_5421 (by norm_num) le_rfl
  have h_step_18860 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (aux_sym_7242.aux_sym_10705 h_step_24585 (hP.2.2.1 (T l)))
  have h_step_11830 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (aux_sym_7242.aux_sym_10705 h_step_41473 (aux_lem_21874 hT hF hP l 0).1)
  choose c hc using fun l => log_le_of_number_field_lem_7 z v (h_step_18860 l) (h_step_11830 l) (P.x_ne (T l))
  have aux_sym_2965 := fun l => aux_lem_21874 hT hF hP l (c l)
  have h_step_33724 : ∀ l, AuxNs4047.auxDef_12486 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (aux_sym_7242.aux_sym_10705 h_step_39880 (aux_sym_2965 l).2.1)
  have h_step_9321 : ∀ l, (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (aux_sym_2965 l).2.2
  have hu0 : ∀ l, AuxNs4047.auxDef_12486 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, aux_sym_290, map_zero] at h
    exact zero_ne_one h
  have hfA : ∀ l, auxDef_11115 (P.x (T l)) (c l) * (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (h_step_9321 l)
  have hnorm : v (z.val (P.aux_sym_10671 fun l => AuxNs4047.auxDef_12486 (P.x (T l)) (c l))) =
      ∏ l, v (z.val (auxDef_11115 (P.x (T l)) (c l))) := by
    rw [prod_lem_16 hD c, aux_lem_14696 z _ hfA, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [aux_sym_7242.aux_lem_585 z (hc l).2.1 (h_step_9321 l), map_mul]
    have hinv : v (z.val (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))) *
        v (z.val (AuxNs4047.auxDef_12486 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← map_mul, aux_eq_lem_12045 z (h_step_33724 l) (h_step_9321 l) (hu0 l), map_one]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < v (z.val (P.aux_sym_10671 fun l => AuxNs4047.auxDef_12486 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => AuxNs4047.auxDef_12486 (P.x (T l)) (c l), ⟨fun l => (aux_sym_2965 l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, aux_sym_290, map_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem log_le_lem_833 {β j B c Q : ℝ} (e : ℕ) (hB : 0 < B) (h : 1 ≤ B * (β * j ^ e))
    (hc : e * c ≤ e * log B + Q) : -log β ≤ e * (log j - c) + (e + 1) * log B + Q := by
  have hpos : 0 < B * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  linarith

private theorem log_le_lem_250 {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  have h1 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  linarith

private theorem log_le_of_exp_lem {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (aux_sym_1391 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_step_34892 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) aux_sym_1391) h
  rw [log_mul (exp_pos _).ne' aux_sym_1391.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_lem_820
  have h4 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  rw [sub_zero]
  nlinarith

theorem aux_lem_13240 : auxDef_2109 := by
  intro hL a G G' hG hLog hR g j s N E P T e r t b hF hreg hs' F _ _ z w hz ht
  obtain ⟨hP, hD, hr, he, htS, h_step_23559, aux_sym_989, aux_sym_2075⟩ := hreg
  have hT := hG.1
  have h_step_21305 : G^[j + 3] g ≤ s := (hG.aux_sym_3857 (i := j + 3) (L := j + 1) (by omega) g).trans hs'
  have h_step_13694 : G^[j + 1] (G^[2] g) ≤ s := by rw [← Function.iterate_add_apply]; exact h_step_21305
  have h3 : G^[3] g ≤ s := (hT.aux_le_lem_5421 (by omega) le_rfl).trans h_step_21305
  have h1 : G g ≤ s := (hT.aux_le_lem_5421 (i := 1) (j := j + 3) (by omega) le_rfl).trans h_step_21305
  have hB1 : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1
  have h_step_37414 : 0 ≤ log (w.bound N) := log_nonneg hB1
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hj0 : (0 : ℝ) < j + 1 := by positivity
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) hj0.le
  obtain ⟨aux_sym_9707, i₀, h_step_44322, -, -, hA⟩ := hLog g s N E P T e r 1 t (fun _ => b) hF
    ⟨hP, hD, he, htS, fun _ => h_step_23559, ⟨0, aux_sym_989⟩, fun O hO hc => by
      obtain ⟨u, -, hu⟩ := aux_sym_2075 O hO hc
      exact ⟨u, 0, hu⟩⟩ h1 F z w hz ht
  have hfin : (e : ℝ) * normDef_23 w (z.val ∘ aux_sym_9707) ≤ e * log (w.bound N) +
      (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) →
      ∃ u, AuxNs564 s P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u)) + (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    fun hc => ⟨aux_sym_9707, h_step_44322, log_le_lem_833 e (zero_lt_one.trans_le hB1) hA hc⟩
  have hΛ := le_of_number_field_lem_21 hL w (z.val ∘ aux_sym_9707)
  cases w with
  | inl v =>
    apply hfin
    have h0 : normDef_23 (Sum.inl v : aux_sym_9762 F) (z.val ∘ aux_sym_9707) = 0 := by simp [normDef_23, aux_sym_9762.aux_sym_4393]
    rw [h0, mul_zero]
    exact add_nonneg (mul_nonneg he0 h_step_37414) hQ
  | inr v =>
    by_cases hN : aux_sym_9762.bound (.inr v) N = 1
    ·
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_step_40198⟩ := log_sum_le_of_number_field_lem_7 hT hF hP hD z
        (fun f hf => hz.aux_sym_7162 f (aux_sym_7242.aux_sym_10705 h3 hf)) v
      have hg₁ : g ≤ G^[2] g := hT.aux_sym_582 2 g
      have h_step_49076 : auxDef_6837 (G^[2] g) P T e t b := ⟨aux_sym_7242.aux_sym_9639 hg₁ hP, hD, hr.trans hg₁,
        he.trans hg₁, fun i => aux_sym_7242.aux_sym_10705 hg₁ (htS i), aux_sym_7242.aux_sym_10705 hg₁ h_step_23559, aux_sym_989, aux_sym_2075⟩
      obtain ⟨u', hF', hU', aux_sym_6598⟩ := hR (G^[2] g) (j + 1) s N E P T e r t b u₀ hF h_step_49076 hF₀ h_step_13694 F z v hz hN
        (fun i => ht i) hU₀
      have hc' : normDef_23 (Sum.inr v : aux_sym_9762 F) (z.val ∘ u') = 0 := by
        unfold normDef_23
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      rcases aux_sym_6598 with h1 | h1
      · exact ⟨u', hF', by rw [hc']; exact log_le_lem_250 e h_step_37414 hQ h1⟩
      · by_cases h_step_34892 : log⁺ (aux_sym_9762.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (aux_sym_9762.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((j + 1 : ℕ) : ℝ) * aux_sym_9762.aux_sym_4393 (.inr v)
        · exact ⟨u', hF', by rw [hc']; exact log_le_of_exp_lem e (j + 1) h_step_37414 hQ hJ₀ h_step_40198 h1 h_step_34892⟩
        ·
          apply hfin
          have h_step_16731 : (e : ℝ) * aux_sym_9762.aux_sym_4393 (.inr v) ≤
              (log⁺ (aux_sym_9762.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (aux_sym_9762.norm (.inr v) (z.val (P.x (T l))))) / (j + 1) := by
            rw [le_div_iff₀ hj0]
            push_cast at h_step_34892
            nlinarith
          have aux_sym_7728 := mul_le_mul_of_nonneg_left hΛ.2 he0
          rw [hN, log_one, mul_zero]
          linarith
    ·
      apply hfin
      have aux_sym_5417 := ((hL F).2.1 (.inr v) N 1).2.2.2 hN
      have aux_sym_7728 := mul_le_mul_of_nonneg_left (hΛ.2.trans aux_sym_5417) he0
      linarith

end aux_sym_5167.AuxNs5494
