module
public import Proofs.Polynomial.PolyMatrixDet56
public import Proofs.Measure.MeasureFilterLog10
import Proofs.Polynomial.PolyMatrixDetMem5
import Proofs.Matrix.MatrixFilterExp5
import Proofs.Matrix.MatrixFilterExp4
import Proofs.Matrix.MatrixFilterExpEq

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.Filter

theorem aux_decl_649 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r κ : ℕ), 1 ≤ κ →
    ∃ (E : Finset (Fin κ → Fin (r + 1) → ℤ)) (h_step_27860 : ℝ), E.Nonempty ∧
      h_step_27860 ≤ (((r + 1) * κ : ℕ) : ℝ) ^ 2 * C ^ r ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ h_step_27860) ∧
      ∀ (N : ℕ) [NeZero N],
        ∑ v, aux_decl_274 v * ∑ i : Fin r,
            aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) =>
              fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
                aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
          r * aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) +
            κ * (aux_sym_7106 r : ℝ) * aux_sym_9676 + r * (Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 4) := by
  obtain ⟨C0, aux_sym_9176, hQ⟩ := sum_le_lem_465
  refine ⟨360 * C0 ^ 2, by nlinarith, ?_⟩
  intro r κ hκ
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    refine ⟨{0}, 0, Finset.singleton_nonempty _, by positivity, ?_, ?_⟩
    · intro y hy k l
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
    · intro N _
      have hN : aux_sym_7106 0 = 0 := by
        unfold aux_sym_7106
        exact Nat.choose_eq_zero_of_lt (by norm_num)
      simp [hN]
  have aux_sym_1538 : (1 : ℝ) ≤ (((r + 1) * κ : ℕ) : ℝ) := by
    have : 1 ≤ (r + 1) * κ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
    exact_mod_cast this
  have h_step_46578 : (((r + 1) * κ : ℕ) : ℝ) = ((r : ℝ) + 1) * κ := by push_cast; ring
  set d : ℝ := (((r + 1) * κ : ℕ) : ℝ) with hd
  have h_step_15995 : 1 ≤ C0 ^ r := one_le_pow₀ aux_sym_9176
  have h_step_5953 : 0 ≤ C0 ^ r := zero_le_one.trans h_step_15995
  set P : ℝ := (3 * C0) ^ r with hP
  have hP1 : C0 ^ r ≤ P := pow_le_pow_left₀ (by linarith) (by linarith) r
  have h_step_52100 : 1 ≤ P := h_step_15995.trans hP1
  set R : ℝ := 15 * d * P with hR
  have h_step_8789 : 0 < R := by rw [hR]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have h_step_54948 : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have key : P * (1 / 3) ^ r = C0 ^ r := by rw [hP, ← mul_pow]; congr 1; ring
  have hσ : ∀ v l, 14 * d ≤ R * sd r v l * Real.sqrt (2 * Real.pi) := by
    intro v l
    have h1 := aux_le_lem_3129 r v l
    have h2 : 0 ≤ 15 * d * P := mul_nonneg (by linarith) (by linarith)
    have h3 : 15 * d * P * (1 / 3) ^ r ≤ 15 * d * P * sd r v l := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ 15 * d * P * sd r v l := mul_nonneg h2 (aux_sym_2191.aux_lt_lem_987 r v l).le
    have h5 : 15 * d * P * (1 / 3) ^ r = 15 * d * C0 ^ r := by rw [mul_assoc, key]
    rw [hR]
    nlinarith only [h3, h4, h5, h_step_54948, h_step_15995, aux_sym_1538]
  obtain ⟨E, h_step_39519, h_step_4984, h_step_26941⟩ := aux_sym_2191.log_sqrt_le_lem_25 hκ h_step_8789 (fun l => hσ 2 l)
  rw [← hd] at h_step_4984 h_step_26941
  have h_step_9863 : 0 ≤ R * (8 * d * C0 ^ r) := mul_nonneg h_step_8789.le (by nlinarith only [aux_sym_1538, h_step_5953])
  refine ⟨E, R * (8 * d * C0 ^ r), h_step_39519, ?_, ?_, ?_⟩
  · have e1 : R * (8 * d * C0 ^ r) = 120 * d ^ 2 * (3 * C0 ^ 2) ^ r := by
      rw [hR, hP, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have e2 : (360 * C0 ^ 2) ^ r = 120 ^ r * (3 * C0 ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have h120 : (120 : ℝ) ≤ 120 ^ r := le_self_pow₀ (by norm_num) hr.ne'
    have hX : 0 ≤ d ^ 2 * (3 * C0 ^ 2) ^ r := by positivity
    rw [e1, e2]
    nlinarith only [mul_le_mul_of_nonneg_right h120 hX]
  · intro y hy k l
    have hq := h_step_4984 y hy
    have h_step_47074 : ∀ x : Fin (r + 1) → ℝ, 0 ≤ aux_sym_6353 r x := fun x => by
      rw [← sum_eq_lem_81 r 0 x]; positivity
    have hk : aux_sym_6353 r (fun l => (y k l : ℝ)) ≤ aux_sym_2191.aux_sym_3604 r κ (fun k l => (y k l : ℝ)) := by
      unfold aux_sym_2191.aux_sym_3604
      exact Finset.single_le_sum (f := fun k => aux_sym_6353 r (fun l => (y k l : ℝ)))
        (fun k _ => h_step_47074 _) (Finset.mem_univ k)
    have hl : (y k l : ℝ) ^ 2 ≤ ∑ l', (y k l' : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun l' => (y k l' : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h2 := (hQ r (fun l => (y k l : ℝ))).2
    have h_step_21241 : 1 ≤ 8 * d * C0 ^ r := by nlinarith only [aux_sym_1538, h_step_15995]
    have h_step_256 : 8 * d * C0 ^ r ≤ (8 * d * C0 ^ r) ^ 2 := by nlinarith only [h_step_21241]
    have h_step_42554 : (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hk.trans hq.le) h_step_5953
      linarith only [hl, h2, this]
    have hsq : (y k l : ℝ) ^ 2 ≤ (R * (8 * d * C0 ^ r)) ^ 2 := by
      calc (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := h_step_42554
        _ = R ^ 2 * (8 * d * C0 ^ r) := by ring
        _ ≤ R ^ 2 * (8 * d * C0 ^ r) ^ 2 := mul_le_mul_of_nonneg_left h_step_256 (sq_nonneg R)
        _ = (R * (8 * d * C0 ^ r)) ^ 2 := by ring
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg h_step_9863)
  intro N _
  haveI : Nonempty E := h_step_39519.to_subtype
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h_step_35174 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have aux_sym_6804 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h_step_12408 : R ≠ 0 := h_step_8789.ne'
  have h_step_42370 : 0 < (N : ℝ) * R := mul_pos (by linarith) h_step_8789
  have h1 := aux_sym_2191.log_sqrt_le_lem_87 (Ω := E × (Fin κ → Fin (r + 1) → ZMod N)) (κ := κ)
    (fun ω => aux_sym_10369 (N := N) ω.1.1 ω.2) h_step_42370
  beta_reduce at h1
  refine h1.trans ?_
  have hper : ∀ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      aux_sym_2191.aux_sym_3604 r κ (fun k l => (aux_sym_10369 (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2) ≤
        aux_sym_2191.aux_sym_3604 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4 := by
    intro ω
    set y : Fin κ → Fin (r + 1) → ℝ := fun k l => (ω.1.1 k l : ℝ) with hy
    set u : Fin κ → Fin (r + 1) → ℝ := fun k l => ((ω.2 k l).val : ℝ) / N with hu
    have hT : (fun k l => (aux_sym_10369 (N := N) ω.1.1 ω.2 k l : ℝ)) = (N : ℝ) • (y + u) := by
      funext k l
      have e : (N : ℝ) * (((ω.2 k l).val : ℝ) / N) = (ω.2 k l).val := by field_simp
      simp only [aux_sym_10369, hy, hu, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [mul_add, e]
    have h_step_49029 : aux_sym_2191.aux_sym_3604 r κ (fun k l => (aux_sym_10369 (N := N) ω.1.1 ω.2 k l : ℝ)) =
        (N : ℝ) ^ 2 * aux_sym_2191.aux_sym_3604 r κ (y + u) := by
      rw [hT, aux_sym_2191.aux_eq_lem_6309]
    obtain ⟨X, hX2, hXe⟩ := aux_sym_2191.aux_le_lem_9125 r κ y u
    have hy0 := aux_sym_2191.aux_le_lem_7565 r κ y
    have hu0 := aux_sym_2191.aux_le_lem_7565 r κ u
    have hyb : aux_sym_2191.aux_sym_3604 r κ y < 8 * d * R ^ 2 := h_step_4984 _ ω.1.2
    have hu1 : ∀ k l, (u k l) ^ 2 ≤ 1 := by
      intro k l
      have h_step_45803 : (0 : ℝ) < N := by linarith
      have h0 : (0 : ℝ) ≤ u k l := div_nonneg (Nat.cast_nonneg _) h_step_45803.le
      have h_step_48525 : u k l ≤ 1 := by
        rw [hu]
        rw [div_le_one h_step_45803]
        exact_mod_cast (ZMod.val_lt (ω.2 k l)).le
      nlinarith only [h0, h_step_48525]
    have aux_sym_8713 : ∀ k, aux_sym_6353 r (u k) ≤ C0 ^ r * (r + 1) := by
      intro k
      have h := (hQ r (u k)).1
      have hs : ∑ l, (u k l) ^ 2 ≤ ∑ _l : Fin (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => hu1 k l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      push_cast at hs
      linarith only [h, mul_le_mul_of_nonneg_left hs h_step_5953]
    have aux_sym_1520 : aux_sym_2191.aux_sym_3604 r κ u ≤ P * d := by
      calc aux_sym_2191.aux_sym_3604 r κ u = ∑ k, aux_sym_6353 r (u k) := rfl
        _ ≤ ∑ _k : Fin κ, C0 ^ r * (r + 1) := Finset.sum_le_sum fun k _ => aux_sym_8713 k
        _ = C0 ^ r * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_step_46578]; ring
        _ ≤ P * d := mul_le_mul_of_nonneg_right hP1 (by linarith)
    have h_step_40482 : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [h_step_52100]) h_step_52100
    have h_step_2433 : 200 * d ^ 2 * P ≤ R ^ 2 := by
      have e : (15 * d * P) ^ 2 = 225 * (d ^ 2 * P ^ 2) := by ring
      have h0 : 0 ≤ d ^ 2 * P := mul_nonneg (sq_nonneg d) (by linarith only [h_step_52100])
      rw [hR, e]; linarith only [mul_le_mul_of_nonneg_left h_step_40482 (sq_nonneg d), h0]
    have h_step_37080 : X ^ 2 ≤ 8 * d ^ 2 * R ^ 2 * P := by
      calc X ^ 2 ≤ aux_sym_2191.aux_sym_3604 r κ y * aux_sym_2191.aux_sym_3604 r κ u := hX2
        _ ≤ (8 * d * R ^ 2) * (P * d) :=
          mul_le_mul hyb.le aux_sym_1520 hu0 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [aux_sym_1538])) (sq_nonneg R))
        _ = 8 * d ^ 2 * R ^ 2 * P := by ring
    have h_step_53387 : X ≤ R ^ 2 / 5 := by
      nlinarith only [h_step_37080, mul_le_mul_of_nonneg_left h_step_2433 (sq_nonneg R), sq_nonneg R, sq_nonneg X]
    have h_step_6804 : aux_sym_2191.aux_sym_3604 r κ u ≤ R ^ 2 / 20 := by
      have h0 : 0 ≤ P * d := mul_nonneg (by linarith only [h_step_52100]) (by linarith only [aux_sym_1538])
      nlinarith only [aux_sym_1520, h_step_2433, mul_le_mul_of_nonneg_left aux_sym_1538 h0, sq_nonneg R]
    have h_step_10213 : 0 < 2 * R ^ 2 := by positivity
    rw [h_step_49029, hXe]
    rw [show (N : ℝ) ^ 2 * (aux_sym_2191.aux_sym_3604 r κ y + 2 * X + aux_sym_2191.aux_sym_3604 r κ u) / (2 * ((N : ℝ) * R) ^ 2) =
        (aux_sym_2191.aux_sym_3604 r κ y + 2 * X + aux_sym_2191.aux_sym_3604 r κ u) / (2 * R ^ 2) by field_simp]
    rw [div_add' _ _ _ h_step_10213.ne', div_le_div_iff_of_pos_right h_step_10213]
    linarith only [h_step_53387, h_step_6804, sq_nonneg R]
  have h_step_50144 : (0 : ℝ) < E.card := by exact_mod_cast h_step_39519.card_pos
  have h_step_21567 : (0 : ℝ) < Fintype.card (Fin κ → Fin (r + 1) → ZMod N) := by
    exact_mod_cast Fintype.card_pos
  have h_step_8736 : (∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      aux_sym_2191.aux_sym_3604 r κ (fun k l => (aux_sym_10369 (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2)) /
        (Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) : ℝ) ≤
      (∑ y ∈ E, aux_sym_2191.aux_sym_3604 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card + 1 / 4 := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hper ω
    have h_step_31614 : ∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
        (aux_sym_2191.aux_sym_3604 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4) =
        (Fintype.card (Fin κ → Fin (r + 1) → ZMod N) : ℝ) *
          (∑ y ∈ E, aux_sym_2191.aux_sym_3604 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2) + E.card / 4) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_coe_sort E (fun y => aux_sym_2191.aux_sym_3604 r κ (fun k l => (y k l : ℝ)) /
          (2 * R ^ 2)), Fintype.card_coe]
      ring
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hsum
      _ = _ := h_step_31614
      _ = _ := by field_simp
  have h_step_32379 : ∀ l : Fin (r + 1), 0 ≤ (r : ℝ) - ((l : ℕ) : ℝ) := by
    intro l
    have : ((l : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    linarith only [this]
  have aux_sym_2202 : ∀ v l, Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d) +
        Real.log (sd r v l) := by
    intro v l
    have aux_sym_4289 := aux_sym_2191.aux_lt_lem_987 r v l
    have aux_sym_4074 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hx : 0 < R * sd r v l * Real.sqrt (2 * Real.pi) := mul_pos (mul_pos h_step_8789 aux_sym_4289) aux_sym_4074
    have h1 := aux_sym_2191.log_le_lem_610 hN1 hx
    have h2 : Real.log (R * sd r v l * Real.sqrt (2 * Real.pi)) =
        Real.log R + Real.log (sd r v l) + Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_mul (mul_pos h_step_8789 aux_sym_4289).ne' aux_sym_4074.ne', Real.log_mul h_step_12408 aux_sym_4289.ne']
    have h3 : 1 / (R * sd r v l * Real.sqrt (2 * Real.pi)) ≤ 1 / (14 * d) :=
      one_div_le_one_div_of_le (by linarith) (hσ v l)
    rw [show (N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) =
      N * (R * sd r v l * Real.sqrt (2 * Real.pi)) by ring]
    linarith only [h1, h2, h3]
  set c0 : ℝ := Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d)
    with hc0
  have hS1 : ∑ v, aux_decl_274 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
      Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      r * (r + 1) * c0 + (r * ∑ l, Real.log (sd r 2 l) + (aux_sym_7106 r : ℝ) * aux_sym_9676) := by
    calc _ ≤ ∑ v, aux_decl_274 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
          (c0 + Real.log (sd r v l)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (aux_sym_2202 v l) (h_step_32379 l))
            (aux_sym_2191.aux_lem_863 v).le
      _ = (∑ v, aux_decl_274 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ))) * c0 +
          ∑ v, aux_decl_274 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [log_sum_lem_4 r 2]
          simp only [aux_sym_2191.sum_eq_lem_202]
          rw [← Finset.sum_mul, aux_sym_2191.sum_eq_lem_948]
          ring
  have h_step_36402 : ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
      (r + 1) * (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + ∑ l, Real.log (sd r 2 l) := by
    have aux_sym_4074 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have e : ∀ l : Fin (r + 1), Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
        (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + Real.log (sd r 2 l) := by
      intro l
      have aux_sym_4289 := aux_sym_2191.aux_lt_lem_987 r 2 l
      rw [Real.log_mul (mul_pos h_step_8789 aux_sym_4289).ne' aux_sym_4074.ne', Real.log_mul h_step_12408 aux_sym_4289.ne']
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h_step_36402] at h_step_26941
  have hpr : ∀ a : E × (Fin κ → Fin (r + 1) → ZMod N),
      aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω = a) =
        1 / Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) := by
    intro a
    unfold aux_sym_4249.aux_sym_10343.aux_sym_297
    rw [Finset.card_eq_one.2 ⟨a, by ext; simp⟩]
    simp
  have hH : aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) =
      Real.log E.card + κ * ((r + 1) * Real.log N) := by
    rw [aux_sym_4249.aux_sym_10343.log_card_eq_lem_8 hpr, Fintype.card_prod, Fintype.card_coe]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.log_mul h_step_50144.ne' (pow_ne_zero _ (pow_ne_zero _ aux_sym_6804)), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h_step_38681 : (κ : ℝ) * ((r : ℝ) * (r + 1) * (1 / (14 * d))) = r / 14 := by
    have h_step_18868 : (κ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [h_step_46578]
    field_simp
  rw [hH]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have A1 := mul_le_mul_of_nonneg_left h_step_8736 hr0
  have A2 := mul_le_mul_of_nonneg_left hS1 h_step_18868
  have aux_sym_8971 := mul_le_mul_of_nonneg_left h_step_26941 hr0
  rw [hc0] at A2
  linarith only [A1, A2, aux_sym_8971, h_step_38681, hr0]

end aux_sym_10207.Filter
