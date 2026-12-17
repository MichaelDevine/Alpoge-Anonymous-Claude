module

public import Proofs.Matrix.MatrixExpLog7

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

theorem aux_sym_6118 (j : ℕ) : 0 < aux_sym_197 j := Real.sqrt_pos.2 (by positivity)

theorem aux_eq_lem_14219 (j : ℕ) : aux_sym_197 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_nhds_lem_289 : Tendsto aux_sym_197 atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def aux_sym_90 (j : ℕ) : ℝ := √(aux_sym_197 j)

theorem aux_lt_lem_1049 (j : ℕ) : 0 < aux_sym_90 j := Real.sqrt_pos.2 (aux_sym_6118 j)

theorem tendsto_nhds_lem_264 : Tendsto aux_sym_90 atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_nhds_lem_289.sqrt

theorem eventually_filter_le_lem_89 (x : ℝ) : ∀ᶠ j in atTop, -aux_sym_90 j ≤ x * aux_sym_197 j := by
  have h : Tendsto (fun j => x * aux_sym_90 j) atTop (𝓝 0) := by simpa using tendsto_nhds_lem_264.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : aux_sym_90 j * aux_sym_90 j = aux_sym_197 j := Real.mul_self_sqrt (aux_sym_6118 j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (aux_sym_90 j)]
  exact mul_le_mul_of_nonneg_right hj (aux_lt_lem_1049 j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def euclideanDef_12 (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * aux_sym_197 j

def aux_sym_378 (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := aux_sym_197 j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def euclideanLogCardDef (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : aux_sym_340 (AuxNs2091 (n j)) :=
  aux_sym_5217 (n j) (aux_sym_17 (aux_sym_90 j)) (aux_sym_3354 (euclideanDef_12 e j ξ)) (-aux_sym_378 n e j ξ - aux_sym_90 j / 2 * Real.log (Fintype.card (AuxNs2091 (n j))))

theorem log_card_of_euclidean_lem (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (euclideanLogCardDef n e ξ j).up h =
    aux_sym_5217 (n j) (aux_sym_17 (aux_sym_90 j)) (aux_sym_3354 (euclideanDef_12 e j ξ))
      (-aux_sym_378 n e j ξ + h - aux_sym_90 j / 2 * Real.log (Fintype.card (AuxNs2091 (n j)))) :=
  congrArg (aux_sym_5217 (n j) (aux_sym_17 (aux_sym_90 j)) (aux_sym_3354 (euclideanDef_12 e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem filter_lem_18 : AuxNs641 atTop (euclideanLogCardDef n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : AuxNs119)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => aux_sym_90 j + (∑ r, |ξ r / √(e r)|) * aux_sym_197 j) atTop (𝓝 0) := by
    simpa using tendsto_nhds_lem_264.add (tendsto_nhds_lem_289.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => aux_sym_340.aux_le_lem_8747 _) (fun j => ?_) hlim
  have : Nonempty (euclideanLogCardDef n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * aux_sym_197 j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (aux_sym_6118 j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (aux_lt_lem_1049 j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (aux_sym_6118 j).le
    rw [euclideanDef_12, abs_mul, abs_of_pos (aux_sym_6118 j)]
    linarith [aux_lt_lem_1049 j]

theorem eq_of_euclidean_lem_2 (j : ℕ) (ξ aux_sym_444 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    aux_sym_3354 (euclideanDef_12 e j ((1 - θ) • ξ + θ • aux_sym_444)) = (1 - θ) • aux_sym_3354 (euclideanDef_12 e j ξ) + θ • aux_sym_3354 (euclideanDef_12 e j aux_sym_444) := by
  funext r
  ext i
  fin_cases i
  · simp [aux_sym_3354, euclideanDef_12]
    ring
  · simp [aux_sym_3354]

theorem eq_of_euclidean_lem (j : ℕ) (ξ aux_sym_444 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    aux_sym_378 n e j ((1 - θ) • ξ + θ • aux_sym_444) = (1 - θ) * aux_sym_378 n e j ξ + θ * aux_sym_378 n e j aux_sym_444 := by
  simp only [aux_sym_378, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem of_euclidean_lem (j : ℕ) (ξ aux_sym_444 : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (euclideanLogCardDef n e ((1 - θ) • ξ + θ • aux_sym_444) j).up ((1 - θ) * h + θ * h') =
      aux_sym_5217 (n j) (aux_sym_17 (aux_sym_90 j)) ((1 - θ) • aux_sym_3354 (euclideanDef_12 e j ξ) + θ • aux_sym_3354 (euclideanDef_12 e j aux_sym_444))
        ((1 - θ) * ((euclideanLogCardDef n e ξ j).up h).aux_sym_6643 + θ * ((euclideanLogCardDef n e aux_sym_444 j).up h').aux_sym_6643) := by
  rw [log_card_of_euclidean_lem, log_card_of_euclidean_lem, log_card_of_euclidean_lem, eq_of_euclidean_lem_2, eq_of_euclidean_lem]
  congr 1
  simp only [aux_sym_5217]
  ring

def AuxNs384 (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem aux_sym_4251 (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : AuxNs384 θ a a a :=
  Tag.ext (by module) (by ring)

theorem le_of_matrix_filter_lem {𝒰 : Filter ℕ} [𝒰.NeBot] {r : aux_sym_9784 _ _} (hr : AuxNs1708 F 𝒰 1 (euclideanLogCardDef n e) (euclideanLogCardDef n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' h_step_1057 : κ → Tag _} {a a' h_step_27163 : ι → Tag _} (hb : ∀ k, AuxNs384 θ (b k) (b' k) (h_step_1057 k))
    (ha : ∀ i, AuxNs384 θ (a i) (a' i) (h_step_27163 i)) :
    (r.N h_step_1057 h_step_27163 m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr h_step_1057 h_step_27163 m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have aux_sym_10077 := funext fun k => (congrArg₂ (fun ζ h => (euclideanLogCardDef n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (h_step_1057 k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (of_euclidean_lem n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (euclideanLogCardDef n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (h_step_27163 i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (of_euclidean_lem n e j _ _ _ _ θ)
  rw [aux_sym_10077, hcol]
  exact le_of_matrix_lem_86 F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem eventually_filter_lt_lem_2 : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_nhds_lem_157 (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * aux_sym_197 j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have aux_sym_5102 : Tendsto (fun j => √(1 ^ 2 + (d * aux_sym_197 j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_nhds_lem_289.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div aux_sym_5102 two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * aux_sym_197 j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * aux_sym_197 j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * aux_sym_197 j) ^ 2) = s at hsq
  rw [mul_pow, aux_eq_lem_14219] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendsto_nhds_of_euclidean_lem (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (aux_sym_352 1 (euclideanLogCardDef n e ζ j) (euclideanLogCardDef n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_nhds_lem_157 hn r (ξ r / √(e r) - ζ r / √(e r))
  have aux_sym_1515 : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [aux_sym_1515] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [eventually_filter_lt_lem_2 he hn, eventually_all.2 fun r => eventually_filter_le_lem_89 (ξ r / √(e r)),
    eventually_all.2 fun r => eventually_filter_le_lem_89 (ζ r / √(e r))] with j hpos hξ hζ
  have aux_sym_10764 : ∀ x : ℝ, (!₂[x, 0] : AuxNs119) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have h_step_19217 : ∀ r, aux_sym_9435 ![aux_sym_17 (aux_sym_90 j), aux_sym_3354 (euclideanDef_12 e j ξ) r, aux_sym_17 (aux_sym_90 j) + !₂[0, 1], aux_sym_3354 (euclideanDef_12 e j ζ) r + !₂[0, 1]] =
      (euclideanDef_12 e j ξ r + euclideanDef_12 e j ζ r + 2 * aux_sym_90 j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * aux_sym_197 j) ^ 2)) / 2 := fun r => by
    rw [aux_sym_17, aux_sym_3354, aux_sym_3354, aux_sym_10764, aux_sym_10764, euclideanDef_12, euclideanDef_12, aux_lem_21165 (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [euclideanLogCardDef, euclideanLogCardDef, exp_log_eq_lem_7 F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_card_eq_lem_5 hpos]
  simp only [h_step_19217, aux_sym_378, euclideanDef_12, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendsto_nhds_of_matrix_lem_16 {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : aux_sym_9784 _ _} (hr : AuxNs1708 F 𝒰 1 (euclideanLogCardDef n e) (euclideanLogCardDef n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (aux_sym_5631 1 (fun k => (aux_sym_9899 (n j) j (b k).c).up (-(b k).h))
      (fun i => (aux_sym_9899 (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have aux_sym_9899 : ∀ (ξ : Fin q → ℝ) j h, (euclideanLogCardDef n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      aux_sym_5217 (n j) (aux_sym_17 (aux_sym_90 j)) (aux_sym_3354 fun i => ξ i * aux_sym_197 j) (-(aux_sym_197 j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        aux_sym_90 j / 2 * Real.log (Fintype.card (AuxNs2091 (n j)))) := fun ξ j h => by
    have h_step_36715 : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [log_card_of_euclidean_lem]
    unfold euclideanDef_12 aux_sym_378
    simp only [h_step_36715]
  simp only [one_mul, Function.comp_apply, Tag.map, aux_sym_9899] at hL
  have h_step_7159 : Tendsto (fun j => Real.exp (-(aux_sym_90 j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendsto_nhds_lem_264.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((eventually_filter_lt_lem_2 he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (AuxNs2091 (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    aux_lem_9802 F (n := n j) m (fun k i => (b k).c i * aux_sym_197 j)
      (fun k => -(aux_sym_197 j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * aux_sym_197 j)
      (fun k => -(aux_sym_197 j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (aux_lt_lem_1049 j)
      (fun k i => mul_nonneg (hb k i) (aux_sym_6118 j).le) fun k i => mul_nonneg (ha k i) (aux_sym_6118 j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul h_step_7159) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end aux_sym_4249.AuxNs65.AuxNs2244
