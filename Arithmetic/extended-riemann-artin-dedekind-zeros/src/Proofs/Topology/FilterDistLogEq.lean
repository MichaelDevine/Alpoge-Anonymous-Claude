module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureDistLogLe15
public import Proofs.Metric.DistNnrealFinsetEq5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.FilterDistNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.Filter aux_sym_10207.aux_sym_86 aux_sym_10207.AuxNs259

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sum_eq_lem_462 (r : ℕ) :
    ∑ l : Fin (r + 1), ((r - (l : ℕ) : ℕ) : ℝ) = (((r + 1).choose 2 : ℕ) : ℝ) := by
  have h : ∑ l : Fin (r + 1), (r - (l : ℕ)) = (r + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => r - l) (r + 1)]
    have h1 := Finset.sum_range_reflect (fun l => l) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast h

private theorem aux_eq_lem_7977 (r : ℕ) : (((r + 1).choose 2 : ℕ) : ℝ) * 2 = r * (r + 1) := by
  have h1 : (r + 1).choose 2 = ∑ i ∈ Finset.range (r + 1), i := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have h2 : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [h1, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have h3 : ((((r + 1).choose 2 * 2 : ℕ)) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  linarith

private theorem dist_sum_le_of_finset_lem_10 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem of_nnreal_lem_478 {Γ : Type} {Z : aux_sym_1797 → Γ} {a : w.A.M.F} (h : aux_sym_1256.aux_sym_34 Z a ∧ a.aux_sym_181 = 0) (c : ℝ≥0) :
    aux_sym_1256.aux_sym_34 Z (c • a) ∧ (c • a).aux_sym_181 = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [aux_sym_6440.aux_sym_1080, h.2, mul_zero]

private theorem eq_zero_of_finset_lem_6 {ι : Type} (s : Finset ι) : aux_sym_4518 s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact aux_sym_10020.aux_sym_4274 0

theorem log_lem_54 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) {r : ℕ} (hr1 : 1 ≤ r) {q : ℕ} [NeZero q]
    {y : AuxStruct302 w (Box fun _ : σ => q)} {R D o : ℝ} (h_step_12408 : 0 ≤ R) (hD0 : 0 ≤ D) (h_step_6475 : 0 ≤ o)
    (hR : ((r : ℝ) + 1) ^ 2 * (R + 1) ≤ S₁)
    (hD : ((r : ℝ) + 1) ^ 2 * (D + S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (nnrealDef_57 r y) (((r : ℝ) + 1) ^ 2 * (R + δ))
      (((r + 1).choose 2 : ℕ) * D + ((r : ℝ) + 1) ^ 2 * S₁ ^ 6 * Real.log S) (((r : ℝ) + 1) ^ 2 * (o + δ)) := by
  have hS := hr.fld_1307
  have hS₁ := hr.fld_2679
  have h_step_36512 := hr.fld_526
  have hδ1 := hr.fld_2776
  have h_step_45509 : (0 : ℝ) < S₁ := by linarith
  have aux_sym_6035 : 0 ≤ δ := le_trans (one_div_nonneg.2 h_step_45509.le) hr.fld_1423
  have h_step_21803 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_step_45509 h_step_36512) hr.fld_1423
  have aux_sym_5417 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have aux_sym_4302 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) aux_sym_5417
  have h_step_39528 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set n : ℝ := (r : ℝ) + 1 with hn
  set C : ℝ := (((r + 1).choose 2 : ℕ) : ℝ) with h_step_29206
  have aux_sym_2752 : C * 2 = r * n := aux_eq_lem_7977 r
  have aux_sym_9176 : 0 ≤ C := Nat.cast_nonneg _
  have aux_sym_1930 : 0 ≤ n := by linarith
  have hrn : (r : ℝ) ≤ n := by linarith
  have h_step_9951 : C ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrn aux_sym_1930]
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) aux_sym_1930]
  have hn1 : 1 ≤ n ^ 2 := by linarith
  have h_step_23472 : (r : ℝ) ≤ n ^ 2 := by linarith
  have hR' : n ^ 2 * R + n ^ 2 ≤ S₁ := by linarith [hR]
  have hD' : n ^ 2 * D + n ^ 2 * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by linarith [hD]
  have h_step_19115 : n ^ 2 ≤ S₁ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) h_step_12408]
  set c : Fin (r + 1) → ℝ≥0 := fun l => (((r - (l : ℕ) : ℕ)) : ℝ≥0) with hc
  have hcR : ∀ l, (c l : ℝ) = ((r - (l : ℕ) : ℕ) : ℝ) := fun l => NNReal.coe_natCast _
  have hc0 : ∀ l, (0 : ℝ) ≤ c l := fun l => (c l).2
  have h_step_36781 : ∀ l, (c l : ℝ) ≤ r := fun l => by rw [hcR]; exact_mod_cast Nat.sub_le _ _
  have hcs : ∑ l, (c l : ℝ) = C := by simp only [hcR]; exact sum_eq_lem_462 r
  have hcard : ((Finset.univ : Finset (Fin (r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hnR := mul_le_mul_of_nonneg_right hn1 h_step_12408
  have h_step_25156 := mul_le_mul_of_nonneg_right hn1 hD0
  have aux_sym_6924 := mul_le_mul_of_nonneg_right hn1 aux_sym_4302
  have h_step_46481 : R ≤ S₁ := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) h_step_12408]
  have h_step_48966 : D ≤ S / 10 ^ 9 := by linarith
  have h_step_1348 : S / 10 ^ 9 ≤ S := by linarith
  have aux_sym_10077 : ∀ l, AuxNs243 (y.smul (c l)) (c l * R + δ) (c l * D + S₁ ^ 6 * Real.log S) (c l * o + δ) :=
    fun l => aux_lem_31831 hr (c l) (by linarith [h_step_36781 l]) h_step_46481 h_step_48966 h
  show AuxNs243 (aux_sym_254 (zmodDef_82 σ r q) (AuxNs207.aux_lem_18682 _) (AuxStruct302.aux_decl_151 fun l : Fin (r + 1) => AuxStruct302.smul (c l) y)) _ _ _
  apply aux_lem_9576
  intro X hX
  have hU := (aux_iff_lem_1763 (E := fun l ω => X ω l)).1 hX
  choose u hu hdu using fun l => aux_sym_10077 l _ (hU.1 l)
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  have h_step_46660 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, aux_sym_6589, h_step_37899, -⟩ := dist_log_le_of_finset_lem w.aux_sym_8186 ω hS h_step_21803 hδ1 Finset.univ (by rw [hcard]; linarith)
    (u := u) (R := fun l => (c l : ℝ) * R + δ) (B := fun l => (c l : ℝ) * D + S₁ ^ 6 * Real.log S)
    (fun l _ => hu l)
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_step_36781 l).trans h_step_23472) h_step_12408])
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_step_36781 l).trans h_step_23472) hD0]) h_step_46660
  have h_step_2664 : ∑ l, ((c l : ℝ) * R + δ) = C * R + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsB : ∑ l, ((c l : ℝ) * D + S₁ ^ 6 * Real.log S) = C * D + n * (S₁ ^ 6 * Real.log S) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hso : ∑ l, ((c l : ℝ) * o + δ) = C * o + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [h_step_2664, hsB, hcard] at aux_sym_6589
  refine ⟨v, aux_sym_6589.mono ?_ ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right h_step_9951 h_step_12408, mul_le_mul_of_nonneg_right hn2 aux_sym_6035]
  · have h5 : (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 6 := by
      have h_step_5302 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
      calc (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 5 * S₁ := mul_le_mul_of_nonneg_right h_step_5302 h_step_45509.le
        _ = S₁ ^ 6 := by ring
    have h_step_39682 : C * R + n * δ + 1 ≤ S₁ := by
      linarith [mul_le_mul_of_nonneg_right h_step_9951 h_step_12408, mul_le_mul_of_nonneg_left hδ1 aux_sym_1930]
    have hk : 2 * 10 ^ 5 * (C * R + n * δ + 1) ≤ r * S₁ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right h_step_39528 (by positivity : (0 : ℝ) ≤ S₁ ^ 6)]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg aux_sym_1930 aux_sym_5417)
    have e : n ^ 2 * S₁ ^ 6 * Real.log S = n * (S₁ ^ 6 * Real.log S) + n * Real.log S * (r * S₁ ^ 6) := by
      rw [hn]; ring
    linarith
  · change dist v (aux_sym_4518 Finset.univ fun l => (AuxStruct302.smul (c l) y).Y fun o => X o l) ≤ _
    have hd := dist_sum_le_of_finset_lem_10 Finset.univ u fun l => (AuxStruct302.smul (c l) y).Y fun o => X o l
    have hd' : ∑ l, dist (u l) ((AuxStruct302.smul (c l) y).Y fun o => X o l) ≤ C * o + n * δ := by
      rw [← hso]; exact Finset.sum_le_sum fun l _ => hdu l
    calc _ ≤ dist v (aux_sym_4518 Finset.univ u) + dist (aux_sym_4518 Finset.univ u)
          (aux_sym_4518 Finset.univ fun l => (AuxStruct302.smul (c l) y).Y fun o => X o l) := dist_triangle _ _ _
      _ ≤ δ + (C * o + n * δ) := add_le_add h_step_37899 (hd.trans hd')
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h_step_9951 h_step_6475, mul_le_mul_of_nonneg_right hn2 aux_sym_6035]

theorem sqrt_le_lem_16 (r : ℕ) {q : ℕ} [NeZero q] (y : AuxStruct302 w (Box fun _ : σ => q)) :
    aux_sym_1607 (nnrealDef_57 r y) ≤ Real.sqrt ((r : ℝ) ^ 3) * aux_sym_1607 y := by
  have hy0 : 0 ≤ aux_sym_1607 y := by
    unfold aux_sym_1607
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : aux_sym_1797 → Box (fun _ : σ × Fin (r + 1) => q), AuxNs2909 X
  · obtain ⟨X, hX⟩ := hex
    have hX' : AuxNs2909 fun ω => zmodDef_82 σ r q (X ω) :=
      aux_lem_24513 (AuxNs207.aux_lem_18682 _) X hX
    have hU := (aux_iff_lem_1763 (E := fun l ω => zmodDef_82 σ r q (X ω) l)).1 hX'
    have hx : ∀ l : Fin (r + 1),
        aux_sym_1256.aux_sym_34 (fun ω => zmodDef_82 σ r q (X ω) l)
          ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l) ∧
        ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l).aux_sym_181 = 0 :=
      fun l => of_nnreal_lem_478 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (r + 1),
        aux_sym_1256.aux_sym_34 (fun ω => zmodDef_82 σ r q (X ω) l) (0 : w.A.M.F) ∧ (0 : w.A.M.F).aux_sym_181 = 0 :=
      fun l => ⟨fun g _ => aux_sym_9332 g, aux_sym_6440.aux_sym_8397⟩
    have hb := (dist_finset_eq_lem_2 w.A hU.2 hx hx0).1
    rw [eq_zero_of_finset_lem_6] at hb
    rw [aux_eq_lem_14495 _ X hX]
    change aux_sym_2804 (aux_sym_4518 Finset.univ fun l : Fin (r + 1) =>
      (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l) ≤ _
    have h_step_12338 : ∀ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l) 0 ^ 2 ≤
          (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) * aux_sym_1607 y ^ 2 := by
      intro l
      have e1 : dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l) 0 =
          ((r - (l : ℕ) : ℕ) : ℝ) * aux_sym_1607 y := by
        have hs := aux_sym_10020.aux_eq_lem_14871 (((r - (l : ℕ) : ℕ) : ℝ≥0)) (y.Y fun ω => zmodDef_82 σ r q (X ω) l)
        rw [NNReal.coe_natCast] at hs
        rw [aux_eq_lem_14495 y _ (hU.1 l)]
        exact hs
      rw [e1]
      have hc0 : (0 : ℝ) ≤ ((r - (l : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_step_36781 : ((r - (l : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
      have hn2 : 0 ≤ aux_sym_1607 y ^ 2 := sq_nonneg _
      have : ((r - (l : ℕ) : ℕ) : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) ≤ (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h_step_36781 hc0
      nlinarith
    have hsum : ∑ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l) 0 ^ 2 ≤
        (r : ℝ) ^ 3 * aux_sym_1607 y ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => h_step_12338 l).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_eq_lem_462]
      have hC := aux_eq_lem_7977 r
      have hn2 : 0 ≤ aux_sym_1607 y ^ 2 := sq_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have key : (r : ℝ) * (((r + 1).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
          have e : (r : ℝ) * ((((r + 1).choose 2 : ℕ) : ℝ) * 2) = (r : ℝ) * ((r : ℝ) * (r + 1)) := by rw [hC]
          have hp : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
      exact mul_le_mul_of_nonneg_right key hn2
    have h_step_19514 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc aux_sym_2804 (aux_sym_4518 Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l)
        ≤ |dist (aux_sym_4518 Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zmodDef_82 σ r q (X ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt ((r : ℝ) ^ 3 * aux_sym_1607 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((r : ℝ) ^ 3) * aux_sym_1607 y := by rw [Real.sqrt_mul h_step_19514, Real.sqrt_sq hy0]
  · have h0 : aux_sym_1607 (nnrealDef_57 r y) = 0 := by
      unfold aux_sym_1607
      simp [hex]
    rw [h0]
    positivity

end aux_sym_10207.AuxNs259.FilterDistNs3
