import Proofs.NumberField.NumberFieldPlaceMvpoly72

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private theorem le_of_place_lem_115 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem le_of_place_lem_37 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem le_of_place_lem_124 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : aux_sym_2211 x ≤ c := by
  unfold aux_sym_2211
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (le_of_place_lem_37 h)

private theorem exp_le_of_place_lem_2 {x : 𝓞 F} {c : ℝ} (h : aux_sym_2211 x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold aux_sym_2211 at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (le_of_place_lem_115 v _).trans ((le_max_right _ _).trans h)

private theorem aux_lem_11206 (hT : AuxNs4999) (hL : AuxNs2682) {x : 𝓞 F} (hx : x ∈ numberFieldIdealDef_3 F) :
    auxDef_11231 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have aux_sym_6589 : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 aux_sym_6589)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx

private theorem aux_le_lem_7352 : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this

private theorem ideal_le_lem_17 : (Ideal.absNorm (numberFieldIdealDef_3 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have aux_sym_8036 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have h_step_3470 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_8036) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (numberFieldIdealDef_3 F) ≤ (discr F).natAbs ^ 2 := by
    rw [numberFieldIdealDef_3, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ h_step_3470
  calc (Ideal.absNorm (numberFieldIdealDef_3 F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl

private theorem aux_ne_lem_106 : numberFieldIdealDef_3 F ≠ ⊥ := by
  intro h
  have := ideal_le_lem_17 (F := F)
  have h0 : Ideal.absNorm (numberFieldIdealDef_3 F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h

private theorem aux_sym_7415 {θ : ℝ} (hθ : numberFieldFinrankLogDef_47 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExpDef F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_40286 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg aux_sym_1538
  have hR : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg aux_le_lem_7352) hd.le
  have hc : Real.log (3 * finrankExpDef F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
    unfold finrankExpDef
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_exp]
    push_cast; ring
  have aux_sym_10106 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have aux_sym_5417 : Real.log |(discr F : ℝ)| = finrank ℚ F * numberFieldFinrankLogDef_102 F := by
    unfold numberFieldFinrankLogDef_102; field_simp
  unfold numberFieldFinrankLogDef_47 at hθ
  push_cast at hθ
  have key : 3 * numberFieldFinrankLogDef_102 F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, aux_sym_5417]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

private theorem aux_sym_3944 (hB : numberFieldPlaceProdDef_3) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExpDef F) ≤
      ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ numberFieldIdealDef_3 F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExpDef F := by unfold finrankExpDef; positivity
  have h3μ : (0 : ℝ) < 3 * finrankExpDef F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExpDef F) with h_step_50861
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_step_5457 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have aux_sym_8200 : ((Ideal.absNorm (numberFieldIdealDef_3 F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExpDef F) := by
      simp only [h_step_50861, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457]
    push_cast
    calc (Ideal.absNorm (numberFieldIdealDef_3 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := ideal_le_lem_17
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le aux_le_lem_7352) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((numberFieldIdealDef_3 F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 aux_ne_lem_106) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact aux_sym_8200)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have aux_sym_6589 := hw v
    have e1 : finrankExpDef F * N v = T v / 3 := by simp only [h_step_50861]; field_simp
    have e2 : 3 * finrankExpDef F * N v = T v := by simp only [h_step_50861]; field_simp
    exact ⟨e1 ▸ aux_sym_6589.1, e2 ▸ aux_sym_6589.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem aux_ne_zero_lem_180 {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx

private theorem lt_of_place_lem_8 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (aux_ne_zero_lem_180 hx)

private theorem le_of_place_log_lem {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : aux_sym_2211 x ≤ c :=
  le_of_place_lem_124 hc fun v => (Real.log_le_iff_le_exp (lt_of_place_lem_8 hx v)).1 (h v)

private theorem log_eq_of_place_lem_5 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (lt_of_place_lem_8 hx v).ne' (lt_of_place_lem_8 hy v).ne']

private theorem log_eq_of_place_lem_6 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem log_le_of_exp_lem_19 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

private theorem aux_eq_lem_1655 (r : ℕ) (j : Fin 3) : aux_sym_371.aux_sym_257 (.inr j : aux_sym_371 r) = ![1, 2, r + 2, 7, 7] := rfl

private theorem aux_eq_lem_13604 (r : ℕ) (j : Fin 3) :
    aux_sym_371.auxDef_5871 (.inr j : aux_sym_371 r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl

private theorem aeval_lem_9 (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (aux_decl_682 a b t) (aux_sym_371.aux_sym_198 (.inr j : aux_sym_371 r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (aux_decl_682 a b t) (aux_sym_371.aux_sym_282 (.inr j : aux_sym_371 r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [aux_sym_371.aux_sym_198, aux_sym_371.aux_decl_90, aux_sym_371.snd, aux_sym_371.top, aux_sym_371.shift, aux_sym_371.aux_sym_288, aux_sym_371.aux_sym_2394, aux_decl_682]
  · fin_cases j <;> simp [aux_sym_371.aux_sym_282, aux_sym_371.aux_decl_90, aux_sym_371.snd, aux_sym_371.top, aux_sym_371.aux_sym_303, aux_sym_371.shift, aux_sym_371.aux_sym_288,
      aux_sym_371.aux_sym_2394, aux_sym_371.e, aux_sym_371.k, aux_decl_682]

private theorem aux_ne_zero_lem_784 {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : AuxNs311 x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ aux_sym_2211 (![a, b, a + b] j) ≤ θ ∧ aux_sym_2211 (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ numberFieldIdealDef_3 F ∧ ![b, a, a] j ∈ numberFieldIdealDef_3 F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧
      Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, aux_sym_8036⟩, ⟨ha, hb'⟩, ⟨hla, hlb, aux_sym_9320, _⟩, aux_sym_1561⟩ := hb
  have ha0 : a ≠ 0 := fun h => aux_sym_8036 (by rw [h]; ring)
  have aux_sym_989 : b ≠ 0 := fun h => aux_sym_8036 (by rw [h]; ring)
  have h_step_6154 : a + b ≠ 0 := fun h => aux_sym_8036 (by rw [h]; ring)
  have h_step_42984 : a + b ∈ numberFieldIdealDef_3 F := Ideal.add_mem _ ha hb'
  have aux_sym_7858 : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, aux_sym_989, hla, hlb, ha, hb', fun v aux_sym_6589 => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := aux_sym_6589 1
    exact ⟨h1, aux_sym_7858.trans ((aux_sym_1561 v).trans (max_eq_right h1).le)⟩
  · refine ⟨aux_sym_989, ha0, hlb, hla, hb', ha, fun v aux_sym_6589 => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := aux_sym_6589 0
    exact ⟨h1, aux_sym_7858.trans ((aux_sym_1561 v).trans (max_eq_left h1).le)⟩
  · refine ⟨h_step_6154, ha0, aux_sym_9320, hla, h_step_42984, ha, fun v aux_sym_6589 => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := aux_sym_6589 0
    have h_step_35581 : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (aux_sym_1561 v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith

private theorem log_sum_le_lem_5 {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (lt_of_place_lem_8 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

theorem aux_lem_28047 : auxDef_9954 := by
  intro hR hT hL hB F _ _ x θ a b r j hr h_step_14683 hb
  obtain ⟨h_step_17229, h_step_19156, hll, hll', hlm, h_step_4635, aux_sym_2099⟩ := aux_ne_zero_lem_784 hb j
  have h_step_46592 : numberFieldFinrankLogDef_47 2 F ≤ θ := hb.le.2.2.2
  have aux_sym_4336 := fun t => (aeval_lem_9 (F := F) a b r j t).1
  have hrel := fun t => (aeval_lem_9 (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have aux_sym_4352 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_54337 : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_5457 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (lt_of_place_lem_8 h_step_17229 v)).2 (exp_le_of_place_lem_2 hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (lt_of_place_lem_8 h_step_19156 v)).2 (exp_le_of_place_lem_2 hll' v)
  have h_step_21232 : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left h_step_54337 (by norm_num) aux_sym_4352
  have h_step_33816 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← h_step_5457, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r :=
      div_nonneg (log_sum_le_lem_5 h_step_17229) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have h_step_20208 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, h_step_5457]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, h_step_11879, h_step_2201, aux_sym_9449⟩ := aux_sym_3944 hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((aux_sym_7415 h_step_46592).trans h_step_33816)
  obtain ⟨μ, hμm, h_step_21124, hμ⟩ := aux_sym_3944 hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((aux_sym_7415 h_step_46592).trans h_step_20208)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    log_le_of_exp_lem_19 (lt_of_place_lem_8 h_step_2201 v) (aux_sym_9449 v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => log_le_of_exp_lem_19 (lt_of_place_lem_8 h_step_21124 v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) :=
    fun v => mul_div_cancel₀ _ hr0.ne'
  have h_step_4308 : μ * l ≠ 0 := mul_ne_zero h_step_21124 h_step_17229
  have aux_sym_1930 : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero h_step_21124 (pow_ne_zero _ h_step_2201)) h_step_19156
  have h_step_7720 : ∀ v : InfinitePlace F,
      Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    log_eq_of_place_lem_5 v h_step_21124 h_step_17229
  have h_step_31351 : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [log_eq_of_place_lem_5 v (mul_ne_zero h_step_21124 (pow_ne_zero _ h_step_2201)) h_step_19156, log_eq_of_place_lem_5 v h_step_21124 (pow_ne_zero _ h_step_2201),
      log_eq_of_place_lem_6]
  have h_step_3618 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have h_step_14694 : aux_sym_2211 t0 ≤ θ := le_of_place_log_lem h_step_2201 h_step_54337 fun v => by linarith [(hτ v).2, hq v]
  have h_step_3645 : aux_sym_2211 (μ * l) ≤ 2 * θ := le_of_place_log_lem h_step_4308 (by linarith) fun v => by
    rw [h_step_7720]; linarith [(hm v).2]
  have hln : aux_sym_2211 (μ * t0 ^ r * l') ≤ (r + 2) * θ := le_of_place_log_lem aux_sym_1930 (mul_nonneg (by positivity) h_step_54337) fun v => by
    rw [h_step_31351]; nlinarith [(hm v).2, (h_step_3618 v).1, hA' v]
  have aux_sym_3753 : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have aux_sym_6647 : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [aux_eq_lem_1655]
    fin_cases i
    · show auxDef_11231 2 t0 ∧ aux_sym_2211 t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨aux_lem_11206 hT hL h_step_11879, by rw [Nat.cast_one, one_mul]; exact h_step_14694⟩
    · show auxDef_11231 2 (μ * l) ∧ aux_sym_2211 (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨aux_lem_11206 hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact h_step_3645⟩
    · show auxDef_11231 2 (μ * t0 ^ r * l') ∧ aux_sym_2211 (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨aux_lem_11206 hT hL (Ideal.mul_mem_left _ _ h_step_4635), by push_cast; exact hln⟩
    · show auxDef_11231 2 (1 : 𝓞 F) ∧ aux_sym_2211 (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, le_of_place_lem_124 (by positivity) aux_sym_3753⟩
    · show auxDef_11231 2 (0 : 𝓞 F) ∧ aux_sym_2211 (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨aux_lem_11206 hT hL (Ideal.zero_mem _), le_of_place_lem_124 (by positivity) aux_sym_6647⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [aux_sym_4336, aux_eq_lem_13604]
    fin_cases s
    · show l ≠ 0 ∧ aux_sym_2211 l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_step_17229, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ aux_sym_2211 l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_step_19156, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ aux_sym_2211 l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_step_17229, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ aux_sym_2211 t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_step_2201, by rw [Nat.cast_one, one_mul]; exact h_step_14694⟩
    · show μ * l ≠ 0 ∧ aux_sym_2211 (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨h_step_4308, by push_cast; exact h_step_3645⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ aux_sym_2211 (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨aux_sym_1930, by push_cast; exact hln⟩
  · intro v aux_sym_6589 o
    obtain ⟨h_step_11334, h_step_4784⟩ := aux_sym_2099 v aux_sym_6589
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (lt_of_place_lem_8 h_step_17229 v) h_step_11334
    have aux_sym_5852 : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (lt_of_place_lem_8 h_step_19156 v)).2 h_step_4784
    have h_step_17757 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h_step_28886 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h_step_32379 : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have h_step_50213 : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show placeLogAevalDef (.inr j : aux_sym_371 r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold placeLogAevalDef
      rw [aux_sym_4336, aux_eq_lem_13604]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) =
          2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [h_step_7720]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [h_step_31351]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have h_step_28715 := hτ v
    have h_step_27897 := hm v
    have h_step_12085 := h_step_3618 v
    have hqv := hq v
    have hAv := hA v
    have h_step_53300 := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith

end aux_sym_5167.Flat.AuxNs21
