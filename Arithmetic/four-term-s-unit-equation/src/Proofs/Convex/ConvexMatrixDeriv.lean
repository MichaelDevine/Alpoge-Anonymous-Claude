module

public import Proofs.Convex.ConvexMatrixEuclideanEq
public import Proofs.Topology.TendstoEventuallyNhds7

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type} {G : AuxNs4435 P}

theorem tendsto_nhds_of_deriv_lem {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem aux_eq_lem_13531 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aux_sym_3431 (G.aux_sym_3431 a b r) b τ) = G.d q (G.aux_sym_3431 a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (aux_eq_lem_14948 _ (aux_eq_zero_lem_389 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [aux_eq_lem_8821 G a b hr hm, aux_eq_lem_10724 G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [aux_eq_lem_10724 G a b hm, aux_eq_lem_10724 G a b hr]; ring

theorem aux_eq_lem_11923 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aux_sym_3431 (G.aux_sym_3431 a b r) a τ) = G.d q (G.aux_sym_3431 a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (aux_eq_lem_14948 _ (aux_eq_zero_lem_389 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [aux_eq_lem_8821 G a b hr hm, G.aux_sym_336 _ a, aux_eq_lem_1807 G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.aux_sym_336 _ a, G.aux_sym_336 _ a, aux_eq_lem_1807 G a b hm, aux_eq_lem_1807 G a b hr]; ring

noncomputable def aux_sym_215 {Q : Type} (aux_sym_7026 : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then aux_sym_7026 b (t / β) else aux_sym_7026 a (-t / α)

namespace AuxNs5943
variable {Q : Type} {G₁ : AuxStruct18 Q} {aux_sym_7026 : P → ℝ → Q}

theorem aux_lem_21090 {z a b : P} (h : AuxNs5943 G z G₁ aux_sym_7026) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (aux_sym_215 aux_sym_7026 a b (G.d z a) (G.d z b) s) (aux_sym_215 aux_sym_7026 a b (G.d z a) (G.d z b) t) = |s - t| := by
  have aux_sym_2786 : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (aux_sym_7026 a (-t / G.d z a)) (aux_sym_7026 b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.aux_eq_lem_4094 hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold aux_sym_215
  split_ifs with hs ht ht
  · rw [h.aux_eq_lem_548 b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.aux_sym_336, aux_sym_2786 s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [aux_sym_2786 t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.aux_eq_lem_548 a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem le_of_deriv_lem_3 {a b q : P} {r κ : ℝ} (h : AuxNs5943 G (G.aux_sym_3431 a b r) G₁ aux_sym_7026) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (aux_sym_7026 q s) (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.aux_sym_3431 a b r)) * κ * t + (s * G.d q (G.aux_sym_3431 a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold aux_sym_215
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.le_of_tendsto_nhds_lem_12 b q hs hτ ((tendsto_nhds_of_deriv_lem        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ne_zero_lem_13 hτ] with n         ⟨hn, hn'⟩
      rw [aux_eq_lem_13531 a b q hr' hn', G.aux_sym_336       _ q]
      congr 4
      field_simp
    · rw [aux_eq_lem_10724 G a b hr', G.aux_sym_336 _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.le_of_tendsto_nhds_lem_12 a q hs hτ ((tendsto_nhds_of_deriv_lem hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ne_zero_lem_13 hτ] with n ⟨hn, hn'⟩
      rw [aux_eq_lem_11923 a b q hr' hn', G.aux_sym_336 _ q]
      congr 4
      field_simp
      ring
    · rw [G.aux_sym_336 _ a, aux_eq_lem_1807 G a b hr', G.aux_sym_336 _ q]
      field_simp
      ring

theorem of_deriv_lem {a b q : P} {r θ : ℝ} (h : AuxNs5943 G (G.aux_sym_3431 a b r) G₁ aux_sym_7026) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    AuxNs3807 G₁ (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b)) (aux_sym_7026 q s)
      (s • G.d q (G.aux_sym_3431 a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.aux_sym_3431 a b r) • !₂[Real.cos θ, Real.sin θ] : AuxNs119) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.aux_sym_3431 a b r)) * Real.cos θ * t + (s * G.d q (G.aux_sym_3431 a b r)) ^ 2 := fun t => by
    simp only [dist_eq_lem_99, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.aux_sym_3431 a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine of_dist_lem_3 G₁ hγ (fun t => (h.le_of_deriv_lem_3 hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.aux_sym_1976 ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, aux_sym_215, ite_eq_left le_rfl, zero_div, G₁.aux_sym_336, h.aux_eq_lem_3201 b q hs, G.aux_sym_336 _ q]
  ring

end AuxNs5943

theorem dist_eq_zero_of_deriv_lem {Q₁ : Type} {G₁ : AuxNs4435 Q₁} {aux_sym_7026 : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : AuxNs5943 G (G.aux_sym_3431 a b r) G₁.toAuxStruct18 aux_sym_7026) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-Real.cos θ * G.d a b) r) {A B Q : AuxNs119}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aux_sym_3431 a b r) • !₂[Real.cos θ, Real.sin θ]) (h_step_8187 : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : AuxNs119 → Q₁, (∀ p ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (aux_sym_7026 (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have aux_sym_4786 : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.aux_sym_3431 a b r) a = r * G.d a b := by rw [G.aux_sym_336, aux_eq_lem_1807 G a b hr']
  have hb := aux_eq_lem_10724 G a b hr'
  have hγ := h.aux_lem_21090 (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have h_step_11004 := h.of_deriv_lem hr hd hab hγ aux_sym_4786.le
  rw [← hQ] at h_step_11004
  obtain ⟨f, hf, h_step_39632⟩ := aux_lem_21957 G₁ hγ (Q := T • Q) (mul_pos aux_sym_4786 h_step_8187) h_step_11004
  have h_step_48362 : ∀ s, G₁.d (f !₂[s, 0]) (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := h_step_39632 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, aux_lem_4934]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := h_step_48362 (-(r * G.d a b))
    rwa [aux_sym_215, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := h_step_48362 ((1 - r) * G.d a b)
    rwa [aux_sym_215, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := h_step_39632 0 T⁻¹ hl
    have aux_sym_2202 : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : AuxNs119) = Q := by
      ext i; fin_cases i <;> simp [aux_sym_4786.ne']
    rw [aux_sym_2202, aux_sym_215, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (aux_sym_7026 q 1) = 0
    rw [hf, G₁.aux_sym_336]
    refine aux_eq_zero_lem_389 G₁ ⟨inv_nonneg.2 aux_sym_4786.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.aux_eq_lem_3201 b q zero_le_one, h.aux_eq_lem_3201 b q aux_sym_4786.le]
      field_simp
    · rw [h.aux_eq_lem_548 q zero_le_one aux_sym_4786.le, h.aux_eq_lem_3201 b q aux_sym_4786.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem convex_le_lem (h : ℝ) : Convex ℝ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : AuxNs119 => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem nhds_le_lem {h : ℝ} {c : AuxNs119} (h0 : 0 < c 1) (h1 : c 1 < h) : {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : AuxNs119 => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

theorem aux_decl_892 (G : AuxNs4435 P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.aux_sym_3431 a b r))
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : AuxNs119) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aux_sym_3431 a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.AuxNs5223 ∧ (∀ O, G.AuxNs462 O → F'.AuxNs462 O) ∧
      ∀ (x : AuxNs835 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.AuxNs1751 N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, aux_sym_7026, aux_sym_3024, aux_sym_1515, hcone⟩ := AuxNs4921 G (G.aux_sym_3431 a b r)
  have h_step_8187 : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc h_step_8187)
  have h_step_13691 : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, h_step_4763⟩ := dist_eq_zero_of_deriv_lem hcone hr hab hd hA hB hQ h_step_8187 hT
  rw [h_step_13691] at hf
  have hH := convex_le_lem (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos h_step_8187 hc
    · simpa [hB] using add_pos h_step_8187 hc
    · simpa [h_step_8187.le] using hc
  obtain ⟨F', hhom, h_step_43319, hle⟩ := G₁.le_of_convex_nhds_lem_2 f _ hH c (nhds_le_lem hc (lt_add_of_pos_left _ h_step_8187)) hf
  refine ⟨F', hhom, fun O hO => h_step_43319 O (aux_sym_3024 O hO), fun x N ε l hN hε hl h_step_18435 => ?_⟩
  have aux_sym_4717 : ∀ v, G₁.d (aux_sym_7026 (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine aux_le_lem_798 _ hε ((sum_lem_7 _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (h_step_18435 v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [aux_eq_lem_14948 _ (h_step_4763 i)]
    exact pow_le_pow_left₀ (G₁.aux_sym_1976 ..) (hcone.aux_le_lem_2871 _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.aux_le_lem_6496 (x := { x with y := fun v => aux_sym_7026 (x.y v) 1 }) hN _ hε aux_sym_4717
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (aux_sym_1515 x) _))

end AuxNs4797

end aux_sym_4249
