module

public import Proofs.Convex.ConvexEuclideanFilterEq
public import Proofs.Topology.TendstoEventuallyNhds18

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type} {G : AuxNs4435 P}

theorem tendsto_nhds_of_deriv_lem {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem aux_eq_lem_13531 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aux_sym_3431 (G.aux_sym_3431 a b r) b τ) = G.d q (G.aux_sym_3431 a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine aux_eq_lem_14948 _ (aux_eq_zero_lem_389 G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.aux_le_lem_7654 a (G.aux_sym_3431 a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [aux_eq_lem_1807 G a b hr, aux_eq_lem_1807 G _ b hτ, aux_eq_lem_10724 G a b hr]; ring
  · rw [aux_eq_lem_10724 G _ b hτ, aux_eq_lem_10724 G a b hr]; ring

theorem aux_eq_lem_11923 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aux_sym_3431 (G.aux_sym_3431 a b r) a τ) = G.d q (G.aux_sym_3431 a b (r - τ * r)) := by
  have hza : G.d (G.aux_sym_3431 a b r) a = r * G.d a b := by rw [G.aux_sym_336, aux_eq_lem_1807 G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine aux_eq_lem_14948 _ (aux_eq_zero_lem_389 G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.aux_le_lem_7654 _ (G.aux_sym_3431 a b r) b).trans_eq ?_)) q
  · rw [G.aux_sym_336, aux_eq_lem_10724 G _ a hτ, hza]; ring
  · rw [G.aux_sym_336 _ (G.aux_sym_3431 a b r), aux_eq_lem_1807 G _ a hτ, hza, aux_eq_lem_10724 G a b hr]; ring

noncomputable def aux_sym_215 {Q : Type} (aux_sym_7026 : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then aux_sym_7026 b (t / β) else aux_sym_7026 a (-t / α)

namespace AuxNs5943
variable {Q : Type} {G₁ : AuxStruct18 Q} {aux_sym_7026 : P → ℝ → Q}

theorem aux_lem_21090 {z a b : P} (h : AuxNs5943 G z G₁ aux_sym_7026) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (aux_sym_215 aux_sym_7026 a b (G.d z a) (G.d z b) s) (aux_sym_215 aux_sym_7026 a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (aux_sym_7026 b (u / G.d z b)) (aux_sym_7026 a (-v / G.d z a)) = |u - v| := fun u v hu aux_sym_6589 => by
    rw [G₁.aux_sym_336, h.aux_eq_lem_4094 hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold aux_sym_215
  split_ifs with hs ht ht
  · rw [h.aux_eq_lem_548 _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.aux_sym_336, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.aux_eq_lem_548 _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

theorem le_of_deriv_lem_3 {a b q : P} {r κ : ℝ} (h : AuxNs5943 G (G.aux_sym_3431 a b r) G₁ aux_sym_7026)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (aux_sym_7026 q s) (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.aux_sym_3431 a b r)) * κ * t + (s * G.d q (G.aux_sym_3431 a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := tendsto_nhds_of_deriv_lem hd (t / G.d a b)
  have h_step_50983 : G.d (G.aux_sym_3431 a b r) q = G.d q (G.aux_sym_3431 a b r) := G.aux_sym_336 ..
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  unfold aux_sym_215
  split_ifs with ht
  · have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr1) hab
    refine (h.le_of_tendsto_nhds_lem_12 b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ne_zero_lem_13 (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [aux_eq_lem_13531 a b q hr' hm, h_step_50983]
      congr 4; field_simp
    · rw [aux_eq_lem_10724 G a b hr', div_mul_cancel₀ _ hβ.ne', h_step_50983]; field_simp; ring
  · have hα : 0 < r * G.d a b := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.le_of_tendsto_nhds_lem_12 a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ne_zero_lem_13 ht'] with n ⟨hn, hm⟩
      rw [aux_eq_lem_11923 a b q hr' hm, h_step_50983]
      congr 4; field_simp; ring
    · rw [G.aux_sym_336 _ a, aux_eq_lem_1807 G a b hr', div_mul_cancel₀ _ hα.ne', h_step_50983]; field_simp; ring

theorem of_deriv_lem {a b q : P} {r θ : ℝ} (h : AuxNs5943 G (G.aux_sym_3431 a b r) G₁ aux_sym_7026)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    AuxNs3807 G₁ (aux_sym_215 aux_sym_7026 a b (r * G.d a b) ((1 - r) * G.d a b)) (aux_sym_7026 q s)
      (s • G.d q (G.aux_sym_3431 a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.aux_sym_3431 a b r) • !₂[Real.cos θ, Real.sin θ] : AuxNs119) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.aux_sym_3431 a b r)) * Real.cos θ * t + (s * G.d q (G.aux_sym_3431 a b r)) ^ 2 :=
    fun t => by
      rw [dist_eq_lem_99]; simp
      linear_combination (s * G.d q (G.aux_sym_3431 a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine of_dist_lem_3 G₁ hγ (fun t => (h.le_of_deriv_lem_3 hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.aux_sym_1976 ..) dist_nonneg two_ne_zero, hX, aux_sym_215, if_pos le_rfl, zero_div,
    G₁.aux_sym_336, h.aux_eq_lem_3201 _ _ hs, G.aux_sym_336]
  ring

end AuxNs5943

theorem dist_eq_zero_of_deriv_lem {Q₁ : Type} {G₁ : AuxNs4435 Q₁} {aux_sym_7026 : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : AuxNs5943 G (G.aux_sym_3431 a b r) G₁.toAuxStruct18 aux_sym_7026) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-Real.cos θ * G.d a b) r) {A B Q : AuxNs119}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aux_sym_3431 a b r) • !₂[Real.cos θ, Real.sin θ]) (h_step_8187 : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : AuxNs119 → Q₁, (∀ p ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (aux_sym_7026 (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.aux_sym_3431 a b r) a = r * G.d a b := by rw [G.aux_sym_336, aux_eq_lem_1807 G a b hr']
  have hzb := aux_eq_lem_10724 G a b hr'
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.aux_lem_21090 (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have aux_sym_4786 : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := aux_lem_21957 G₁ hγ (q := aux_sym_7026 q T) (Q := T • Q) (mul_pos aux_sym_4786 h_step_8187)
    (by rw [hQ]; exact h.of_deriv_lem hr hd hab hγ aux_sym_4786.le)
  have e0 : ∀ s, f !₂[s, 0] = G₁.aux_sym_3431 (aux_sym_215 aux_sym_7026 a b _ _ s) (aux_sym_7026 q T) 0 := fun s => by
    simpa using hf' s 0 zero_lt_one
  have aux_sym_9572 : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · show G₁.d (f A) (aux_sym_7026 a 1) = 0
    rw [hA, e0, aux_sym_215, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact aux_lem_4934 G₁ _ _
  · show G₁.d (f B) (aux_sym_7026 b 1) = 0
    rw [hB, e0, aux_sym_215, if_pos hβ.le, div_self hβ.ne']
    exact aux_lem_4934 G₁ _ _
  · have e := hf' 0 T⁻¹ aux_sym_9572
    rw [smul_smul, inv_mul_cancel₀ aux_sym_4786.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : AuxNs119) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (aux_sym_7026 q 1) = 0
    rw [e, aux_sym_215, if_pos le_rfl, zero_div, G₁.aux_sym_336]
    refine aux_eq_zero_lem_389 G₁ ⟨(inv_pos.2 aux_sym_4786).le, aux_sym_9572.le⟩ ?_ ?_
    · rw [h.aux_eq_lem_3201 _ _ zero_le_one, h.aux_eq_lem_3201 _ _ aux_sym_4786.le, one_mul, inv_mul_cancel_left₀ aux_sym_4786.ne']
    · rw [h.aux_eq_lem_548 _ zero_le_one aux_sym_4786.le, h.aux_eq_lem_3201 _ _ aux_sym_4786.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem convex_le_lem (h : ℝ) : Convex ℝ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl : IsLinearMap ℝ fun w : AuxNs119 => w 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem nhds_le_lem {h : ℝ} {c : AuxNs119} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : AuxNs119 →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw => ⟨hw.1.le, hw.2⟩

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
  have h_step_8187 : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, h_step_44255⟩ := dist_eq_zero_of_deriv_lem hcone hr hab hd hA hB hQ h_step_8187
    (lt_add_of_pos_right 1 (div_pos hc h_step_8187))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, h_step_8187.le] <;> linarith
  obtain ⟨F', hhom, h_step_43319, hle⟩ := G₁.le_of_convex_nhds_lem_2 f _ (convex_le_lem _) c
    (nhds_le_lem hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO => h_step_43319 O (aux_sym_3024 O hO), fun x N ε l hN hε hl h_step_18435 => ?_⟩
  calc _ ≤ G₁.val { x with y := fun v => f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v => by
          simpa using (convex_le_lem _).sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v => aux_sym_7026 (x.y v) 1 } + ε * N :=
      G₁.aux_le_lem_6496 (x := { x with y := fun v => aux_sym_7026 (x.y v) 1 }) hN _ hε fun v => by
        refine aux_le_lem_798 _ hε ((sum_lem_7 _ f _ (convex_le_lem _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (h_step_18435 v)))
        rw [aux_eq_lem_14948 _ (h_step_44255 i)]
        exact pow_le_pow_left₀ (G₁.aux_sym_1976 ..) (hcone.aux_le_lem_2871 _ _) 2
    _ ≤ G.val x + ε * N := by linarith [aux_sym_1515 x]

end AuxNs4797

end aux_sym_4249
