import Proofs.General.AuxLemmas772

noncomputable section

open Finset

namespace aux_sym_5167.aux_sym_7962.Order

private def auxDef_11917 {α : Type} [LinearOrder α] (a b : α) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private lemma aux_le_lem_7018 {α : Type} [LinearOrder α] (a b c : α) :
    |auxDef_11917 a b + auxDef_11917 b c + auxDef_11917 c a| ≤ 1 := by
  unfold auxDef_11917
  split_ifs <;> first | (exfalso; order) | norm_num

private lemma sum_eq_lem_821 {k m : ℕ} (ι : Fin k → Fin m) (H : Fin m → ℝ)
    (b : Fin k → ℝ) : ∑ j, H (ι j) * b j = ∑ q, H q * ∑ j with ι j = q, b j := by
  rw [← Finset.sum_fiberwise Finset.univ ι (fun j => H (ι j) * b j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma sum_eq_lem_581 {k m : ℕ} (ι : Fin k → Fin m) (G : Fin m → Fin m → ℝ)
    (a b : Fin k → ℝ) : ∑ i, ∑ j, G (ι i) (ι j) * a i * b j =
      ∑ p, ∑ q, G p q * (∑ i with ι i = p, a i) * ∑ j with ι j = q, b j := by
  have h1 : ∀ i, ∑ j, G (ι i) (ι j) * a i * b j =
      (∑ q, G (ι i) q * ∑ j with ι j = q, b j) * a i := by
    intro i
    rw [← sum_eq_lem_821 ι (G (ι i)) b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 := sum_eq_lem_821 ι (fun p => ∑ q, G p q * ∑ j with ι j = q, b j) a
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

private lemma sum_lt_of_complex_lem {m : ℕ} (w : Fin m → ℂ) :
    ∑ p, ∑ q, auxDef_11917 p q * (w p).re * (w q).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
  have hsplit : ∀ p q : Fin m, auxDef_11917 p q * (w p).re * (w q).im =
      (if p < q then (w p).re * (w q).im else 0) - if q < p then (w p).re * (w q).im else 0 := by
    intro p q
    unfold auxDef_11917
    split_ifs <;> first | (exfalso; order) | ring
  have h_step_1965 : ∀ p q : Fin m, (if p < q then (star (w p) * w q).im else 0) =
      (if p < q then (w p).re * (w q).im else 0) - if p < q then (w q).re * (w p).im else 0 := by
    intro p q
    split_ifs
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · ring
  simp_rw [Finset.sum_filter, h_step_1965, hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if p < q then (w p).re * (w q).im else 0)]

private lemma norm_sum_le_of_complex_lem_11 (hP : aux_sym_239) {k m : ℕ} (ι : Fin k → Fin m) (v : Fin k → ℂ)
    (aux_sym_6589 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, auxDef_11917 (ι i) (ι j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  set w : Fin m → ℂ := fun p => ∑ i with ι i = p, v i
  have hw : ∑ p, w p = 0 := by
    simp only [w]
    rw [Finset.sum_fiberwise]
    exact aux_sym_6589
  have hnorm : ∑ p, ‖w p‖ ≤ ∑ i, ‖v i‖ :=
    calc ∑ p, ‖w p‖ ≤ ∑ p, ∑ i with ι i = p, ‖v i‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ = ∑ i, ‖v i‖ := Finset.sum_fiberwise Finset.univ ι _
  have aux_sym_8919 : ∀ p, ∑ i with ι i = p, (v i).re = (w p).re := fun p => by
    simp only [w, Complex.re_sum]
  have aux_sym_6739 : ∀ p, ∑ i with ι i = p, (v i).im = (w p).im := fun p => by
    simp only [w, Complex.im_sum]
  have hsum : ∑ i, ∑ j, auxDef_11917 (ι i) (ι j) * (v i).re * (v j).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
    have h := sum_eq_lem_581 ι auxDef_11917 (fun i => (v i).re) (fun j => (v j).im)
    rw [h]
    simp_rw [aux_sym_8919, aux_sym_6739]
    exact sum_lt_of_complex_lem w
  rw [hsum]
  calc _ ≤ (∑ p, ‖w p‖) ^ 2 := hP m w hw
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm 2

private lemma norm_sum_le_of_complex_lem_7 (hP : aux_sym_239) {α : Type} [LinearOrder α] {k : ℕ} (y : Fin k → α)
    (v : Fin k → ℂ) (aux_sym_6589 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, auxDef_11917 (y i) (y j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  classical
  set S := Finset.univ.image y
  let φ := S.orderIsoOfFin rfl
  let ι : Fin k → Fin S.card := fun i => φ.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hι : ∀ i j, auxDef_11917 (y i) (y j) = auxDef_11917 (ι i) (ι j) := by
    intro i j
    simp only [auxDef_11917, ι, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  simp_rw [hι]
  exact norm_sum_le_of_complex_lem_11 hP ι v aux_sym_6589

section h_step_38848

variable {T : Type} [LinearOrder T]

private def auxDef_12904 (z : T ≃o T) (n : ℤ) (t : T) : T := (z.toEquiv ^ n) t

private lemma aux_eq_lem_13329 (z : T ≃o T) (t : T) : auxDef_12904 z 0 t = t := by
  simp [auxDef_12904]

private lemma aux_eq_lem_13493 (z : T ≃o T) (a b : ℤ) (t : T) :
    auxDef_12904 z (a + b) t = auxDef_12904 z a (auxDef_12904 z b t) := by
  simp [auxDef_12904, zpow_add, Equiv.Perm.mul_apply]

private lemma aux_eq_lem_2350 (z : T ≃o T) (t : T) : auxDef_12904 z 1 t = z t := by
  simp [auxDef_12904]

private lemma aux_eq_lem_9789 (z : T ≃o T) (n : ℕ) (t : T) : auxDef_12904 z n t = z^[n] t := by
  simp [auxDef_12904, zpow_natCast, Equiv.Perm.coe_pow]

private lemma aux_iff_lem_341 (z : T ≃o T) (n : ℤ) (a b : T) :
    auxDef_12904 z n a ≤ auxDef_12904 z n b ↔ a ≤ b := by
  induction n using Int.induction_on with
  | zero => simp [aux_eq_lem_13329]
  | succ n ih =>
    rw [add_comm, aux_eq_lem_13493, aux_eq_lem_13493, aux_eq_lem_2350, aux_eq_lem_2350, z.le_iff_le, ih]
  | pred n ih =>
    have key : ∀ x, auxDef_12904 z (-(n : ℤ)) x = auxDef_12904 z 1 (auxDef_12904 z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← aux_eq_lem_13493]
      congr 1
      ring
    rw [← ih, key a, key b, aux_eq_lem_2350, aux_eq_lem_2350, z.le_iff_le]

private lemma aux_iff_lem_1918 (z : T ≃o T) (n : ℤ) (a b : T) :
    auxDef_12904 z n a < auxDef_12904 z n b ↔ a < b := by
  simp only [lt_iff_not_ge, aux_iff_lem_341]

private lemma aux_eq_lem_9014 (z : T ≃o T) {g : T → T} (h_step_5611 : ∀ t, g (z t) = z (g t)) (n : ℤ)
    (t : T) : g (auxDef_12904 z n t) = auxDef_12904 z n (g t) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp [aux_eq_lem_13329]
  | succ n ih => rw [add_comm, aux_eq_lem_13493, aux_eq_lem_13493, aux_eq_lem_2350, aux_eq_lem_2350, h_step_5611, ih]
  | pred n ih =>
    have key : ∀ x, auxDef_12904 z (-(n : ℤ)) x = z (auxDef_12904 z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← aux_eq_lem_2350, ← aux_eq_lem_13493]
      congr 1
      ring
    apply z.injective
    rw [← h_step_5611, ← key, ← key, ih]

variable (z : T ≃o T) (hz : ∀ s t, ∃ n : ℕ, t < z^[n] s)
include hz

private lemma aux_lt_lem_1121 (s : T) : s < z s := by
  by_contra h
  replace h := not_lt.mp h
  obtain ⟨n, hn⟩ := hz s s
  have : ∀ m : ℕ, z^[m] s ≤ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (z.monotone ih).trans h
  exact (this n).not_gt hn

private lemma aux_lem_27915 (s : T) : StrictMono fun n : ℤ => auxDef_12904 z n s := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [add_comm, aux_eq_lem_13493, aux_eq_lem_2350]
  exact aux_lt_lem_1121 z hz _

private lemma aux_le_lem_6446 (s t : T) :
    ∃ n : ℤ, auxDef_12904 z n s ≤ t ∧ t < auxDef_12904 z (n + 1) s := by
  obtain ⟨M, hM⟩ := hz s t
  obtain ⟨L, hL⟩ := hz t s
  rw [← aux_eq_lem_9789] at hM hL
  have aux_sym_8976 : auxDef_12904 z (-(L : ℤ)) s ≤ t := by
    rw [← aux_iff_lem_341 z L, ← aux_eq_lem_13493, add_neg_cancel, aux_eq_lem_13329]
    exact hL.le
  have hbdd : ∀ n : ℤ, auxDef_12904 z n s ≤ t → n ≤ M := fun n hn =>
    ((aux_lem_27915 z hz s).lt_iff_lt.1 (hn.trans_lt hM)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, hbdd⟩ ⟨_, aux_sym_8976⟩
  exact ⟨n, hn, lt_of_not_ge fun h => by have := hmax (n + 1) h; omega⟩

private def auxDef_4848 (s t : T) : ℤ := Classical.choose (aux_le_lem_6446 z hz s t)

private lemma aux_le_lem_4349 (s t : T) :
    auxDef_12904 z (auxDef_4848 z hz s t) s ≤ t ∧ t < auxDef_12904 z (auxDef_4848 z hz s t + 1) s :=
  Classical.choose_spec (aux_le_lem_6446 z hz s t)

private lemma aux_eq_lem_10113 {s t : T} {n : ℤ} (h1 : auxDef_12904 z n s ≤ t)
    (h2 : t < auxDef_12904 z (n + 1) s) : auxDef_4848 z hz s t = n := by
  obtain ⟨h3, h4⟩ := aux_le_lem_4349 z hz s t
  have hm := aux_lem_27915 z hz s
  have ha : n < auxDef_4848 z hz s t + 1 := hm.lt_iff_lt.1 (h1.trans_lt h4)
  have hb : auxDef_4848 z hz s t < n + 1 := hm.lt_iff_lt.1 (h3.trans_lt h2)
  omega

private lemma aux_eq_lem_10363 (s t : T) (a b : ℤ) :
    auxDef_4848 z hz (auxDef_12904 z a s) (auxDef_12904 z b t) = auxDef_4848 z hz s t + b - a := by
  obtain ⟨h1, h2⟩ := aux_le_lem_4349 z hz s t
  apply aux_eq_lem_10113
  · rw [← aux_eq_lem_13493, show auxDef_4848 z hz s t + b - a + a = b + auxDef_4848 z hz s t by ring,
      aux_eq_lem_13493, aux_iff_lem_341]
    exact h1
  · rw [← aux_eq_lem_13493, show auxDef_4848 z hz s t + b - a + 1 + a = b + (auxDef_4848 z hz s t + 1)
      by ring, aux_eq_lem_13493, aux_iff_lem_1918]
    exact h2

private lemma aux_eq_lem_2632 {g : T → T} (hg : StrictMono g) (h_step_5611 : ∀ t, g (z t) = z (g t))
    (s t : T) : auxDef_4848 z hz (g s) (g t) = auxDef_4848 z hz s t := by
  obtain ⟨h1, h2⟩ := aux_le_lem_4349 z hz s t
  apply aux_eq_lem_10113
  · rw [← aux_eq_lem_9014 z h_step_5611]
    exact hg.monotone h1
  · rw [← aux_eq_lem_9014 z h_step_5611]
    exact hg h2

private lemma aux_le_lem_1551 {b s t : T} (hs : b ≤ s ∧ s < z b) (ht : b ≤ t ∧ t < z b) :
    auxDef_4848 z hz s t = if s ≤ t then 0 else -1 := by
  split_ifs with h
  · apply aux_eq_lem_10113
    · rwa [aux_eq_lem_13329]
    · rw [zero_add, aux_eq_lem_2350]
      exact ht.2.trans_le (z.monotone hs.1)
  · replace h := not_le.mp h
    apply aux_eq_lem_10113
    · rw [← aux_iff_lem_341 z 1, ← aux_eq_lem_13493, add_neg_cancel, aux_eq_lem_13329,
        aux_eq_lem_2350]
      exact hs.2.le.trans (z.monotone ht.1)
    · rwa [neg_add_cancel, aux_eq_lem_13329]

private def auxDef_4287 (s t : T) : ℝ := ((auxDef_4848 z hz s t : ℝ) - auxDef_4848 z hz t s) / 2

private def reduce (b t : T) : T := auxDef_12904 z (-auxDef_4848 z hz b t) t

private lemma aux_le_lem_10001 (b t : T) : b ≤ reduce z hz b t ∧ reduce z hz b t < z b := by
  obtain ⟨h1, h2⟩ := aux_le_lem_4349 z hz b t
  have ht : auxDef_12904 z (auxDef_4848 z hz b t) (reduce z hz b t) = t := by
    rw [reduce, ← aux_eq_lem_13493, add_neg_cancel, aux_eq_lem_13329]
  set n := auxDef_4848 z hz b t
  rw [← ht, aux_iff_lem_341] at h1
  rw [← ht, aux_eq_lem_13493, aux_iff_lem_1918, aux_eq_lem_2350] at h2
  exact ⟨h1, h2⟩

private lemma aux_lem_22230 (b s t : T) : auxDef_4287 z hz s t =
    auxDef_11917 (reduce z hz b s) (reduce z hz b t) / 2 + auxDef_4848 z hz b t - auxDef_4848 z hz b s := by
  have hs : s = auxDef_12904 z (auxDef_4848 z hz b s) (reduce z hz b s) := by
    rw [reduce, ← aux_eq_lem_13493, add_neg_cancel, aux_eq_lem_13329]
  have ht : t = auxDef_12904 z (auxDef_4848 z hz b t) (reduce z hz b t) := by
    rw [reduce, ← aux_eq_lem_13493, add_neg_cancel, aux_eq_lem_13329]
  have hst := aux_eq_lem_10363 z hz (reduce z hz b s) (reduce z hz b t)
    (auxDef_4848 z hz b s) (auxDef_4848 z hz b t)
  have aux_sym_1270 := aux_eq_lem_10363 z hz (reduce z hz b t) (reduce z hz b s)
    (auxDef_4848 z hz b t) (auxDef_4848 z hz b s)
  rw [← hs, ← ht] at hst
  rw [← hs, ← ht] at aux_sym_1270
  have h1 := aux_le_lem_1551 z hz (aux_le_lem_10001 z hz b s) (aux_le_lem_10001 z hz b t)
  have h2 := aux_le_lem_1551 z hz (aux_le_lem_10001 z hz b t) (aux_le_lem_10001 z hz b s)
  unfold auxDef_4287
  rw [hst, aux_sym_1270, h1, h2]
  unfold auxDef_11917
  push_cast
  split_ifs <;> first | (exfalso; order) | ring

end h_step_38848

theorem aux_lem_5762 : auxDef_6702 := by
  intro hP T _ z hz
  refine ⟨auxDef_4287 z hz, ⟨fun s t => ?_, fun r s t => ?_, ?_⟩, fun s t => ?_, ?_⟩
  · unfold auxDef_4287
    ring
  · unfold aux_sym_10413
    rw [aux_lem_22230 z hz r r s, aux_lem_22230 z hz r s t, aux_lem_22230 z hz r t r]
    have h := aux_le_lem_7018 (reduce z hz r r) (reduce z hz r s) (reduce z hz r t)
    rw [show auxDef_11917 (reduce z hz r r) (reduce z hz r s) / 2 + auxDef_4848 z hz r s -
        auxDef_4848 z hz r r + (auxDef_11917 (reduce z hz r s) (reduce z hz r t) / 2 +
        auxDef_4848 z hz r t - auxDef_4848 z hz r s) + (auxDef_11917 (reduce z hz r t)
        (reduce z hz r r) / 2 + auxDef_4848 z hz r r - auxDef_4848 z hz r t) =
        (auxDef_11917 (reduce z hz r r) (reduce z hz r s) + auxDef_11917 (reduce z hz r s)
        (reduce z hz r t) + auxDef_11917 (reduce z hz r t) (reduce z hz r r)) / 2 by ring,
      abs_div, abs_two]
    linarith
  · intro k x v aux_sym_6589
    cases k with
    | zero => simp
    | succ k =>
      set b := x 0
      have hR : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, aux_sym_6589, Complex.zero_re]
      have hI : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, aux_sym_6589, Complex.zero_im]
      have hc : ∀ i j, auxDef_4287 z hz (x i) (x j) * (v i).re * (v j).im =
          auxDef_11917 (reduce z hz b (x i)) (reduce z hz b (x j)) * (v i).re * (v j).im / 2 +
            (v i).re * ((auxDef_4848 z hz b (x j) : ℝ) * (v j).im) -
            (auxDef_4848 z hz b (x i) : ℝ) * (v i).re * (v j).im := by
        intro i j
        rw [aux_lem_22230 z hz b]
        ring
      have h1 : ∑ i, ∑ j, (v i).re * ((auxDef_4848 z hz b (x j) : ℝ) * (v j).im) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hR, zero_mul]
      have h2 : ∑ i, ∑ j, (auxDef_4848 z hz b (x i) : ℝ) * (v i).re * (v j).im = 0 := by
        simp_rw [← Finset.mul_sum, hI, mul_zero, Finset.sum_const_zero]
      simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h1, h2, add_zero, sub_zero, abs_div, abs_two]
      have h := norm_sum_le_of_complex_lem_7 hP (fun i => reduce z hz b (x i)) v aux_sym_6589
      linarith
  · unfold auxDef_4287
    have h1 := aux_eq_lem_10363 z hz s t 0 1
    have h2 := aux_eq_lem_10363 z hz t s 1 0
    simp only [aux_eq_lem_13329, aux_eq_lem_2350] at h1 h2
    rw [h1, h2]
    push_cast
    ring
  · intro g hg h_step_5611 s t
    unfold auxDef_4287
    rw [aux_eq_lem_2632 z hz hg h_step_5611 s t, aux_eq_lem_2632 z hz hg h_step_5611 t s]

end aux_sym_5167.aux_sym_7962.Order
