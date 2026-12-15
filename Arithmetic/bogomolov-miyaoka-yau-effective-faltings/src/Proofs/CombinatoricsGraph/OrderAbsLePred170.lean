import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Finset

namespace Arithmetic2.MilnorWood.Order

private def IsAbsLePred170 {α : Type} [LinearOrder α] (a b : α) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private lemma abs_le_lem_1578 {α : Type} [LinearOrder α] (a b c : α) :
    |IsAbsLePred170 a b + IsAbsLePred170 b c + IsAbsLePred170 c a| ≤ 1 := by
  unfold IsAbsLePred170
  split_ifs <;> first | (exfalso; order) | norm_num

private lemma sum_eq_lem_2320 {k m : ℕ} (ι : Fin k → Fin m) (H : Fin m → ℝ)
    (b : Fin k → ℝ) : ∑ j, H (ι j) * b j = ∑ q, H q * ∑ j with ι j = q, b j := by
  rw [← Finset.sum_fiberwise Finset.univ ι (fun j => H (ι j) * b j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma sum_eq_lem_1680 {k m : ℕ} (ι : Fin k → Fin m) (G : Fin m → Fin m → ℝ)
    (a b : Fin k → ℝ) : ∑ i, ∑ j, G (ι i) (ι j) * a i * b j =
      ∑ p, ∑ q, G p q * (∑ i with ι i = p, a i) * ∑ j with ι j = q, b j := by
  have h1 : ∀ i, ∑ j, G (ι i) (ι j) * a i * b j =
      (∑ q, G (ι i) q * ∑ j with ι j = q, b j) * a i := by
    intro i
    rw [← sum_eq_lem_2320 ι (G (ι i)) b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 := sum_eq_lem_2320 ι (fun p => ∑ q, G p q * ∑ j with ι j = q, b j) a
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

private lemma sum_lt_lem_122 {m : ℕ} (w : Fin m → ℂ) :
    ∑ p, ∑ q, IsAbsLePred170 p q * (w p).re * (w q).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
  have hsplit : ∀ p q : Fin m, IsAbsLePred170 p q * (w p).re * (w q).im =
      (if p < q then (w p).re * (w q).im else 0) - if q < p then (w p).re * (w q).im else 0 := by
    intro p q
    unfold IsAbsLePred170
    split_ifs <;> first | (exfalso; order) | ring
  have h_step_hyp_2292 : ∀ p q : Fin m, (if p < q then (star (w p) * w q).im else 0) =
      (if p < q then (w p).re * (w q).im else 0) - if p < q then (w q).re * (w p).im else 0 := by
    intro p q
    split_ifs
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · ring
  simp_rw [Finset.sum_filter, h_step_hyp_2292, hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if p < q then (w p).re * (w q).im else 0)]

private lemma norm_abs_sum_le_lem_8 (hP : CoreArithmeticNs132) {k m : ℕ} (ι : Fin k → Fin m) (v : Fin k → ℂ)
    (core_arithmetic_eq_lem_15176 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, IsAbsLePred170 (ι i) (ι j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  set w : Fin m → ℂ := fun p => ∑ i with ι i = p, v i
  have hw : ∑ p, w p = 0 := by
    simp only [w]
    rw [Finset.sum_fiberwise]
    exact core_arithmetic_eq_lem_15176
  have hnorm : ∑ p, ‖w p‖ ≤ ∑ i, ‖v i‖ :=
    calc ∑ p, ‖w p‖ ≤ ∑ p, ∑ i with ι i = p, ‖v i‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ = ∑ i, ‖v i‖ := Finset.sum_fiberwise Finset.univ ι _
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ p, ∑ i with ι i = p, (v i).re = (w p).re := fun p => by
    simp only [w, Complex.re_sum]
  have core_arithmetic_eq_of_has_deriv_lem : ∀ p, ∑ i with ι i = p, (v i).im = (w p).im := fun p => by
    simp only [w, Complex.im_sum]
  have hsum : ∑ i, ∑ j, IsAbsLePred170 (ι i) (ι j) * (v i).re * (v j).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
    have h := sum_eq_lem_1680 ι IsAbsLePred170 (fun i => (v i).re) (fun j => (v j).im)
    rw [h]
    simp_rw [core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem]
    exact sum_lt_lem_122 w
  rw [hsum]
  calc _ ≤ (∑ p, ‖w p‖) ^ 2 := hP m w hw
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm 2

private lemma norm_abs_sum_le_lem_4 (hP : CoreArithmeticNs132) {α : Type} [LinearOrder α] {k : ℕ} (y : Fin k → α)
    (v : Fin k → ℂ) (core_arithmetic_eq_lem_15176 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, IsAbsLePred170 (y i) (y j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  classical
  set S := Finset.univ.image y
  let φ := S.orderIsoOfFin rfl
  let ι : Fin k → Fin S.card := fun i => φ.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hι : ∀ i j, IsAbsLePred170 (y i) (y j) = IsAbsLePred170 (ι i) (ι j) := by
    intro i j
    simp only [IsAbsLePred170, ι, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  simp_rw [hι]
  exact norm_abs_sum_le_lem_8 hP ι v core_arithmetic_eq_lem_15176

section h_step_hyp_43974

variable {T : Type} [LinearOrder T]

private def combinatoricsGraphDef_626 (z : T ≃o T) (n : ℤ) (t : T) : T := (z.toEquiv ^ n) t

private lemma combinatorics_graph_eq_lem_5048 (z : T ≃o T) (t : T) : combinatoricsGraphDef_626 z 0 t = t := by
  simp [combinatoricsGraphDef_626]

private lemma combinatorics_graph_eq_lem_5118 (z : T ≃o T) (a b : ℤ) (t : T) :
    combinatoricsGraphDef_626 z (a + b) t = combinatoricsGraphDef_626 z a (combinatoricsGraphDef_626 z b t) := by
  simp [combinatoricsGraphDef_626, zpow_add, Equiv.Perm.mul_apply]

private lemma combinatorics_graph_eq_lem_754 (z : T ≃o T) (t : T) : combinatoricsGraphDef_626 z 1 t = z t := by
  simp [combinatoricsGraphDef_626]

private lemma combinatorics_graph_iff_lem_274 (z : T ≃o T) (n : ℕ) (t : T) : combinatoricsGraphDef_626 z n t = z^[n] t := by
  simp [combinatoricsGraphDef_626, zpow_natCast, Equiv.Perm.coe_pow]

private lemma combinatorics_graph_iff_lem_82 (z : T ≃o T) (n : ℤ) (a b : T) :
    combinatoricsGraphDef_626 z n a ≤ combinatoricsGraphDef_626 z n b ↔ a ≤ b := by
  induction n using Int.induction_on with
  | zero => simp [combinatorics_graph_eq_lem_5048]
  | succ n ih =>
    rw [add_comm, combinatorics_graph_eq_lem_5118, combinatorics_graph_eq_lem_5118, combinatorics_graph_eq_lem_754, combinatorics_graph_eq_lem_754, z.le_iff_le, ih]
  | pred n ih =>
    have key : ∀ x, combinatoricsGraphDef_626 z (-(n : ℤ)) x = combinatoricsGraphDef_626 z 1 (combinatoricsGraphDef_626 z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← combinatorics_graph_eq_lem_5118]
      congr 1
      ring
    rw [← ih, key a, key b, combinatorics_graph_eq_lem_754, combinatorics_graph_eq_lem_754, z.le_iff_le]

private lemma combinatorics_graph_iff_lem_464 (z : T ≃o T) (n : ℤ) (a b : T) :
    combinatoricsGraphDef_626 z n a < combinatoricsGraphDef_626 z n b ↔ a < b := by
  simp only [lt_iff_not_ge, combinatorics_graph_iff_lem_82]

private lemma combinatorics_graph_eq_lem_3316 (z : T ≃o T) {g : T → T} (h_ne_zero_hyp_186 : ∀ t, g (z t) = z (g t)) (n : ℤ)
    (t : T) : g (combinatoricsGraphDef_626 z n t) = combinatoricsGraphDef_626 z n (g t) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp [combinatorics_graph_eq_lem_5048]
  | succ n ih => rw [add_comm, combinatorics_graph_eq_lem_5118, combinatorics_graph_eq_lem_5118, combinatorics_graph_eq_lem_754, combinatorics_graph_eq_lem_754, h_ne_zero_hyp_186, ih]
  | pred n ih =>
    have key : ∀ x, combinatoricsGraphDef_626 z (-(n : ℤ)) x = z (combinatoricsGraphDef_626 z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← combinatorics_graph_eq_lem_754, ← combinatorics_graph_eq_lem_5118]
      congr 1
      ring
    apply z.injective
    rw [← h_ne_zero_hyp_186, ← key, ← key, ih]

variable (z : T ≃o T) (hz : ∀ s t, ∃ n : ℕ, t < z^[n] s)
include hz

private lemma polynomial_rings_lt_lem_234 (s : T) : s < z s := by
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

private lemma combinatorics_graph_exists_lem_418 (s : T) : StrictMono fun n : ℤ => combinatoricsGraphDef_626 z n s := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [add_comm, combinatorics_graph_eq_lem_5118, combinatorics_graph_eq_lem_754]
  exact polynomial_rings_lt_lem_234 z hz _

private lemma combinatorics_graph_le_lem_1912 (s t : T) :
    ∃ n : ℤ, combinatoricsGraphDef_626 z n s ≤ t ∧ t < combinatoricsGraphDef_626 z (n + 1) s := by
  obtain ⟨M, hM⟩ := hz s t
  obtain ⟨L, hL⟩ := hz t s
  rw [← combinatorics_graph_iff_lem_274] at hM hL
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : combinatoricsGraphDef_626 z (-(L : ℤ)) s ≤ t := by
    rw [← combinatorics_graph_iff_lem_82 z L, ← combinatorics_graph_eq_lem_5118, add_neg_cancel, combinatorics_graph_eq_lem_5048]
    exact hL.le
  have hbdd : ∀ n : ℤ, combinatoricsGraphDef_626 z n s ≤ t → n ≤ M := fun n hn =>
    ((combinatorics_graph_exists_lem_418 z hz s).lt_iff_lt.1 (hn.trans_lt hM)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, hbdd⟩ ⟨_, polynomial_rings_le_of_mvpoly_poly_lem_152⟩
  exact ⟨n, hn, lt_of_not_ge fun h => by have := hmax (n + 1) h; omega⟩

private def IsCombinatoricsGraphLePred18 (s t : T) : ℤ := Classical.choose (combinatorics_graph_le_lem_1912 z hz s t)

private lemma combinatorics_graph_le_lem_1246 (s t : T) :
    combinatoricsGraphDef_626 z (IsCombinatoricsGraphLePred18 z hz s t) s ≤ t ∧ t < combinatoricsGraphDef_626 z (IsCombinatoricsGraphLePred18 z hz s t + 1) s :=
  Classical.choose_spec (combinatorics_graph_le_lem_1912 z hz s t)

private lemma combinatorics_graph_eq_lem_3782 {s t : T} {n : ℤ} (h1 : combinatoricsGraphDef_626 z n s ≤ t)
    (h2 : t < combinatoricsGraphDef_626 z (n + 1) s) : IsCombinatoricsGraphLePred18 z hz s t = n := by
  obtain ⟨h3, h4⟩ := combinatorics_graph_le_lem_1246 z hz s t
  have hm := combinatorics_graph_exists_lem_418 z hz s
  have ha : n < IsCombinatoricsGraphLePred18 z hz s t + 1 := hm.lt_iff_lt.1 (h1.trans_lt h4)
  have hb : IsCombinatoricsGraphLePred18 z hz s t < n + 1 := hm.lt_iff_lt.1 (h3.trans_lt h2)
  omega

private lemma combinatorics_graph_eq_lem_3888 (s t : T) (a b : ℤ) :
    IsCombinatoricsGraphLePred18 z hz (combinatoricsGraphDef_626 z a s) (combinatoricsGraphDef_626 z b t) = IsCombinatoricsGraphLePred18 z hz s t + b - a := by
  obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_1246 z hz s t
  apply combinatorics_graph_eq_lem_3782
  · rw [← combinatorics_graph_eq_lem_5118, show IsCombinatoricsGraphLePred18 z hz s t + b - a + a = b + IsCombinatoricsGraphLePred18 z hz s t by ring,
      combinatorics_graph_eq_lem_5118, combinatorics_graph_iff_lem_82]
    exact h1
  · rw [← combinatorics_graph_eq_lem_5118, show IsCombinatoricsGraphLePred18 z hz s t + b - a + 1 + a = b + (IsCombinatoricsGraphLePred18 z hz s t + 1)
      by ring, combinatorics_graph_eq_lem_5118, combinatorics_graph_iff_lem_464]
    exact h2

private lemma combinatorics_graph_eq_lem_850 {g : T → T} (hg : StrictMono g) (h_ne_zero_hyp_186 : ∀ t, g (z t) = z (g t))
    (s t : T) : IsCombinatoricsGraphLePred18 z hz (g s) (g t) = IsCombinatoricsGraphLePred18 z hz s t := by
  obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_1246 z hz s t
  apply combinatorics_graph_eq_lem_3782
  · rw [← combinatorics_graph_eq_lem_3316 z h_ne_zero_hyp_186]
    exact hg.monotone h1
  · rw [← combinatorics_graph_eq_lem_3316 z h_ne_zero_hyp_186]
    exact hg h2

private lemma combinatorics_graph_le_lem_462 {b s t : T} (hs : b ≤ s ∧ s < z b) (ht : b ≤ t ∧ t < z b) :
    IsCombinatoricsGraphLePred18 z hz s t = if s ≤ t then 0 else -1 := by
  split_ifs with h
  · apply combinatorics_graph_eq_lem_3782
    · rwa [combinatorics_graph_eq_lem_5048]
    · rw [zero_add, combinatorics_graph_eq_lem_754]
      exact ht.2.trans_le (z.monotone hs.1)
  · replace h := not_le.mp h
    apply combinatorics_graph_eq_lem_3782
    · rw [← combinatorics_graph_iff_lem_82 z 1, ← combinatorics_graph_eq_lem_5118, add_neg_cancel, combinatorics_graph_eq_lem_5048,
        combinatorics_graph_eq_lem_754]
      exact hs.2.le.trans (z.monotone ht.1)
    · rwa [neg_add_cancel, combinatorics_graph_eq_lem_5048]

private def combinatoricsGraphDef_226 (s t : T) : ℝ := ((IsCombinatoricsGraphLePred18 z hz s t : ℝ) - IsCombinatoricsGraphLePred18 z hz t s) / 2

private def reduce (b t : T) : T := combinatoricsGraphDef_626 z (-IsCombinatoricsGraphLePred18 z hz b t) t

private lemma combinatorics_graph_le_lem_2942 (b t : T) : b ≤ reduce z hz b t ∧ reduce z hz b t < z b := by
  obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_1246 z hz b t
  have ht : combinatoricsGraphDef_626 z (IsCombinatoricsGraphLePred18 z hz b t) (reduce z hz b t) = t := by
    rw [reduce, ← combinatorics_graph_eq_lem_5118, add_neg_cancel, combinatorics_graph_eq_lem_5048]
  set n := IsCombinatoricsGraphLePred18 z hz b t
  rw [← ht, combinatorics_graph_iff_lem_82] at h1
  rw [← ht, combinatorics_graph_eq_lem_5118, combinatorics_graph_iff_lem_464, combinatorics_graph_eq_lem_754] at h2
  exact ⟨h1, h2⟩

private lemma combinatorics_graph_eq_lem_4182 (b s t : T) : combinatoricsGraphDef_226 z hz s t =
    IsAbsLePred170 (reduce z hz b s) (reduce z hz b t) / 2 + IsCombinatoricsGraphLePred18 z hz b t - IsCombinatoricsGraphLePred18 z hz b s := by
  have hs : s = combinatoricsGraphDef_626 z (IsCombinatoricsGraphLePred18 z hz b s) (reduce z hz b s) := by
    rw [reduce, ← combinatorics_graph_eq_lem_5118, add_neg_cancel, combinatorics_graph_eq_lem_5048]
  have ht : t = combinatoricsGraphDef_626 z (IsCombinatoricsGraphLePred18 z hz b t) (reduce z hz b t) := by
    rw [reduce, ← combinatorics_graph_eq_lem_5118, add_neg_cancel, combinatorics_graph_eq_lem_5048]
  have hst := combinatorics_graph_eq_lem_3888 z hz (reduce z hz b s) (reduce z hz b t)
    (IsCombinatoricsGraphLePred18 z hz b s) (IsCombinatoricsGraphLePred18 z hz b t)
  have primeSpectrumIdealPrimeDef := combinatorics_graph_eq_lem_3888 z hz (reduce z hz b t) (reduce z hz b s)
    (IsCombinatoricsGraphLePred18 z hz b t) (IsCombinatoricsGraphLePred18 z hz b s)
  rw [← hs, ← ht] at hst
  rw [← hs, ← ht] at primeSpectrumIdealPrimeDef
  have h1 := combinatorics_graph_le_lem_462 z hz (combinatorics_graph_le_lem_2942 z hz b s) (combinatorics_graph_le_lem_2942 z hz b t)
  have h2 := combinatorics_graph_le_lem_462 z hz (combinatorics_graph_le_lem_2942 z hz b t) (combinatorics_graph_le_lem_2942 z hz b s)
  unfold combinatoricsGraphDef_226
  rw [hst, primeSpectrumIdealPrimeDef, h1, h2]
  unfold IsAbsLePred170
  push_cast
  split_ifs <;> first | (exfalso; order) | ring

end h_step_hyp_43974

theorem combinatorics_graph_eq_lem_972 : IsCoreArithmeticEqPred1416 := by
  intro hP T _ z hz
  refine ⟨combinatoricsGraphDef_226 z hz, ⟨fun s t => ?_, fun r s t => ?_, ?_⟩, fun s t => ?_, ?_⟩
  · unfold combinatoricsGraphDef_226
    ring
  · unfold coreArithmeticDef_2782
    rw [combinatorics_graph_eq_lem_4182 z hz r r s, combinatorics_graph_eq_lem_4182 z hz r s t, combinatorics_graph_eq_lem_4182 z hz r t r]
    have h := abs_le_lem_1578 (reduce z hz r r) (reduce z hz r s) (reduce z hz r t)
    rw [show IsAbsLePred170 (reduce z hz r r) (reduce z hz r s) / 2 + IsCombinatoricsGraphLePred18 z hz r s -
        IsCombinatoricsGraphLePred18 z hz r r + (IsAbsLePred170 (reduce z hz r s) (reduce z hz r t) / 2 +
        IsCombinatoricsGraphLePred18 z hz r t - IsCombinatoricsGraphLePred18 z hz r s) + (IsAbsLePred170 (reduce z hz r t)
        (reduce z hz r r) / 2 + IsCombinatoricsGraphLePred18 z hz r r - IsCombinatoricsGraphLePred18 z hz r t) =
        (IsAbsLePred170 (reduce z hz r r) (reduce z hz r s) + IsAbsLePred170 (reduce z hz r s)
        (reduce z hz r t) + IsAbsLePred170 (reduce z hz r t) (reduce z hz r r)) / 2 by ring,
      abs_div, abs_two]
    linarith
  · intro k x v core_arithmetic_eq_lem_15176
    cases k with
    | zero => simp
    | succ k =>
      set b := x 0
      have hR : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, core_arithmetic_eq_lem_15176, Complex.zero_re]
      have hI : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, core_arithmetic_eq_lem_15176, Complex.zero_im]
      have hc : ∀ i j, combinatoricsGraphDef_226 z hz (x i) (x j) * (v i).re * (v j).im =
          IsAbsLePred170 (reduce z hz b (x i)) (reduce z hz b (x j)) * (v i).re * (v j).im / 2 +
            (v i).re * ((IsCombinatoricsGraphLePred18 z hz b (x j) : ℝ) * (v j).im) -
            (IsCombinatoricsGraphLePred18 z hz b (x i) : ℝ) * (v i).re * (v j).im := by
        intro i j
        rw [combinatorics_graph_eq_lem_4182 z hz b]
        ring
      have h1 : ∑ i, ∑ j, (v i).re * ((IsCombinatoricsGraphLePred18 z hz b (x j) : ℝ) * (v j).im) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hR, zero_mul]
      have h2 : ∑ i, ∑ j, (IsCombinatoricsGraphLePred18 z hz b (x i) : ℝ) * (v i).re * (v j).im = 0 := by
        simp_rw [← Finset.mul_sum, hI, mul_zero, Finset.sum_const_zero]
      simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h1, h2, add_zero, sub_zero, abs_div, abs_two]
      have h := norm_abs_sum_le_lem_4 hP (fun i => reduce z hz b (x i)) v core_arithmetic_eq_lem_15176
      linarith
  · unfold combinatoricsGraphDef_226
    have h1 := combinatorics_graph_eq_lem_3888 z hz s t 0 1
    have h2 := combinatorics_graph_eq_lem_3888 z hz t s 1 0
    simp only [combinatorics_graph_eq_lem_5048, combinatorics_graph_eq_lem_754] at h1 h2
    rw [h1, h2]
    push_cast
    ring
  · intro g hg h_ne_zero_hyp_186 s t
    unfold combinatoricsGraphDef_226
    rw [combinatorics_graph_eq_lem_850 z hz hg h_ne_zero_hyp_186 s t, combinatorics_graph_eq_lem_850 z hz hg h_ne_zero_hyp_186 t s]

end Arithmetic2.MilnorWood.Order
