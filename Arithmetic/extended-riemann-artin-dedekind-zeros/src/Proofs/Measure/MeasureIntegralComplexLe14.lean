module

public import Proofs.Measure.MeasurableMeasureIntegralEq35
public import Proofs.Finset.ExpLogFinsetLe24

@[expose] public section

namespace aux_sym_10207.AuxNs1330.MeasureIntegralNs24

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

namespace MeasureIntegralNs

theorem aux_le_lem_6493 (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun u => g u - h u) s ≤ eVariationOn g s + eVariationOn h s := by
  refine iSup_le fun p => ?_
  calc _ ≤ ∑ i ∈ Finset.range p.1, (edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) +
        edist (h (p.2.1 (i + 1))) (h (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

theorem ennreal_le_lem_20 {h : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ K * |x - y|) :
    eVariationOn h (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  have hL : LipschitzOnWith (Real.toNNReal K) h (Set.Icc a b) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      simpa only [Real.dist_eq] using hl x hx y hy
  have h1 := hL.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
  have h2 : eVariationOn id (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    simpa only [Set.univ_inter] using eVariationOn_id (s := Set.univ) (Set.mem_univ a) (Set.mem_univ b)
  rw [h2, Function.comp_id] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK]
  rfl

theorem ennreal_le_lem_7 {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x < b → g x = k) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal |g b - k| := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  have ga : g a = k := hg a le_rfl hab'
  have key : ∀ x ∈ Set.Icc a b, x < b → g x = k := fun x hx hxb => hg x hx.1 hxb
  rcases le_total k (g b) with h | h
  · have hm : MonotoneOn g (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · rw [key x hx hxb]
          exact h
      · rw [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    rw [h1, ga]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have hm : MonotoneOn (fun x => -g x) (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · simp only [key x hx hxb]
          exact neg_le_neg h
      · simp only [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb, le_refl]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    have h2 := aux_le_lem_6493 (fun _ => (0 : ℝ)) (fun x => -g x) (Set.Icc a b)
    simp only [zero_sub, neg_neg] at h2
    rw [eVariationOn.constant_on (f := fun _ : ℝ => (0 : ℝ)) (s := Set.Icc a b)
      (Set.subsingleton_of_forall_eq 0 (by rintro _ ⟨x, -, rfl⟩; rfl)),
      zero_add, h1, ga] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_sub_comm]
    exact le_of_eq_of_le (by ring) (le_abs_self _)

theorem finset_sum_le_lem_53 (g : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) :
    eVariationOn g (Set.Icc 0 ((n : ℝ) * Δ)) ≤
      ∑ r ∈ Finset.range n, eVariationOn g (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := 0) (b := (n : ℝ) * Δ)
      (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at h
    push_cast
    rw [← h]
    exact add_le_add ih le_rfl

end MeasureIntegralNs

open MeasureIntegralNs in
theorem ennreal_le_of_complex_norm_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_step_36501 : 0 < Δ) (h_step_16249 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    eVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (20 * (1 + |γ|) * (1 + logDef_16 u0 T)) := by
  have h_step_6879 : 0 < u0 := by linarith
  have h_step_14704 : 0 ≤ 2 + |γ| := by positivity
  have h_step_12408 : (0 : ℝ) ≤ R * Δ := by positivity
  have aux_sym_4786 : 0 ≤ T := le_trans h_step_12408 hRT
  have aux_sym_7333 : 0 ≤ logDef_16 u0 T := by
    unfold logDef_16
    refine mul_nonneg h_step_6879.le (Real.log_nonneg ?_)
    have : 0 ≤ T / u0 := div_nonneg aux_sym_4786 h_step_6879.le
    linarith
  have hb1 : ∀ a : ℝ, 0 ≤ a → u0 / (u0 + a) ≤ 1 := fun a ha =>
    (div_le_one (by linarith)).2 (by linarith)
  have aux_sym_989 : ∀ a : ℝ, 0 ≤ a → 0 ≤ u0 / (u0 + a) := fun a ha => div_nonneg h_step_6879.le (by linarith)
  have h_step_40194 : ∀ z : ℝ, (R : ℝ) * Δ ≤ z → integralComplexFinsetDef γ ψ u0 T Δ R τ z = 0 := by
    intro z hz
    refine AuxNs1136.eq_zero_of_complex_lem_11 γ ψ u0 T Δ R τ fun r hr h => ?_
    have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    nlinarith [h.2]
  have hlip : ∀ a c : ℝ, 0 ≤ a → c ≤ T → ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c,
      |target γ ψ u0 T τ x - target γ ψ u0 T τ y| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |x - y| :=
    fun a c ha hc x hx y hy =>
      AuxNs1136.le_of_complex_norm_lem_11 hψ hu0 ha hx.1 (hx.2.trans hc) hy.1 (hy.2.trans hc) τ
  have h_step_12352 : eVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc ((R : ℝ) * Δ) T) ≤ ENNReal.ofReal ((2 + |γ|) * 2) := by
    refine (ennreal_le_lem_20 h_step_14704 fun x hx y hy => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith) h_step_14704))
    rw [h_step_40194 x hx.1, h_step_40194 y hy.1, show (0 : ℝ) - target γ ψ u0 T τ x - (0 - target γ ψ u0 T τ y) =
      -(target γ ψ u0 T τ x - target γ ψ u0 T τ y) by ring, abs_neg]
    refine (hlip _ _ h_step_12408 le_rfl x hx y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h_step_14704 (hb1 _ h_step_12408)) (abs_nonneg _)
  have h_step_40461 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ ≤ T →
      eVariationOn (target γ ψ u0 T τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal ((2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have h := ennreal_le_lem_20
      (mul_nonneg h_step_14704 (aux_sym_989 ((r : ℝ) * Δ) (by positivity)))
      (hlip ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) (by positivity) hr)
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  have hcell : ∀ r : ℕ, r + 1 < R →
      eVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have aux_sym_4352 : (r : ℝ) + 1 + 1 ≤ R := by exact_mod_cast hr
    have hr1 : ((r : ℝ) + 1 + 1) * Δ ≤ T := le_trans (by nlinarith) hRT
    have hr0 : ((r : ℝ) + 1) * Δ ≤ T := le_trans (by nlinarith) hr1
    have hab : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have aux_sym_4348 : u0 / (u0 + ((r : ℝ) + 1) * Δ) ≤ u0 / (u0 + r * Δ) :=
      div_le_div_of_nonneg_left h_step_6879.le (by positivity) (by nlinarith)
    have hS1 : eVariationOn (integralComplexFinsetDef γ ψ u0 T Δ R τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (2 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (ennreal_le_lem_7 hab fun x hx1 hx2 =>
        AuxNs1136.integral_of_complex_lem_2 γ ψ u0 T h_step_36501 (by omega : r < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h_step_34500 := AuxNs1136.integral_of_complex_lem_2 γ ψ u0 T h_step_36501 hr τ (u := ((r : ℝ) + 1) * Δ)
        (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h1 := AuxNs1136.integral_le_of_complex_norm_lem_3 (γ := γ) hψ hu0 h_step_36501 (r := r + 1) (by push_cast; exact hr1) τ
        (u := ((r : ℝ) + 1) * Δ) (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h2 := AuxNs1136.integral_le_of_complex_norm_lem_3 (γ := γ) hψ hu0 h_step_36501 (r := r) hr0 τ (u := ((r : ℝ) + 1) * Δ)
        hab le_rfl
      push_cast at h_step_34500 h1
      rw [h_step_34500]
      have h3 := abs_sub_le
        ((∫ v in ((r : ℝ) + 1) * Δ..((r : ℝ) + 1 + 1) * Δ, target γ ψ u0 T τ v) / Δ)
        (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))
        ((∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ)
      rw [abs_sub_comm (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))] at h3
      have h4 := mul_le_mul_of_nonneg_left aux_sym_4348 (mul_nonneg h_step_14704 h_step_36501.le)
      nlinarith
    refine (aux_le_lem_6493 _ _ _).trans ?_
    refine (add_le_add hS1 (h_step_40461 r hr0)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by have := aux_sym_989 (r * Δ) (by positivity); positivity)
      (by have := aux_sym_989 (r * Δ) (by positivity); positivity)]
    congr 1
    ring
  have hlast : ∀ n : ℕ, R = n + 1 →
      eVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤ ENNReal.ofReal (2 + (2 + |γ|)) := by
    intro n hn
    have h_step_11261 : (R : ℝ) = n + 1 := by rw [hn]; push_cast; ring
    have aux_sym_1930 : ((n : ℝ) + 1) * Δ ≤ T := by rw [← h_step_11261]; exact hRT
    have hab : (n : ℝ) * Δ ≤ ((n : ℝ) + 1) * Δ := by nlinarith
    have hS1 : eVariationOn (integralComplexFinsetDef γ ψ u0 T Δ R τ) (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal 2 := by
      refine (ennreal_le_lem_7 hab fun x hx1 hx2 =>
        AuxNs1136.integral_of_complex_lem_2 γ ψ u0 T h_step_36501 (by omega : n < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [h_step_40194 _ (by rw [h_step_11261]), zero_sub, abs_neg]
      obtain ⟨hc0, aux_sym_514⟩ := AuxNs1136.integral_le_of_complex_norm_lem (γ := γ) hψ h_step_6879 T h_step_36501 n τ
      rw [abs_of_nonneg hc0]
      exact aux_sym_514
    refine (aux_le_lem_6493 _ _ _).trans ?_
    refine (add_le_add hS1 ((h_step_40461 n aux_sym_1930).trans (ENNReal.ofReal_le_ofReal ?_))).trans
      (le_of_eq (ENNReal.ofReal_add (by norm_num) h_step_14704).symm)
    have := hb1 (n * Δ) (by positivity)
    have := aux_sym_989 (n * Δ) (by positivity)
    have : Δ * (u0 / (u0 + n * Δ)) ≤ 1 := by nlinarith
    nlinarith
  have h_step_7784 : ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ≤ Δ + logDef_16 u0 T :=
    sum_le_lem_298 h_step_6879 h_step_36501 aux_sym_4786 (by nlinarith)
  have h_step_35130 : eVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc 0 ((R : ℝ) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ + logDef_16 u0 T) + (2 + (2 + |γ|))) := by
    rcases Nat.eq_zero_or_eq_succ_pred R with hR | hR
    · rw [hR, Nat.cast_zero, zero_mul, Set.Icc_self,
        eVariationOn.subsingleton _ Set.subsingleton_singleton]
      exact bot_le
    set n := R.pred with h_step_53776
    have h_step_11261 : (R : ℝ) = n + 1 := by rw [hR]; push_cast; ring
    have hsplit := eVariationOn.Icc_add_Icc
      (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
      (b := (n : ℝ) * Δ) (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at hsplit
    rw [h_step_11261, ← hsplit]
    have h_step_29410 : eVariationOn (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 ((n : ℝ) * Δ)) ≤
          ENNReal.ofReal (∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (finset_sum_le_lem_53 _ h_step_36501.le n).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by
        have := aux_sym_989 (r * Δ) (by positivity); positivity]
      exact Finset.sum_le_sum fun r hr => hcell r (by rw [Finset.mem_range] at hr; omega)
    have hsum' : ∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ))) ≤
        3 * (2 + |γ|) * (Δ + logDef_16 u0 T) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h_step_7784) (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro r _ _
      have := aux_sym_989 (r * Δ) (by positivity)
      positivity
    refine (add_le_add (h_step_29410.trans (ENNReal.ofReal_le_ofReal hsum')) (hlast n hR)).trans
      (le_of_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hsplit := eVariationOn.Icc_add_Icc
    (fun u => integralComplexFinsetDef γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
    (b := (R : ℝ) * Δ) (c := T) h_step_12408 hRT (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  refine (add_le_add h_step_35130 h_step_12352).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg0 := abs_nonneg γ
  nlinarith [mul_nonneg hg0 aux_sym_7333]

end aux_sym_10207.AuxNs1330.MeasureIntegralNs24
