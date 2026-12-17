import Proofs.MvPolynomial.MvpolyPolyMatrix

set_option autoImplicit false

open Complex Filter Topology Metric Function Function.Periodic Matrix
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_7103 AuxNs14)

namespace aux_sym_9078.aux_sym_6091

local notation "I∞" => comap Complex.im atTop

theorem complex_tendsto_lt_of_deriv_lem (h : ℝ) (hh : 0 < h) (w : ℂ → ℂ) (h_step_12639 : Periodic w h)
    (h_step_52569 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ w u) (h_step_10154 : ∀ u : ℂ, 0 < u.im → 0 < (w u).im)
    (h_step_18544 : ∀ u : ℂ, u.im ≤ 0 → w u = 0) : ∃ L : ℂ, 0 < L.im ∧ Tendsto w I∞ (𝓝 L) := by
  have aux_sym_8036 : ∀ u : ℂ, w u + I ≠ 0 := fun u => by
    by_cases hu : 0 < u.im
    · intro h0
      have := h_step_10154 u hu
      have h1 : (w u + I).im = 0 := by rw [h0]; simp
      simp at h1; linarith
    · rw [h_step_18544 u (not_lt.1 hu)]; simp
  set c : ℂ → ℂ := fun u => (w u - I) / (w u + I) with hc
  have h_step_27584 : Periodic c h := fun u => by simp only [hc, h_step_12639 u]
  have h_step_54580 : ∀ u : ℂ, 0 < u.im → ‖c u‖ < 1 := fun u hu => by
    have aux_sym_6739 := h_step_10154 u hu
    rw [hc, norm_div, div_lt_one (norm_pos_iff.2 (aux_sym_8036 u))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, I_re, I_im]
    nlinarith
  have hc_le : ∀ u : ℂ, ‖c u‖ ≤ 1 := fun u => by
    by_cases hu : 0 < u.im
    · exact (h_step_54580 u hu).le
    · simp [hc, h_step_18544 u (not_lt.1 hu)]
  have h_step_4582 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ c u := fun u hu =>
    ((h_step_52569 u hu).sub_const I).div ((h_step_52569 u hu).add_const I) (aux_sym_8036 u)
  have h_hol : ∀ᶠ z in I∞, DifferentiableAt ℂ c z := by
    have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
    exact this.mono fun z hz => h_step_4582 z hz
  have h_bd : BoundedAtFilter I∞ c := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)
    simpa using hc_le u
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  set G := cuspFunction h c with hG
  have h_step_41509 : DifferentiableAt ℂ G 0 := differentiableAt_cuspFunction_zero hh h_step_27584 h_hol h_bd
  have hlim : Tendsto c I∞ (𝓝 (G 0)) := tendsto_at_I_inf hh h_step_27584 h_hol h_bd
  have h_step_17067 : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam h q).im ∧ G q = c (invQParam h q) := by
    intro q hq aux_sym_2439
    have aux_sym_1386 : ‖q‖ < 1 := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [im_invQParam]
      have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 aux_sym_2439) aux_sym_1386
      have h2 : 0 < 2 * Real.pi := by positivity
      have : -h / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
      nlinarith
    · rw [hG, cuspFunction_eq_of_nonzero _ _ aux_sym_2439]
  have h_step_27738 : DifferentiableOn ℂ G (ball 0 1) := fun q hq => by
    by_cases aux_sym_2439 : q = 0
    · subst aux_sym_2439; exact h_step_41509.differentiableWithinAt
    · obtain ⟨aux_sym_6739, -⟩ := h_step_17067 q hq aux_sym_2439
      have := differentiableAt_cuspFunction hh.ne' h_step_27584 (h_step_4582 _ aux_sym_6739)
      rw [qParam_right_inv hh.ne' aux_sym_2439] at this
      exact this.differentiableWithinAt
  have h_step_3504 : ‖G 0‖ < 1 := by
    have hle : ‖G 0‖ ≤ 1 := by
      have := hlim.norm
      exact le_of_tendsto this (Eventually.of_forall fun u => hc_le u)
    by_contra hnot
    have h1 : ‖G 0‖ = 1 := le_antisymm hle (not_lt.1 hnot)
    have hmax : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun q hq => by
      show ‖G q‖ ≤ ‖G 0‖
      rw [h1]
      by_cases aux_sym_2439 : q = 0
      · rw [aux_sym_2439, h1]
      · obtain ⟨aux_sym_6739, he⟩ := h_step_17067 q hq aux_sym_2439; rw [he]; exact (h_step_54580 _ aux_sym_6739).le
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball h_step_27738 (mem_ball_self one_pos) hmax
    have hq : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp [mem_ball]; norm_num
    obtain ⟨aux_sym_6739, he⟩ := h_step_17067 _ hq (by norm_num)
    have := heq hq
    simp only [Function.const_apply] at this
    have h2 := h_step_54580 _ aux_sym_6739
    rw [← he, this, h1] at h2
    exact lt_irrefl _ h2
  have h_step_33630 : (1 : ℂ) - G 0 ≠ 0 := fun h0 => by
    have : G 0 = 1 := by linear_combination -h0
    rw [this, norm_one] at h_step_3504; exact lt_irrefl _ h_step_3504
  refine ⟨I * ((1 + G 0) / (1 - G 0)), ?_, ?_⟩
  ·
    have hns : 0 < Complex.normSq (1 - G 0) := Complex.normSq_pos.2 h_step_33630
    have hsq : Complex.normSq (G 0) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (G 0)]
    have key : (I * ((1 + G 0) / (1 - G 0))).im = (1 - Complex.normSq (G 0)) / Complex.normSq (1 - G 0) := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re, ← add_div]
      congr 1
      simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, Complex.normSq_apply]
      ring
    rw [key]
    exact div_pos (sub_pos.2 hsq) hns
  · have aux_sym_398 : ∀ᶠ u in I∞, w u = I * ((1 + c u) / (1 - c u)) := by
      have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
      refine this.mono fun u hu => ?_
      have h2 : (1 : ℂ) - c u ≠ 0 := fun h0 => by
        have : c u = 1 := by linear_combination -h0
        have := h_step_54580 u hu; rw [‹c u = 1›, norm_one] at this; exact lt_irrefl _ this
      rw [← mul_div_assoc, eq_div_iff h2, hc]
      field_simp [aux_sym_8036 u]
      ring
    refine Tendsto.congr' (EventuallyEq.symm aux_sym_398) ?_
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.add hlim).div (tendsto_const_nhds.sub hlim) h_step_33630)


def auxDef_2873 {g : ℕ} (k l : Fin g) : aux_sym_6959 g :=
  if h : k ≤ l then ⟨(k, l), h⟩ else ⟨(l, k), le_of_not_ge h⟩

theorem aux_eq_lem_7976 {g : ℕ} (x : complexDef_360 g) (k l : Fin g) : sym x k l = x (auxDef_2873 k l) := by
  unfold sym auxDef_2873; simp only [Matrix.of_apply]; split_ifs <;> rfl

theorem aux_eq_lem_6112 {g : ℕ} (x : complexDef_360 g) (k l : Fin g) : sym x k l = sym x l k := by
  rw [aux_eq_lem_7976, aux_eq_lem_7976]
  unfold auxDef_2873
  by_cases h1 : k ≤ l <;> by_cases h2 : l ≤ k
  · have : k = l := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

def complexSumDef_32 {g : ℕ} (a b : Fin g → ℝ) (x : complexDef_360 g) : ℂ := ∑ k, ∑ l, ((a k * b l : ℝ) : ℂ) * sym x k l

theorem aux_eq_lem_6473 {g : ℕ} (a b : Fin g → ℝ) (x : complexDef_360 g) :
    complexSumDef_32 (a + b) (a + b) x = complexSumDef_32 a a x + complexSumDef_32 b b x + 2 * complexSumDef_32 a b x := by
  have hs : complexSumDef_32 b a x = complexSumDef_32 a b x := by
    unfold complexSumDef_32
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [aux_eq_lem_6112 x l k]; push_cast; ring
  have e : complexSumDef_32 (a + b) (a + b) x = complexSumDef_32 a a x + complexSumDef_32 a b x + complexSumDef_32 b a x + complexSumDef_32 b b x := by
    unfold complexSumDef_32
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [e, hs]; ring

theorem aux_eq_lem_3656 {g : ℕ} (x : complexDef_360 g) (i j : Fin g) :
    complexSumDef_32 (Pi.single i 1) (Pi.single j 1) x = sym x i j := by
  unfold complexSumDef_32
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem aux_eq_lem_15700 {g : ℕ} (x : complexDef_360 g) (p : aux_sym_6959 g) :
    x p = (complexSumDef_32 (Pi.single p.1.1 1 + Pi.single p.1.2 1) (Pi.single p.1.1 1 + Pi.single p.1.2 1) x -
      complexSumDef_32 (Pi.single p.1.1 1) (Pi.single p.1.1 1) x - complexSumDef_32 (Pi.single p.1.2 1) (Pi.single p.1.2 1) x) / 2 := by
  rw [aux_eq_lem_6473, aux_eq_lem_3656 x p.1.1 p.1.2]
  have : x p = sym x p.1.1 p.1.2 := by
    rw [aux_eq_lem_7976]; unfold auxDef_2873; rw [dif_pos p.2]
  rw [this]; ring

theorem aux_eq_lem_1400 {g : ℕ} (x : complexDef_360 g) (v : Fin g → ℝ) :
    (complexSumDef_32 v v x).im = star v ⬝ᵥ ((sym x).map im *ᵥ v) := by
  unfold complexSumDef_32
  simp only [Complex.im_sum, star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.im_ofReal_mul]; ring

theorem aux_lt_lem_1354 {g : ℕ} (x : complexDef_360 g) (hx : x ∈ aux_sym_7103 g) (v : Fin g → ℝ) (aux_sym_6589 : v ≠ 0) : 0 < (complexSumDef_32 v v x).im := by
  rw [aux_eq_lem_1400]; exact (Matrix.posDef_iff_dotProduct_mulVec.1 hx.2).2 aux_sym_6589

theorem continuous_lem_27 {g : ℕ} (v : Fin g → ℝ) : Continuous (fun x : complexDef_360 g => complexSumDef_32 v v x) := by
  simp only [complexSumDef_32, aux_eq_lem_7976]
  fun_prop

theorem aux_ne_zero_lem_588 {g : ℕ} (i j : Fin g) : (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin g → ℝ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 i
  by_cases hij : j = i
  · subst hij; norm_num at h1
  · norm_num [Pi.single_apply, hij, Ne.symm hij] at h1

theorem le_of_exp_lem_4 {m : ℕ} (hm : 0 < m) (e : ℝ) (he : e = Real.exp (-2 * Real.pi * 1 / m)) :
    0 < 1 - e ∧ 1 ≤ (1 + e) / (1 - e) ∧ (1 + e) / (1 - e) ≤ 4 * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set a : ℝ := 2 * Real.pi / m with ha
  have ha0 : 0 < a := by positivity
  have h_step_15935 : e = Real.exp (-a) := by rw [he, ha]; congr 1; ring
  have he0 : 0 < e := by rw [h_step_15935]; exact Real.exp_pos _
  have he1 : e < 1 := by
    have h := Real.exp_lt_exp.2 (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    rw [h_step_15935]; exact h
  have h_step_48000 : e * (1 + a) ≤ 1 := by
    have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    rw [h_step_15935]; nlinarith [Real.exp_pos (-a)]
  have aux_sym_10627 : a * m = 2 * Real.pi := by rw [ha]; field_simp
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    by_cases h_step_41736 : e ≤ 1 / 2
    · nlinarith
    · have h3 : e * m + 2 * Real.pi * e ≤ m := by nlinarith [h_step_48000, aux_sym_10627, hm0]
      push_neg at h_step_41736
      nlinarith


theorem aux_sym_5201 : auxDef_13021 := by
  intro h_step_18441 h_step_25117 g m β hβ hmaps hm hper
  have hh : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let β' : ℂ → complexDef_360 g := fun u => if 0 < u.im then β u else 0
  have h_step_48356 : ∀ u : ℂ, 0 < u.im → β' u = β u := fun u hu => if_pos hu
  have h_step_37490 : ∀ u : ℂ, u.im ≤ 0 → β' u = 0 := fun u hu => if_neg (not_lt.2 hu)
  have h_step_12871 : Periodic β' (m : ℝ) := fun u => by
    have e : ((m : ℝ) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
    by_cases hu : 0 < u.im
    · have hu' : 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      rw [h_step_48356 _ hu', h_step_48356 _ hu, e]; exact hper u hu
    · have hu' : ¬ 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      simp only [β', if_neg hu, if_neg hu']
  have h_step_38061 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ β' u := fun u hu => by
    have aux_sym_398 : β' =ᶠ[𝓝 u] β := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hu] with z hz
      exact h_step_48356 z hz
    exact ((hβ u hu).differentiableAt).congr_of_eventuallyEq aux_sym_398
  have hw : ∀ v : Fin g → ℝ, v ≠ 0 → ∃ L : ℂ, 0 < L.im ∧ Tendsto (fun u => complexSumDef_32 v v (β' u)) I∞ (𝓝 L) :=
    fun v aux_sym_6589 => complex_tendsto_lt_of_deriv_lem (m : ℝ) hh _ (fun u => by simp only [h_step_12871 u])
      (fun u hu => by
        have hd := h_step_38061 u hu
        have e : (fun u => complexSumDef_32 v v (β' u)) =
            fun u => ∑ k : Fin g, ∑ l : Fin g, ((v k * v l : ℝ) : ℂ) * β' u (auxDef_2873 k l) := by
          funext u; simp only [complexSumDef_32, aux_eq_lem_7976]
        rw [e]
        first
        | (apply DifferentiableAt.sum; intro k _; apply DifferentiableAt.sum; intro l _
           exact (differentiableAt_pi.1 hd _).const_mul _)
        | fun_prop)
      (fun u hu => by rw [h_step_48356 u hu]; exact aux_lt_lem_1354 _ (hmaps hu) v aux_sym_6589)
      (fun u hu => by rw [h_step_37490 u hu]; simp [complexSumDef_32, aux_eq_lem_7976])
  have h_step_40667 : ∀ p : aux_sym_6959 g, ∃ ℓ : ℂ, Tendsto (fun u => β' u p) I∞ (𝓝 ℓ) := fun p => by
    obtain ⟨L1, -, h1⟩ := hw _ (aux_ne_zero_lem_588 p.1.1 p.1.2)
    obtain ⟨L2, -, h2⟩ := hw (Pi.single p.1.1 1) (by simp)
    obtain ⟨aux_sym_6390, -, h3⟩ := hw (Pi.single p.1.2 1) (by simp)
    refine ⟨(L1 - L2 - aux_sym_6390) / 2, ?_⟩
    have e : (fun u => β' u p) = fun u => (complexSumDef_32 (Pi.single p.1.1 1 + Pi.single p.1.2 1)
        (Pi.single p.1.1 1 + Pi.single p.1.2 1) (β' u) - complexSumDef_32 (Pi.single p.1.1 1) (Pi.single p.1.1 1) (β' u) -
        complexSumDef_32 (Pi.single p.1.2 1) (Pi.single p.1.2 1) (β' u)) / 2 := funext fun u => aux_eq_lem_15700 (β' u) p
    rw [e]; exact ((h1.sub h2).sub h3).div_const 2
  choose ℓ hℓ using h_step_40667
  have h_step_6004 : Tendsto β' I∞ (𝓝 ℓ) := tendsto_pi_nhds.2 hℓ
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  have h_step_23564 : ℓ ∈ aux_sym_7103 g := by
    refine ⟨Matrix.IsSymm.ext fun i j => aux_eq_lem_6112 ℓ j i, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ⦃x⦄ hx => ?_⟩⟩
    · exact Matrix.IsHermitian.ext fun i j => by simp [aux_eq_lem_6112 ℓ i j]
    · obtain ⟨L, hL, hT⟩ := hw x hx
      have hT' : Tendsto (fun u => complexSumDef_32 x x (β' u)) I∞ (𝓝 (complexSumDef_32 x x ℓ)) :=
        ((continuous_lem_27 x).tendsto ℓ).comp h_step_6004
      have := tendsto_nhds_unique hT' hT
      rw [← aux_eq_lem_1400, this]; exact hL
  have h_step_53029 : AuxNs6770 β ℓ := by
    refine ⟨h_step_23564, ?_⟩
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop I∞ := by
      rw [tendsto_comap_iff]
      have : (Complex.im ∘ fun y : ℝ => (y : ℂ) * I) = id := funext fun y => by simp
      rw [this]; exact tendsto_id
    refine (h_step_6004.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply]
    rw [h_step_48356 _ (by simpa using hy)]
  have h_step_32509 : ∀ p : aux_sym_6959 g, Periodic (fun u => β' u p) (m : ℝ) := fun p u => congrFun (h_step_12871 u) p
  have aux_sym_398 : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
  have h_step_52819 : ∀ p : aux_sym_6959 g, ∀ᶠ z in I∞, DifferentiableAt ℂ (fun u => β' u p) z := fun p =>
    aux_sym_398.mono fun z hz => differentiableAt_pi.1 (h_step_38061 z hz) p
  have aux_sym_7917 : ∀ p : aux_sym_6959 g, BoundedAtFilter I∞ (fun u => β' u p) := fun p => (hℓ p).isBigO_one ℝ
  set F : ℂ → complexDef_360 g := fun q p => cuspFunction (m : ℝ) (fun u => β' u p) q with h_step_29193
  have hF0 : F 0 = ℓ := funext fun p =>
    tendsto_nhds_unique (tendsto_at_I_inf hh (h_step_32509 p) (h_step_52819 p) (aux_sym_7917 p)) (hℓ p)
  have hinv : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam (m : ℝ) q).im := fun q hq aux_sym_2439 => by
    have aux_sym_1386 : ‖q‖ < 1 := by simpa using hq
    rw [im_invQParam]
    have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 aux_sym_2439) aux_sym_1386
    have h2 : 0 < 2 * Real.pi := by positivity
    have : -(m : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
    nlinarith
  have h_step_7965 : DifferentiableOn ℂ F (ball 0 1) := by
    refine differentiableOn_pi.2 fun p q hq => ?_
    by_cases aux_sym_2439 : q = 0
    · subst aux_sym_2439
      exact (differentiableAt_cuspFunction_zero hh (h_step_32509 p) (h_step_52819 p) (aux_sym_7917 p)).differentiableWithinAt
    · have := differentiableAt_cuspFunction hh.ne' (h_step_32509 p) (differentiableAt_pi.1 (h_step_38061 _ (hinv q hq aux_sym_2439)) p)
      rw [qParam_right_inv hh.ne' aux_sym_2439] at this
      exact this.differentiableWithinAt
  have h_step_23231 : Set.MapsTo F (ball 0 1) (aux_sym_7103 g) := fun q hq => by
    by_cases aux_sym_2439 : q = 0
    · rw [aux_sym_2439, hF0]; exact h_step_23564
    · have e : F q = β (invQParam (m : ℝ) q) := by
        funext p
        show cuspFunction (m : ℝ) (fun u => β' u p) q = _
        rw [cuspFunction_eq_of_nonzero _ _ aux_sym_2439, h_step_48356 _ (hinv q hq aux_sym_2439)]
      rw [e]; exact hmaps (hinv q hq aux_sym_2439)
  set t : ℂ := qParam (m : ℝ) I with ht
  have aux_sym_1982 : ‖t‖ = Real.exp (-2 * Real.pi * 1 / m) := by rw [ht, norm_qParam]; simp
  have aux_sym_8993 : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact norm_qParam_lt_one hh (by simp)
  have h_step_14620 : F t = β I := by
    funext p
    show cuspFunction (m : ℝ) (fun u => β' u p) (qParam (m : ℝ) I) = _
    rw [eq_cuspFunction hh.ne' (h_step_32509 p) I, h_step_48356 I (by simp)]
  have h_step_6258 : (⟨0, 1, F⟩ : aux_sym_10005 g).aux_decl_7 := ⟨one_pos, h_step_7965.analyticOnNhd isOpen_ball, h_step_23231⟩
  have hE := h_step_18441 g ⟨0, 1, F⟩ h_step_6258 t aux_sym_8993
  dsimp only at hE
  simp only [sub_zero] at hE
  rw [hF0, h_step_14620, aux_sym_1982] at hE
  obtain ⟨hK0, hK1, aux_sym_2065⟩ := le_of_exp_lem_4 hm _ rfl
  obtain ⟨C, -, h_step_12015⟩ := h_step_25117 g
  have aux_sym_8090 : sym ℓ ∈ aux_sym_5808 g := h_step_23564
  have h_step_52889 : sym (β I) ∈ aux_sym_5808 g := hmaps (show (0 : ℝ) < I.im by simp)
  obtain ⟨-, -, -, h4⟩ := h_step_12015 (sym ℓ) aux_sym_8090
  obtain ⟨-, h5⟩ := h4 (sym (β I)) h_step_52889
  have hsymm := (h5 _ hK1 hE).1
  obtain ⟨-, -, -, h_step_6129⟩ := h_step_12015 (sym (β I)) h_step_52889
  obtain ⟨-, h_step_5302⟩ := h_step_6129 (sym ℓ) aux_sym_8090
  have hfin := (h_step_5302 _ hK1 hsymm).2.1 _ aux_sym_2065
  refine ⟨ℓ, h_step_53029, ?_⟩
  first | exact hfin | (convert hfin using 1; push_cast; ring)

end aux_sym_9078.aux_sym_6091
