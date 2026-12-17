import Proofs.Matrix.MatrixComplexNormLe5
import Proofs.MvPolynomial.MvpolyMatrixSubgroup20
import Proofs.Convex.ConvexMvpolyMatrixEq2
import Proofs.MvPolynomial.MvpolyMatrixFinrank42

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 aux_sym_8690 aux_sym_8070 AuxNs1120 aux_sym_6607 aux_iff_lem_1861 mem_of_complex_lem_128 aux_mem_lem_199 aux_le_lem_7719 prime_exp_le_lem_3)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_4729.AuxNs4961 (aux_sym_2926)
variable {D : AuxStruct54} {c c₀ c₁ c₂ c₃ c₄ h_step_17870 C : ℕ}
open Function.Periodic
def auxDef_7459 := aux_sym_2926 fun h : mvpolySubgroupSubmonoidDef_4 => h
def auxDef_8335 (D : AuxStruct54) := aux_sym_2926 fun h : auxDef_8825 => aux_sym_8482 h D
def auxDef_6166 (D : AuxStruct54) := aux_sym_2926 fun h : complexDef_431 => h D
def auxDef_1072 (D : AuxStruct54) (c₀ : ℕ) := aux_sym_2926 fun h : mvpolySubgroupExpDef => h D c₀

theorem aux_lem_1950 (two : aux_sym_2926 (fun h : aux_sym_9078.aux_sym_6091.aux_sym_7009 => h) C) : aux_sym_2926 (fun h : mvpolySubgroupSubmonoidDef_2 => h) (6 * C + 10) := by
  classical
  have aux_sym_10448 := aux_sym_9078.aux_sym_6091.aux_lem_30337 aux_sym_9078.aux_sym_6091.aux_lem_28013
  refine fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_step_55190 hρ h_step_9405 ⟨q₀, hq₀⟩ hj => ?_
  have aux_sym_3836 : aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := aux_sym_6794 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ aux_sym_7136 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [aux_sym_7136]
  let act := mvpolySubgroupComplexDef_7 hc hH b o
  let el : aux_sym_7136 S b o Set.univ → aux_sym_10005 g := fun p => ⟨p.1.1, infDist p.1.1 (aux_sym_1389 h b o), fun t => (σ p.1 t).1⟩
  let r : aux_sym_7136 S b o Set.univ → aux_sym_7136 S b o Set.univ → Prop := fun p q =>
    AuxNs1120 (aux_sym_1389 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : aux_sym_7136 S b o Set.univ) s, AuxNs1675 (AuxNs1120 (aux_sym_1389 h b o)) k x.1.1 s →
      ∃ y : aux_sym_7136 S b o Set.univ, y.1.1 = s ∧ AuxNs1675 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, aux_sym_6607.1 hs, aux_sym_6607.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := aux_iff_lem_1861.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.aux_lem_556 hP hn)⟩, rfl, aux_iff_lem_1861.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, aux_sym_9572, -, aux_sym_9278⟩ := h_step_9405 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (aux_sym_7136 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : aux_sym_7136 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) aux_sym_9572, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : aux_sym_7136 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := aux_sym_10448 Γ (aux_sym_7136 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ aux_sym_8070 (aux_sym_1389 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_step_55190 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' aux_sym_3836 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := aux_sym_9278 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨aux_sym_10825, G2⟩ := key
  have adj : ∀ x y, r x y → AuxStruct17 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, AuxNs1675 r k f₀ (γ • x) → AuxNs1675 AuxStruct17 (k + 1) (el f₀) ((el x).aux_sym_192 γ.1) :=
    fun k γ x a => aux_iff_lem_1861.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (aux_sym_10825.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : AuxNs473 g e => auxDef_2809 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
theorem aux_lem_4140 (two : aux_sym_2926 (fun h : aux_sym_9078.aux_sym_6091.aux_sym_7009 => h) C) : auxDef_7459 (6 * C + 10) :=
  fun g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 =>
  aux_lem_1950 two g d e h S Γ b o ρ Y hc (of_mvpoly_subgroup_lem hc) a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 (aux_sym_10578 g d e h Δ S Γ b o hc (of_mvpoly_subgroup_lem hc) hS h1 h2)
theorem aux_lem_1312 (h : aux_sym_4729.H.auxDef_2270 D c) : auxDef_8335 D c := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact aux_sym_3812 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.aux_sym_5420 j).comp ha.2.1 ha.2.2) t b)
theorem aux_lem_18192 (hc : aux_sym_4729.H.auxDef_2270 D c) : auxDef_6166 D (6 * c) := by
  have un := aux_lem_16277
  obtain ⟨c', he⟩ := aux_sym_2347 D
  refine fun m β T mp aux_sym_5420 m0 aux_sym_8421 p => ?_
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ AuxNs14 := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [AuxNs14] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have aux_sym_3415 := pos_of_mem_ball b
    exact aux_sym_3812 (mp (s (mem_ball_self aux_sym_3415))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg aux_sym_3415.le (by linarith))
      ((div_le_div_of_nonneg_left aux_sym_3415.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (aux_sym_5420.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := aux_lem_5444 (by positivity) (by positivity) (aux_lem_7241 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have aux_sym_9569 : ∀ n : ℕ, ∀ u ∈ AuxNs14, β (u + (n * m : ℕ)) = aux_sym_47 (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (aux_sym_324 _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (mem_of_complex_lem_128 u h _), ih, pow_succ']; exact (aux_sym_10662 _ _ _).symm
  have i0 := mp aux_mem_lem_199
  have rc : AuxNs3567 D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, aux_sym_2778⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((aux_lem_24325 D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have aux_sym_3129 : 0 < y := lt_of_le_of_lt (by positivity) aux_sym_2778
    have aux_sym_1399 : (y : ℂ) * I ∈ AuxNs14 := by simpa [AuxNs14] using aux_sym_3129
    lift γ to D.aux_sym_5807 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (aux_lem_24325 D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := aux_lem_27914 γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (aux_lem_24325 _ _).mem_toFinset.2 ((((((he _ (aux_sym_9938 γ (mp aux_sym_1399))).2 _ (aux_sym_9938 γ (mp (mem_of_complex_lem_128 _ aux_sym_1399 _)))).2 _ this).2 B' aux_sym_8407 aux_sym_6691
          (g2.trans aux_sym_5404)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [aux_sym_9569 j _ aux_sym_1399, Subgroup.coe_mul, Subgroup.coe_mul, aux_sym_10662, aux_sym_10662, Subgroup.coe_inv, aux_sym_3653])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.aux_sym_5807 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 aux_sym_8421 fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have aux_sym_9551 : T = 1 → ∃ b, AuxNs6770 D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, aux_sym_6438⟩ := aux_sym_5201 m1 mp aux_sym_5420 fun u hu => (p u hu).trans (h ▸ aux_sym_324 _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => aux_sym_6438 _ (by simpa [AuxNs14] using h))⟩, ?_⟩
    have aux_sym_1323 := norm_qParam_lt_one m1 aux_mem_lem_199
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 aux_sym_1323)
    rw [aux_sym_6438 _ aux_mem_lem_199, sub_zero] at this
    refine aux_sym_3812 i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (aux_lem_7241 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') aux_sym_8421 fun n => ?_).1, fun h => (aux_sym_9551 h).imp fun _ h => h.1,
    rc, p I aux_mem_lem_199 ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have aux_sym_6544 : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have aux_sym_1186 := norm_nonneg (β I)
    have aux_sym_9071 := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (mem_of_complex_lem_128 _ aux_mem_lem_199 _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) aux_sym_9071) ?_
      (le_trans (by linarith) aux_sym_9071)).2 _ (T ^ n).2 (aux_sym_9569 n I aux_mem_lem_199)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := aux_sym_9551 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [aux_sym_324]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2
theorem aux_lem_25059 (c₁ C c₀ : ℕ) : aux_sym_2926 (fun _ : True => aux_le_lem_7719 c₁ C c₀) (3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀) := by
  refine fun X hX => ⟨?_, ?_⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem aux_lem_29939 (aux_sym_3181 : aux_sym_298.auxDef_1825) (ind : aux_sym_9078.aux_sym_6091.auxDef_3543) (bp : aux_sym_2926 (fun h : aux_sym_9078.aux_sym_6091.aux_sym_4503 => h) c₁) (short : auxDef_7459 C) (ch : aux_sym_4729.H.auxDef_963 D c₂)
    (hf : auxDef_8335 D c₃) (aux_sym_10044 : auxDef_6166 D c₄) (hc : aux_sym_2926 (fun _ : True => aux_le_lem_7719 c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀) c) :
    auxDef_1072 D c₀ c := by
  classical
  refine fun g R d e _ _ X h S Γ hX aux_sym_2965 hz hS hcon h4 hO hA => ?_
  have hH := of_mvpoly_subgroup_lem hS
  obtain ⟨n1, aux_sym_6544⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, aux_sym_8036, hD, ho, hfin, hnon, hcard, hsep, aux_sym_8683⟩ :=
    bp d h X hX aux_sym_2965 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := aux_sym_8036 a (mem_ball_self hε) I aux_mem_lem_199
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_step_40752 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_6258, hc0, hR, hk, h_step_39849, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_step_40752))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (aux_sym_3181 _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_step_35208 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_step_43665, hV2, hV4, h_step_5869⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_step_35208 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have aux_sym_838 : 0 ≤ c₄ * (2 * Z) := by positivity
    have aux_sym_2364 : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 aux_sym_6544 ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_37071 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have aux_sym_9068 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact aux_le_lem_9885 zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (auxDef_2809 γ p.2.1) = aux_sym_47 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', AuxNs1675 AuxStruct17 k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_step_6258).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_step_6258).1 a' s).1.1).le) j
  obtain ⟨h_step_30717, h₀⟩ := h_step_39849 0 (mem_ball_self h_step_6258.1)
  obtain ⟨ε', hε', h_step_42453⟩ := aux_sym_3679 hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_step_26692 := aux_sym_8036 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : aux_sym_7026 r y I ∈ ball (aux_sym_7026 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_step_16030, h_step_42392⟩ := aux_sym_1028 _ d e _ S Γ X r y hS hO h_step_26692
  obtain ⟨T₀, hT₀, hTS, h_step_44808⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AuxNs364 S r y β ∧ β I = aux_sym_5466 γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', aux_sym_8407, aux_sym_6691, t, aux_sym_5404, aux_sym_9087⟩ := h_step_42453 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_step_16030 I aux_mem_lem_199 _ (hS.aux_sym_940 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have aux_sym_755 := aux_lem_27914 (R.ρ j γ) (hf g R a'' aux_sym_8407 t aux_sym_5404 j)
    rw [aux_sym_6691, aux_sym_9087, ← hact _ hq', ← hact _ hq, ← e0] at aux_sym_755
    rw [e1]
    exact aux_sym_3812 (hm _ h₀ j) (hm _ (hS.aux_sym_940 γ hγ _ hq) j) aux_sym_9068 (aux_lem_5444 (by positivity) (by positivity) e2 aux_sym_755)
  choose β γ hγ hβ h_step_45110 h_step_8540 using h1
  have h2 := fun i => (h_step_42392 _ (hβ i)).2
  choose aux_sym_5201 T hT hp0 hpX hper using h2
  have hM := fun i j => aux_sym_10044 (aux_sym_5201 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.aux_sym_5420 j).comp (complex_lem_293 (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, aux_sym_5201, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, h_step_26692, hT₀, hβ, fun β' hβ' => ?_, h_step_16030, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_step_6258, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (h_step_39849 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_step_40041 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I aux_mem_lem_199
    obtain ⟨δ, hδ, hmem⟩ := h_step_44808 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_42392 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_step_45110, Equiv.symm_apply_apply, ← aux_eq_lem_9531 _ _ _ (hH _ hq), aux_eq_lem_6990 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (auxDef_2809 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact aux_sym_3812 (hs₀ j) (aux_sym_9938 _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (aux_sym_9068.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := h_step_39849 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (aux_sym_8683 m Q hQ h_step_40041)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := aux_sym_8683 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 aux_sym_6544)⟩
  · have h_step_52889 := hm _ ((hβ i).2 I aux_mem_lem_199) j
    have hp : ((aux_sym_5201 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact aux_le_lem_9885 (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨aux_sym_3812 (hs₀ j) (aux_sym_9938 _ (hs₀ j)) hVW (aux_lem_5444 (by positivity) hV0 (aux_lem_5444 hV0 hV0 (h_step_8540 i j) (aux_sym_3812 h_step_52889
      (aux_sym_9938 _ h_step_52889) hp (hM i j).2.2.2.1)) (aux_lem_27914 _ (aux_lem_7241 (h_step_8540 i j)))), fun b hb => aux_sym_3812 (hs₀ j) hb.1 h_step_37071
      (aux_lem_5444 hV0 hV0 (h_step_8540 i j) (aux_sym_3812 h_step_52889 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩
end aux_sym_6671.aux_sym_4730.aux_sym_5800
