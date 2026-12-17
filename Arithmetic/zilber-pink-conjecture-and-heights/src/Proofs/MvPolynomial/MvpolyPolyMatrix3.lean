import Proofs.General.Card8
import Proofs.MvPolynomial.MvpolyMatrixSubgroup3
import Proofs.MvPolynomial.MvpolyMatrixSubgroup
import Proofs.MvPolynomial.MvpolyMatrixComplexLt
import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem
import Proofs.MvPolynomial.MvpolyMatrixComplexEq7
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero9
import Proofs.MvPolynomial.MvpolyMatrixComplexLe8
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
theorem aux_lem_33488 : complexDef_334 → auxDef_4554 := by
  intro aux_sym_2838 R₀ hR
  refine ⟨80804, aux_sym_3620.aux_sym_10407 hR (aux_sym_3620.Le.aux_sym_224 (by norm_num) (aux_sym_3620.Le.add (aux_sym_3620.Le.aux_lem_283 le_rfl) (aux_sym_3620.Le.aux_lem_283 le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY h_step_55190 hρ ht hk => ?_⟩
  have h_step_36804 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have aux_sym_755 : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have aux_sym_5940 : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have aux_sym_6438 : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) h_step_36804) h_step_36804
      have aux_sym_6135 : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have h_step_46225 : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → AuxNs1675 (AuxNs1120 P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact aux_sym_2838 P a u η _ x k₁ hP hn hu aux_sym_5940 (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := aux_sym_2838 P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) aux_sym_5940
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have aux_sym_9255 : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → AuxNs1120 P s s' := fun s s' hs hd => by
    refine of_complex_norm_lem_30 hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have aux_sym_6603 : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, h_step_2478⟩ := aux_lem_117 hP (fun p => p.im - t.im) η aux_sym_5940
  obtain ⟨i, hi, h_step_14342⟩ := aux_lem_117 hP (fun p => p.re) η aux_sym_5940
  have hy := small j hj
  have hx := small i hi
  have aux_sym_3129 : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy aux_sym_3129 h_step_2478
  generalize 2 * i * η = x at hx x0 h_step_14342
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg aux_sym_3129]
  have aux_sym_8270 : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have aux_sym_1530 := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : AuxNs1120 P t (t + y * I) := aux_sym_9255 _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := h_step_46225 (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using h_step_2478 p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have aux_sym_7098 := h_step_46225 x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using h_step_14342 p hp)
    (by linarith) (abs_le.2 ⟨by linarith [aux_sym_1530.1], by linarith [aux_sym_1530.2]⟩)
  have aux_sym_9858 : AuxNs1120 P 0 x := aux_sym_9255 _ _ aux_sym_6603 (by rw [zero_sub, norm_neg, aux_sym_8270]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at aux_sym_7098
  exact ((((aux_iff_lem_542.2 s1).trans s2).trans (aux_sym_7098.symm AuxNs1120.symm)).trans (aux_iff_lem_542.2 (aux_sym_9858.symm _ _))).aux_sym_287 hk₂
    (aux_sym_9255 _ _ aux_sym_6603 (by rw [sub_self, norm_zero]; positivity))
end aux_sym_9078.aux_sym_6091
end

section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
theorem aux_lem_2836 : aux_sym_5475.aux_sym_2033 → aux_sym_5475.mvpolySubgroupComplexDef_12 → auxDef_899 → auxDef_4554 → aux_sym_5618 → mvpolySubgroupComplexDef → mvpolySubgroupSubmonoidDef_5 := by
  classical
  intro aux_sym_4350 aux_sym_10084 move two aux_sym_10448 aux_sym_6794 R₀ hR
  obtain ⟨C, aux_sym_10347, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 1) aux_sym_10347)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_step_55190 hρ h_step_9405 ⟨q₀, hq₀⟩ hj => ?_⟩
  have aux_sym_3836 : aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := aux_sym_6794 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ aux_sym_7136 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [aux_sym_7136]
  let act := mvpolySubgroupComplexDef_7 aux_sym_4350 hc hH b o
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
  have last : ∀ k (γ : Γ) x, AuxNs1675 r k f₀ (γ • x) → AuxNs1675 AuxStruct17 (k + 1) (el f₀) ((el x).map (auxDef_2809 γ.1)) :=
    fun k γ x a => aux_iff_lem_1861.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (aux_sym_10825.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : AuxNs473 g e => auxDef_2809 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
end aux_sym_9078.aux_sym_6091
end

section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}
theorem aux_lem_29212 : AuxNs382 → AuxNs459 → auxDef_8332 := by
  intro l1 aux_sym_1247 g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ aux_sym_5808 g, ∀ x, 0 ≤ aux_decl_70 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : aux_sym_5458 g) (x : aux_sym_6975 g → ℝ), aux_sym_2041 ℝ γ *ᵥ (aux_sym_2041 ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← aux_eq_lem_12344, mul_inv_cancel, aux_eq_lem_1697, one_mulVec]
  have aux_sym_5944 : ∀ (γ : aux_sym_5458 g) (B : ℝ), aux_sym_5701 B (aux_sym_2041 ℝ γ) → aux_sym_5701 B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg₀)
    refine aux_sym_3620.aux_le_lem_10282 (aux_sym_3620.aux_decl_526 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => aux_eq_lem_6098 aux_sym_1247 γ τ hτ x, aux_lem_30708 τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => aux_lem_13246 l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' h_step_42058 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨aux_sym_5944 _ _ ?_, aux_sym_5944 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (h_step_42058 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (h_step_42058 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change aux_decl_70 _ _ ≤ κ * aux_decl_70 _ _ ∧ aux_decl_70 _ _ ≤ κ * aux_decl_70 _ _
    rw [← hx γ x, aux_eq_lem_6098 aux_sym_1247 γ τ hτ, aux_eq_lem_6098 aux_sym_1247 γ τ' hτ']
    exact hE _
  · have e : aux_sym_822 τ' = J (Fin g) ℝ * aux_sym_9137 τ' := by
      unfold aux_sym_9137
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine aux_lem_16835 _ _ (of_matrix_lem_206 _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← aux_eq_lem_5456]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (aux_le_lem_998 τ B h i) (by linarith))
  · refine aux_lem_13246 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : aux_decl_70 τ _ ≤ κ * aux_decl_70 τ' _ := (hE (aux_sym_2041 ℝ γ *ᵥ x)).2
    rw [e, aux_eq_lem_6098 aux_sym_1247 γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine aux_lem_13246 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← aux_eq_lem_6098 aux_sym_1247 γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end aux_sym_9078.aux_sym_6091
end

section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
theorem aux_lem_13998 : auxDef_11107 → auxDef_13919 → AuxNs3175 → mvpolyComplexDistDef_3 → mvpolyComplexDistDef_8 := by
  classical
  intro aux_sym_8326 sep res aux_sym_7229 R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, aux_sym_8036⟩ := aux_sym_7229 d h X hX hS h0
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := aux_le_lem_7282 X Z hX aux_sym_5944
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have aux_sym_2439 : (0 : ℝ) < q := (Real.exp_pos _).trans_le aux_sym_1386
  have aux_sym_5980 : 0 < q := by exact_mod_cast aux_sym_2439
  have h_step_4248 : (q : ℂ) ≠ 0 := by exact_mod_cast aux_sym_5980.ne'
  have h_step_43684 : (q : ℝ) ≤ Real.exp Z := aux_sym_5010.trans (Real.exp_le_exp.2 (by linarith))
  have aux_sym_1266 : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have h_step_45986 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ AuxNs14,
      eval (aux_sym_7026 (Real.exp (2 * Real.pi) / q) y u) (mvpolyComplexDef_27 h) ≠ 0 := by
    intro y hy u hu
    refine aux_sym_8036 y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ aux_sym_2439]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left aux_sym_1386 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : aux_sym_7026 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ h_step_4248]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using aux_sym_1266
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos aux_sym_2439, aux_sym_5944, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) aux_sym_5010 aux_sym_2439.le (Real.exp_pos _).le
  have aux_sym_989 := h_step_45986 _ (mem_ball_self hε) I (by simp [AuxNs14])
  obtain ⟨hfin, D, hD0, h_step_16601, hD⟩ := aux_sym_8326 _ _ _ aux_sym_989
  have aux_sym_8921 : ((mvpolyComplexDef_27 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, h_step_52362⟩ := mvpoly_complex_ne_zero_lem_11 D hD0
  have h_step_32016 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((mvpolyComplexDef_27 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans h_step_16601
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, h_step_45986, hD, h_step_52362, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) aux_sym_8921, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ h_step_52362 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-aux_sym_7026 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [aux_sym_1389, mvpolyComplexDef_27]
  · obtain ⟨f, hf1, hf2, h_step_39363⟩ := res _ h X Z q A (fun i => o i) hS aux_sym_5980 h_step_43684 fun i => ⟨hA i, by simpa using h_step_32016 i⟩
    simp only [Int.cast_natCast, ← hb] at h_step_39363
    have aux_sym_706 : f ≠ 0 := by
      rintro rfl
      have := h_step_39363 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ h_step_4248) aux_sym_989 this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero aux_sym_706)
      (Polynomial.natDegree_X_mul aux_sym_706).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 aux_sym_1186)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ aux_sym_9071) (by positivity))
      push_cast
      gcongr
    have aux_sym_10106 : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ aux_sym_1389 (mvpolyComplexDef_27 h) (aux_sym_7026 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, h_step_39363, show eval _ (mvpolyComplexDef_27 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => aux_sym_10106 p p' (h7 p hp) (h7 p' hp')⟩
    · have := aux_sym_10106 p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact aux_sym_989 (by simpa [aux_sym_1389] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 aux_sym_9878)))
  · have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_step_34479 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have h_step_40041 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 aux_sym_6544)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) aux_sym_1266
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  h_step_17208]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_17208.le
    · rw [Real.exp_add, Real.exp_log  h_step_17208]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos h_step_17208, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) h_step_17208.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul h_step_43684 (h_step_32016 i) (by positivity) (by positivity)) h_step_40041 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 h_step_17208.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end aux_sym_9078.aux_sym_6091
end

section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}
theorem aux_le_lem_5013 (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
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
theorem aux_lem_29939 : aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → aux_sym_5475.auxDef_1825 → aux_sym_9833 → complexDef_271 → mvpolySubgroupSubmonoidDef_5 → aux_sym_2883 → aux_sym_8136 → complexDef_431 → aux_sym_5368 → auxDef_6945 → auxDef_3543 → mvpolyComplexDistDef_8 → complexDef_123 → auxDef_4949 → mvpolySubgroupExpDef_2 := by
  classical
  intro aux_sym_4350 _ aux_sym_3181 aux_sym_4865 aux_sym_10578 short aux_sym_2347 ch aux_sym_10044 aux_sym_1028 aux_sym_3679 ind bp h_step_39952 aux_sym_425 g c₀ R₀ hR hg₀ h_step_28007
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := aux_le_lem_5013 c₁ C c₀
  obtain ⟨_, -, aux_sym_10280⟩ := aux_sym_2347 g
  obtain ⟨_, -, E2⟩ := aux_sym_2347 (g + g)
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) b₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 2 h_step_28007)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun d e _ _ X h S Γ ρ hX aux_sym_2965 hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, aux_sym_6544⟩ := hc X hX
  have hF := aux_sym_425 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, aux_sym_8036, hD, ho, hfin, hnon, hcard, hsep, aux_sym_8683⟩ :=
    bp d h X hX aux_sym_2965 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := aux_sym_8036 a (mem_ball_self hε) I aux_mem_lem_199
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_step_40752 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_6258, hc0, hR, hk, h_step_39849, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_step_40752))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (aux_sym_3181 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (aux_sym_10578 _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_step_35208 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have aux_sym_2909 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_step_43665 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_step_39105 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_step_5869 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_step_43665 h_step_39105 h_step_5869 n1
  generalize X ^ c = W at n1 aux_sym_6544 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_37071 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_10441 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have aux_sym_9068 := (exp_le_lem_339 k 0 V h_step_43665 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, aux_sym_6589⟩ := h_step_39952 g
  have han : ∀ j (D : Set (complexDef_360 (g + g))), AnalyticOnNhd ℂ (auxDef_10143 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = auxDef_4909 fun j => auxDef_10143 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (aux_sym_6589 v).1]
  have hm : ∀ p ∈ S, ∀ j, auxDef_10143 j p.2.1 ∈ aux_sym_7103 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, auxDef_10143 j (auxDef_2809 γ.1 p.2.1) = auxDef_2809 (ρ j γ) (auxDef_10143 j p.2.1) := fun p hp γ j => by
    have := ((aux_sym_6589 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (aux_sym_6589 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (auxDef_10143 j p.2.1)) (sym (auxDef_10143 j q.2.1)) := fun p hp q hq κ hκ =>
    ((aux_sym_6589 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨h_step_30717, h₀⟩ := h_step_39849 0 (mem_ball_self h_step_6258.1)
  obtain ⟨ε', hε', h_step_42453⟩ := aux_sym_3679 _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_step_26692 := aux_sym_8036 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : aux_sym_7026 r y I ∈ ball (aux_sym_7026 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_step_16030, h_step_42392⟩ := aux_sym_1028 _ d e _ S Γ X r y hS hH hO h_step_26692
  obtain ⟨T₀, hT₀, hTS, h_step_44808⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AuxNs364 S r y β ∧ β I = aux_sym_5466 γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', aux_sym_7858⟩ := h_step_42453 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_step_16030 I aux_mem_lem_199 _ (hS.aux_sym_940 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_step_6258).1 a' hst).2.1
    rw [hc0, e0] at e2
    have aux_sym_755 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) aux_sym_7858).2.2.2.1 γ
    rw [← aux_eq_lem_10794 aux_sym_4350 γ _ (hH _ hq'), ← aux_eq_lem_10794 aux_sym_4350 γ _ (hH _ hq)] at aux_sym_755
    have aux_sym_6595 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.aux_sym_940 γ hγ _ hq'))).2 _ h_step_10441 e2).2.2.1 3 _ zero_le_three aux_sym_755
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.aux_sym_940 γ hγ _ hq))).2 _ (by linarith) aux_sym_6595).2.1 _ aux_sym_9068
  choose β γ hγ hβ h_step_45110 h_step_8540 using h1
  have h2 := fun i => (h_step_42392 _ (hβ i)).2
  choose aux_sym_5201 T hT hp0 hpX hper using h2
  have hM := fun i j => aux_sym_10044 g (aux_sym_5201 i) (fun u => auxDef_10143 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (complex_lem_293 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (auxDef_10143 j (a₀.β 0)) ∈ aux_sym_5808 g := hm _ h₀
  have hsa : ∀ v ∈ aux_sym_7103 g, ∀ δ : aux_sym_5458 g, aux_sym_47 δ.1 (sym v) ∈ aux_sym_5808 g := fun v aux_sym_6589 δ => by
    rw [← aux_eq_lem_10794 aux_sym_4350 δ v aux_sym_6589]
    exact ((aux_sym_4350 g).2.2.2 δ v aux_sym_6589).2.1
  have h_step_28227 : (a₀.map (auxDef_10143 false)).aux_decl_7 :=
    (((ch _ 0 a₀ h_step_6258).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, aux_sym_5201, fun i => ⟨T i, hT i⟩, _, a₀.map (auxDef_10143 false), fun j => sym (auxDef_10143 j (a₀.β 0)),
    ⟨hind, hr, h_step_26692, hT₀, hβ, fun β' hβ' => ?_, h_step_16030, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_step_28227, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_step_40041 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I aux_mem_lem_199
    obtain ⟨δ, hδ, hmem⟩ := h_step_44808 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_42392 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_step_45110, Equiv.symm_apply_apply, ← aux_eq_lem_9531 aux_sym_4350 _ _ _ (hH _ hq), aux_eq_lem_6990 aux_sym_4350 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_step_6258).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_step_28227).1 _ s1).1).2.1 ((a₀.map (auxDef_10143 false)).map (auxDef_2809 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := h_step_39849 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (aux_sym_4865 _ Unit AuxStruct17 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((aux_sym_4865 _ Unit AuxStruct17 (fun _ _ => True) k 1 _ _ (a₀.map (auxDef_10143 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (auxDef_2809 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_step_6258).1 _ hδ).2.1
    rw [hc0] at e2
    have aux_sym_7858 : Eqv (2 ^ k) (sym (auxDef_10143 j (a₀.β 0))) (sym (auxDef_10143 j (auxDef_2809 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.aux_sym_940 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, aux_eq_lem_10794 aux_sym_4350 _ _ (hm _ h₀ j)] at aux_sym_7858
    exact (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h_step_10441 aux_sym_7858).2.1 _
      (le_trans (by linarith) (aux_sym_9068.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := h_step_39849 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (aux_sym_8683 m Q hQ h_step_40041)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := aux_sym_8683 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← aux_eq_lem_10794 aux_sym_4350 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 aux_sym_6544)
  · have hI := (hβ i).2 I aux_mem_lem_199
    have e1 : Eqv (Real.exp V) (sym (auxDef_10143 j (a₀.β 0))) (sym (auxDef_10143 j (β i I).1)) := hE _ h₀ _ hI _ (h_step_8540 i) j
    have h_step_52889 : sym (auxDef_10143 j (β i I).1) ∈ aux_sym_5808 g := hm _ hI j
    have hp := (exp_le_lem_339 k (aux_sym_5201 i) V h_step_43665 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ aux_sym_5201 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((aux_sym_10280 _ (hs₀ j)).2.2.2 _ h_step_52889).2 _ hV1 e1
    have h_step_29830 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((aux_sym_10280 _ h_step_52889).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have aux_sym_7858 := (((aux_sym_10280 _ h_step_52889).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have aux_sym_755 := (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_step_29830 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le aux_sym_7858
      exact (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_step_29830 hV1) aux_sym_755).2.1 _ hVW
    · have e2 := (((aux_sym_10280 _ h_step_52889).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((aux_sym_5201 i : ℝ) - 2)]) hp)
      exact (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_step_29830 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ h_step_37071
end aux_sym_9078.aux_sym_6091
end
