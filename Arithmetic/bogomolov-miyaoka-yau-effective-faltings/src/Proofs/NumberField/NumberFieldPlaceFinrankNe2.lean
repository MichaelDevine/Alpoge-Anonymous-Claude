import Proofs.NumberField.NumberFieldPlaceMvpoly72
import Proofs.NumberField.NumberFieldPlaceFinrankNe
import Proofs.NumberField.NumberFieldFinrankExpLt
import Proofs.NumberField.NumberFieldPlaceFinrankLe3
import Proofs.NumberField.NumberFieldPlaceNormEq
import Proofs.NumberField.NumberFieldPlaceFinrankLe33

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs122

variable {F : Type} [Field F] [NumberField F]

theorem aux_ne_lem_106 : numberFieldIdealDef_3 F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h

theorem finrank_ideal_le_lem_11 :
    Real.log (Ideal.absNorm (numberFieldIdealDef_3 F)) ≤ 2 * (finrank ℚ F * numberFieldFinrankLogDef_102 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_30864 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs :=
    NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have h_step_19598 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [h_step_30864]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd h_step_19598 (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h_step_8789 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical :=
    Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have aux_sym_5417 : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * numberFieldFinrankLogDef_102 F := by
    rw [numberFieldFinrankLogDef_102, h_step_30864, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold numberFieldIdealDef_3
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast h_step_19598.ne') (by exact_mod_cast h_step_8789.ne'), aux_sym_5417]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * numberFieldFinrankLogDef_102 F := by
    rw [← aux_sym_5417]
    exact Real.log_le_log (by exact_mod_cast h_step_8789) (by exact_mod_cast hR)
  linarith

end AuxNs122


open AuxNs122 aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs4798 aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42.AuxNs1492 in
theorem aux_sym_1809 : auxDef_11073 := by
  intro hB F _ _ x hx0 hx1
  have hP : aux_sym_5167.AuxNs477.numberFieldPlaceFinrankDef_74 := aux_sym_5167.AuxNs477.aux_lem_22450 aux_sym_5167.F.aux_lem_19110
  obtain ⟨h_step_38340, h_step_55639, -⟩ := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F
  obtain ⟨p, q, aux_sym_2439, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero aux_sym_2439
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have h_step_37999 : (q : F) ≠ 0 := by exact_mod_cast hq
  have h_step_38071 : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have h_step_42481 : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self h_step_38071]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExpDef F := by linarith
  have h_step_43670 : 0 ≤ aux_sym_4157.ht ((p : F) / q) := by unfold aux_sym_4157.ht; positivity
  have aux_sym_6822 : 0 ≤ numberFieldFinrankLogDef_47 2 F := by unfold numberFieldFinrankLogDef_47; positivity
  have h_step_52482 : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 h_step_37999)
  have h_step_16059 := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, h_step_50861⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2 -
      Real.log (finrankExpDef F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, finrankExpDef F * N w * max (w (p : F)) (w (q : F)) =
      Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) := by
    intro w
    rw [h_step_50861]; dsimp only
    rw [Real.exp_sub (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2 - Real.log (finrankExpDef F)),
      Real.exp_sub (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2), Real.exp_log hμ, Real.exp_log (h_step_52482 w)]
    have := (h_step_52482 w).ne'
    field_simp
  have aux_sym_8200 : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (numberFieldFinrankLogDef_47 2 F - 2 - Real.log (finrankExpDef F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [h_step_50861]
    calc ∏ w : InfinitePlace F, Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2 -
          Real.log (finrankExpDef F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2 -
          Real.log (finrankExpDef F) - Real.log (max (w (p : F)) (w (q : F))))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2 -
          Real.log (finrankExpDef F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (numberFieldFinrankLogDef_47 2 F - 2 - Real.log (finrankExpDef F)) -
            Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (ideal_lt_lem_9 hq), div_eq_mul_inv]
  have h_step_50788 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := ideal_ne_zero_lem_11 hq
  have h_step_9750 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (numberFieldIdealDef_3 F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero h_step_50788) (FractionalIdeal.coeIdeal_ne_zero.2 aux_ne_lem_106)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (numberFieldIdealDef_3 F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [aux_sym_8200, map_mul, Rat.cast_mul, ideal_lem_27, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (numberFieldIdealDef_3 F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact aux_ne_lem_106)
    have h_step_11020 : Real.log (finrankExpDef F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
      unfold finrankExpDef
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; ring
    have aux_sym_7560 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_step_42921 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * numberFieldFinrankLogDef_102 F ≤ numberFieldFinrankLogDef_47 2 F - 2 - Real.log (finrankExpDef F) := by
      rw [h_step_11020]; unfold numberFieldFinrankLogDef_47; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (numberFieldIdealDef_3 F) : ℕ) : ℝ) ≤
        Real.exp (finrank ℚ F * (numberFieldFinrankLogDef_47 2 F - 2 - Real.log (finrankExpDef F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans finrank_ideal_le_lem_11 ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N h_step_9750 (fun w => by rw [h_step_50861]; exact Real.exp_pos _) hnorm
  have h_step_18954 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (numberFieldIdealDef_3 F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (numberFieldIdealDef_3 F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ h_step_50788, one_mul]
  have h_step_50922 : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (numberFieldIdealDef_3 F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← h_step_18954]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, h_step_4123, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (h_step_50922 p (Ideal.subset_span (by simp)))
  obtain ⟨c, aux_sym_10160, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (h_step_50922 q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h_step_7190 : ∀ w, 0 < N w := fun w => by rw [h_step_50861]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [h_step_7190 w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤
      3 * Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (h_step_52482 w).le,
      by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (h_step_52482 w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have h_step_36547 : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have h_step_30241 : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) :=
    fun w => le_trans (by rw [← h_step_36547]; exact le_max_left _ _) (hU w).2
  have h_step_24342 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) :=
    fun w => le_trans (by rw [← h_step_36547]; exact le_max_right _ _) (hU w).2
  have h_step_55907 : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [h_step_55907, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [h_step_55907]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have h_step_54337 : 0 ≤ aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F := by linarith
  have he : Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F) =
      Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have h_step_4308 := Real.exp_pos (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2)
  have aux_sym_10106 : 6 * Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) ≤
      Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F) := by
    have h_step_19903 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have h_step_12529 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [h_step_19903]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left h_step_12529 h_step_4308.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2)) →
      aux_sym_2211 z ≤ aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F := by
    intro z hz
    have := aux_le_lem_2355 (Real.one_le_exp h_step_54337) (aux_le_lem_1985 fun w => (hz w).trans aux_sym_10106)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨h_step_4123, Ideal.sub_mem _ aux_sym_10160 h_step_4123⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have aux_sym_8036 : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 h_step_38071) (mul_ne_zero hu0 h_step_42481)) (mul_ne_zero hu0 h_step_37999)
    apply aux_sym_8036
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [h_step_30241 w]
  · exact hlh (c - a) fun w => by linarith [hwb w, h_step_30241 w, h_step_24342 w]
  · rw [hac]; exact hlh c fun w => by linarith [h_step_24342 w]
  · linarith
  · have hE : Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 3) * 2 ≤
        Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) := by
      have : Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 2) =
          Real.exp (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (aux_sym_4157.ht ((p : F) / q) + numberFieldFinrankLogDef_47 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← h_step_36547] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith

end aux_sym_5167.Flat.AuxNs21
