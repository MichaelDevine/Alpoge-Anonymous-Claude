import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs2082

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_8400 : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

theorem le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h

theorem aux_sym_2870 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : aux_sym_2211 x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold aux_sym_2211
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem log_le_of_place_lem_4 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ aux_sym_2211 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold aux_sym_2211
  exact Real.log_le_log hpos ((le_of_place_lem_115 w _).trans (le_max_right _ _))

theorem place_log_lem_5 (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = aux_sym_4393 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold aux_sym_4393
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem place_finrank_eq_lem_13 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

omit [NumberField F] in
theorem aux_le_lem_40 (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num

omit [NumberField F] in
theorem eq_of_place_lem_43 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end AuxNs2082

open AuxNs2082 in
theorem aux_lem_32292 : AuxNs2082 := by
  classical
  intro h_step_26780 h_step_12882 F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h_step_51424 := (h_step_12882 F y y).2.2.2.2.2.1 hy
  have aux_sym_6804 : 0 ≤ aux_sym_4393 y := h_step_51424.1
  have h_step_54600 : 1 ≤ aux_sym_7133 F := aux_le_lem_8400
  set g : InfinitePlace F → ℝ := fun w => (aux_sym_4393 y / finrank ℚ F - Real.log (w (y : F))) / r with h_step_39327
  have h_step_47391 : ∀ w : InfinitePlace F, (r : ℝ) * g w = aux_sym_4393 y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [h_step_39327]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (aux_sym_4393 y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [h_step_39327]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, place_finrank_eq_lem_13, place_log_lem_5 y hy]
    have : (finrank ℚ F : ℝ) * (aux_sym_4393 y / finrank ℚ F) = aux_sym_4393 y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (aux_sym_7133 F + g w) = finrank ℚ F * aux_sym_7133 F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (aux_sym_7133 F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * aux_sym_7133 F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, place_finrank_eq_lem_13, hg, add_zero]
  have aux_sym_8200 : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top]
    simp
  obtain ⟨ζ, -, aux_sym_4691, hζ⟩ := h_step_26780 F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) aux_sym_8200
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast aux_sym_4691
  have h_step_41963 : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ aux_sym_7133 F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (aux_sym_7133 F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h_step_41963 w])
  have hsplit : aux_sym_4393 ζ = finrank ℚ F * aux_sym_7133 F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (aux_sym_7133 F + g w)) := by
    rw [← place_log_lem_5 ζ aux_sym_4691, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have h_step_52458 : aux_sym_4393 ζ ≤ finrank ℚ F * aux_sym_7133 F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have h_step_19613 : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (aux_sym_7133 F + g w')) ≤
        Real.log (w (ζ : F)) - (aux_sym_7133 F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (aux_sym_7133 F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := aux_le_lem_40 w
    have hneg : Real.log (w (ζ : F)) - (aux_sym_7133 F + g w) ≤ 0 := by linarith [h_step_41963 w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (aux_sym_7133 F + g w)) ≤ Real.log (w (ζ : F)) - (aux_sym_7133 F + g w) := by
      nlinarith
    linarith
  have aux_sym_1930 : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 aux_sym_4691
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have h_step_10240 : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 aux_sym_1930
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ h_step_10240)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  have aux_sym_3898 : 0 ≤ aux_sym_2211 y - aux_sym_4393 y / finrank ℚ F := by
    have : aux_sym_4393 y / finrank ℚ F ≤ aux_sym_2211 y := by
      rw [div_le_iff₀ hd, mul_comm]
      exact h_step_51424.2
    linarith
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 aux_sym_1930
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact h_step_52458
  · refine aux_sym_2870 (add_nonneg (div_nonneg aux_sym_6804 hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have h_step_13026 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log h_step_13026]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (h_step_41963 w) hr'.le
    rw [mul_add, h_step_47391 w] at h1
    linarith
  · refine aux_sym_2870 (add_nonneg (div_nonneg aux_sym_3898 hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have h_step_428 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have h_step_13026 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have h_step_37935 : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [eq_of_place_lem_43, hk]
    have h_step_34304 : Real.log (w (α : F)) = aux_sym_4393 ζ - Real.log (w (ζ : F)) := by
      unfold aux_sym_4393
      rw [← h_step_37935, Real.log_mul h_step_428.ne' h_step_13026.ne']
      ring
    have h_step_41195 : -g w ≤ (aux_sym_2211 y - aux_sym_4393 y / finrank ℚ F) / r := by
      have h1 : Real.log (w (y : F)) ≤ aux_sym_2211 y := log_le_of_place_lem_4 y hy w
      have h3 : -g w = (Real.log (w (y : F)) - aux_sym_4393 y / finrank ℚ F) / r := by
        simp only [h_step_39327]
        ring
      rw [h3]
      gcongr
    refine (Real.log_le_iff_le_exp h_step_428).1 ?_
    have := h_step_19613 w
    rw [h_step_34304, hsplit]
    linarith

end aux_sym_5167.AuxNs477
