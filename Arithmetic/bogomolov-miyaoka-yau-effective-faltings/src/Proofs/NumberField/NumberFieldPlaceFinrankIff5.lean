import Proofs.NumberField.NumberFieldPlaceMvpoly67
import Proofs.NumberField.NumberFieldFinrankRingHomLt
import Proofs.NumberField.NumberFieldFinrankNormEq3
import Proofs.NumberField.NumberFieldFinrankLogLe7

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.One
open NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs6836

variable {F : Type} [Field F] [NumberField F]

theorem aux_iff_lem_122 (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ aux_sym_61 v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, aux_sym_61]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem aux_lem_136 (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    aux_sym_61 v (x * z) = aux_sym_61 v x + aux_sym_61 v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h1 : x * z ∈ v.asIdeal ^ (aux_sym_61 v x + aux_sym_61 v z + 1) := (aux_iff_lem_122 v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (aux_sym_61 v x + 1) := fun hm => by
      have := (aux_iff_lem_122 v hx _).1 hm; omega
    have aux_sym_10234 : z ∉ v.asIdeal ^ (aux_sym_61 v z + 1) := fun hm => by
      have := (aux_iff_lem_122 v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (aux_sym_61 v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (aux_sym_61 v z + 1) ∣ Ideal.span {z} := fun hd => aux_sym_10234 (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ aux_sym_61 v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((aux_iff_lem_122 v hx _).2 le_rfl)
    have h_step_43703 : v.asIdeal ^ aux_sym_61 v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((aux_iff_lem_122 v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := h_step_43703
    rw [hA, hB, show aux_sym_61 v x + aux_sym_61 v z + 1 = aux_sym_61 v x + aux_sym_61 v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (aux_sym_61 v x + aux_sym_61 v z) * v.asIdeal ∣ v.asIdeal ^ (aux_sym_61 v x + aux_sym_61 v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have aux_sym_8036 : v.asIdeal ^ (aux_sym_61 v x + aux_sym_61 v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left aux_sym_8036).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← aux_iff_lem_122 v hxz, pow_add]
    exact Ideal.mul_mem_mul ((aux_iff_lem_122 v hx _).2 le_rfl) ((aux_iff_lem_122 v hz _).2 le_rfl)

theorem aux_lem_108 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : aux_sym_61 v (x ^ k) = k * aux_sym_61 v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (aux_iff_lem_122 v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, aux_lem_136 v (pow_ne_zero _ hx) hx, ih]; ring

theorem aux_lem_7493 (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  SetLike.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

theorem aux_lem_32934 (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : aux_sym_61 v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (aux_iff_lem_122 v hz _).1 h1
  have a2 : ¬ k + 1 ≤ aux_sym_61 v z := fun hh => h2 ((aux_iff_lem_122 v hz _).2 hh)
  omega

theorem ideal_lem_18 (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ aux_sym_61 v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((aux_iff_lem_122 v hz _).2 le_rfl)

theorem aux_lem_14602 {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

theorem prod_mem_of_finset_lem_20 (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => aux_lem_14602 hvw _ _) h

theorem aux_lem_14203 {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, aux_sym_61 v x ≤ aux_sym_61 v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact prod_mem_of_finset_lem_20 _ (fun v => aux_sym_61 v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((aux_iff_lem_122 v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

theorem le_of_place_lem_86 (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

theorem ideal_log_le_of_finset_lem_3 (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (aux_sym_61 v z : ℝ) * aux_sym_127 v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_37899 := prod_mem_of_finset_lem_20 S (fun v => aux_sym_61 v z) _ fun v _ => ideal_lem_18 v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm h_step_37899)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have aux_sym_6589 : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (aux_sym_61 v z : ℝ) * aux_sym_127 v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ aux_sym_61 v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (aux_sym_6589 v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, aux_sym_127]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (aux_sym_6589 v) _) (by exact_mod_cast hN)

theorem ideal_log_le_lem_10 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * aux_sym_2211 z := by
  obtain ⟨-, h1, -, -, h2⟩ := AuxNs781.AuxStruct29.aux_lem_3630 F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem aux_lem_30658 : aux_sym_2211 (1 : 𝓞 F) = 0 := by simp [aux_sym_2211, NumberField.house]

theorem aux_le_lem_2234 (x : 𝓞 F) (k : ℕ) : aux_sym_2211 (x ^ k) ≤ k * aux_sym_2211 x := by
  induction k with
  | zero => simp [aux_lem_30658]
  | succ k ih =>
    rw [pow_succ]
    have := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F (x ^ k) x).1
    push_cast
    linarith

theorem le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem aux_le_lem_1985 (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem le_of_place_lem_124 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    aux_sym_2211 z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (aux_le_lem_1985 _ B (by linarith) h))

theorem le_of_place_lem_9 (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ aux_sym_2211 z := by
  rw [Real.posLog_eq_log_max_one (le_of_place_lem_86 w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (le_of_place_lem_115 w _))

theorem aux_le_lem_2736 (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

theorem place_norm_eq_lem {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem sum_le_lem_182 (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * aux_sym_2211 z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_2211 z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (le_of_place_lem_9 w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem place_finrank_le_lem {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * aux_sym_2211 z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← place_norm_eq_lem hz]
    obtain ⟨h0, -, -, -, h3⟩ := AuxNs781.AuxStruct29.aux_lem_3630 F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [sum_le_lem_182 z]

end AuxNs6836

open AuxNs6836 in
theorem aux_lem_20764 : AuxNs6836 := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.aux_sym_257 = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := aux_sym_215 f.1 a b with hl
  have h_step_17229 : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, h_step_36501, hθ⟩ := hb.mem
  have h_step_25862 : aux_sym_2211 l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * finrankExpDef F) with h_step_47527
  have hμ : 1 ≤ 3 * finrankExpDef F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp (aux_le_lem_9731 F)
    unfold finrankExpDef
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ aux_sym_2211 Δ := aux_le_lem_8466 Δ
  have h_step_54337 : 0 ≤ θ := by linarith
  have h_step_42243 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_127 v := fun v => Real.log_natCast_nonneg _
  have h_step_34072 : ∑ v ∈ S, (y v : ℝ) * aux_sym_127 v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * aux_sym_127 v ≤ ∑ v ∈ S, (aux_sym_61 v l : ℝ) * aux_sym_127 v := by
          refine Finset.sum_le_sum fun v aux_sym_6589 => mul_le_mul_of_nonneg_right ?_ (h_step_42243 v)
          have h1 := (hS v aux_sym_6589).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := ideal_log_le_of_finset_lem_3 S h_step_17229
      _ ≤ finrank ℚ F * aux_sym_2211 l := ideal_log_le_lem_10 h_step_17229
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left h_step_25862 hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => aux_lem_7493 v k
  have h_step_22995 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, h_step_33655, h_step_2905, h_step_42697, h_step_4577⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + aux_sym_2211 Δ) h_step_22995 (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * aux_sym_127 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * aux_sym_127 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v aux_sym_6589).1
          push_cast
          nlinarith [h_step_42243 v]
        have h2 := ideal_log_le_lem_10 h_step_36501
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have h_step_18346 : ∀ v ∈ S, aux_sym_61 v Y = y v := fun v aux_sym_6589 =>
    aux_lem_32934 v h_step_33655 (hc v (y v)).1 (hc v (y v)).2 (h_step_2905 v aux_sym_6589)
  have h_step_36684 : aux_sym_2211 Y ≤ L + (2 * θ + aux_sym_2211 Δ) := by
    have hB : 1 ≤ 3 * finrankExpDef F * Real.exp (2 * θ + aux_sym_2211 Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + aux_sym_2211 Δ)
      nlinarith
    have := le_of_place_lem_124 hB fun w => by
      have h := h_step_4577 w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have h_step_19288 : Δ ∣ Y := aux_lem_14203 h_step_36501 h_step_33655 fun v => by
    by_cases aux_sym_6589 : v ∈ S
    · rw [h_step_18346 v aux_sym_6589]; exact (hS v aux_sym_6589).2.1
    · exact (aux_iff_lem_122 v h_step_33655 _).1 (h_step_42697 v aux_sym_6589 _ (ideal_lem_18 v h_step_36501))
  have h_step_42515 : Y ^ f.e ≠ 0 := pow_ne_zero _ h_step_33655
  have h_step_50317 : Δ * Y ^ f.e ≠ 0 := mul_ne_zero h_step_36501 h_step_42515
  have h_step_52333 : (Y : F) ≠ 0 := by exact_mod_cast h_step_33655
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + aux_sym_2211 Δ + 2 * f.e * aux_sym_2211 Y with hν
  have h_step_5243 : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_27335 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * aux_sym_2211 l + f.e * (finrank ℚ F * aux_sym_2211 Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := aux_le_lem_2736 (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := sum_le_lem_182 l
            have := mul_le_mul_of_nonneg_left (place_finrank_le_lem h_step_33655) hi
            linarith
  obtain ⟨n, aux_sym_1930, hnS, h_step_42185, h_step_48919⟩ := hP F S (fun v => c v (aux_sym_61 v Δ)) (fun v => aux_sym_61 v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν h_step_5243 (by
        have h1 : ∑ v ∈ S, ((aux_sym_61 v Δ + 1 : ℕ) : ℝ) * aux_sym_127 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * aux_sym_127 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v aux_sym_6589).1
          have h2 : (aux_sym_61 v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v aux_sym_6589).2.1
          push_cast
          nlinarith [h_step_42243 v]
        have h2 := ideal_log_le_lem_10 h_step_50317
        have h3 : aux_sym_2211 (Δ * Y ^ f.e) ≤ aux_sym_2211 Δ + f.e * aux_sym_2211 Y := by
          have := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F Δ (Y ^ f.e)).1
          have := aux_le_lem_2234 Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left h_step_25862 hd.le
        rw [hν]
        nlinarith)
  have h_step_48181 : ∀ v ∈ S, aux_sym_61 v n = aux_sym_61 v Δ := fun v aux_sym_6589 =>
    aux_lem_32934 v aux_sym_1930 (hc v (aux_sym_61 v Δ)).1 (hc v (aux_sym_61 v Δ)).2 (hnS v aux_sym_6589)
  have h_step_5319 : ∀ v ∉ S, aux_sym_61 v Δ + f.e * aux_sym_61 v Y ≤ aux_sym_61 v n := fun v aux_sym_6589 => by
    have := (aux_iff_lem_122 v aux_sym_1930 _).1 (h_step_42185 v aux_sym_6589 _ (ideal_lem_18 v h_step_50317))
    rwa [aux_lem_136 v h_step_36501 h_step_42515, aux_lem_108 v h_step_33655] at this
  have aux_sym_2075 : Y ^ f.e ∣ n * l := aux_lem_14203 h_step_42515 (mul_ne_zero aux_sym_1930 h_step_17229) fun v => by
    rw [aux_lem_108 v h_step_33655, aux_lem_136 v aux_sym_1930 h_step_17229]
    by_cases aux_sym_6589 : v ∈ S
    · rw [h_step_18346 v aux_sym_6589]
      have := (hS v aux_sym_6589).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_step_5319 v aux_sym_6589
      generalize f.e * aux_sym_61 v Y = P at *
      omega
  obtain ⟨E, hE⟩ := aux_sym_2075
  have h_step_4308 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero aux_sym_1930 h_step_17229 hE
  have h_step_37882 : ∀ v, aux_sym_61 v n + aux_sym_61 v l = f.e * aux_sym_61 v Y + aux_sym_61 v E := fun v => by
    have := congrArg (aux_sym_61 v) hE
    rwa [aux_lem_136 v aux_sym_1930 h_step_17229, aux_lem_136 v h_step_42515 h_step_4308, aux_lem_108 v h_step_33655] at this
  have h_step_44462 : Δ ∣ E := aux_lem_14203 h_step_36501 h_step_4308 fun v => by
    have h1 := h_step_37882 v
    by_cases aux_sym_6589 : v ∈ S
    · rw [h_step_48181 v aux_sym_6589, h_step_18346 v aux_sym_6589] at h1
      have := (hS v aux_sym_6589).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_step_5319 v aux_sym_6589
      generalize f.e * aux_sym_61 v Y = P at *
      omega
  have h_step_49324 : Δ ∣ n := aux_lem_14203 h_step_36501 aux_sym_1930 fun v => by
    by_cases aux_sym_6589 : v ∈ S
    · rw [h_step_48181 v aux_sym_6589]
    · have := h_step_5319 v aux_sym_6589
      omega
  have hB : 1 ≤ 3 * finrankExpDef F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := aux_le_lem_8466 Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have h_step_47213 : Real.log (3 * finrankExpDef F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : aux_sym_2211 n ≤ L + ν := by
    rw [← h_step_47213]
    exact le_of_place_lem_124 hB fun w =>
      le_trans (le_mul_of_one_le_right (le_of_place_lem_86 w _) (le_max_left _ _)) (h_step_48919 w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ h_step_52333), h]
    ring
  have h_step_29637 : aux_sym_2211 E ≤ L + ν := by
    rw [← h_step_47213]
    refine le_of_place_lem_124 hB fun w => le_trans ?_ (h_step_48919 w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_place_lem_86 w _)
  have aux_sym_8999 : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have aux_sym_8200 : (f.e : ℝ) * aux_sym_2211 Y ≤ f.e * (L + 2 * θ + aux_sym_2211 Δ) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_8999
  have h_step_47187 : (f.e : ℝ) * (L + aux_sym_2211 Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_8999
  have h_step_34233 : 0 ≤ (f.e : ℝ) * θ := mul_nonneg aux_sym_8999 h_step_54337
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v aux_sym_6589 => ⟨h_step_18346 v aux_sym_6589, h_step_48181 v aux_sym_6589⟩⟩
  unfold AuxNs5708
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ aux_sym_2211 Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨h_step_33655, h_step_19288, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ aux_sym_2211 E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨h_step_4308, h_step_44462, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ aux_sym_2211 n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨aux_sym_1930, h_step_49324, ?_⟩
      push_cast
      nlinarith
  · show n * aux_sym_215 f.1 a b = Y ^ f.e * E
    exact hE

end aux_sym_5167.Flat.One
