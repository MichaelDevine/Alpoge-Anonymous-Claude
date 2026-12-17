import Proofs.NumberField.NumberFieldPlaceMvpoly67
import Proofs.NumberField.NumberFieldPlaceFinrankNe
import Proofs.NumberField.NumberFieldFinrankExpLt
import Proofs.NumberField.NumberFieldFinrankNormEq3
import Proofs.NumberField.NumberFieldPlaceNormEq
import Proofs.NumberField.NumberFieldPlaceFinrankLe33

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace aux_sym_5167.Flat.One
open NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs122

variable {F : Type} [Field F] [NumberField F]

private theorem le_of_place_lem_115 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem le_of_place_lem_37 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem le_of_place_lem_124 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : aux_sym_2211 x ≤ c := by
  unfold aux_sym_2211
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (le_of_place_lem_37 h)

omit [NumberField F] in
private theorem lt_of_place_lem_8 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
private theorem le_of_place_lem_86 (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
private theorem le_of_place_lem_71 (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem eq_of_place_lem_68 (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

private theorem exp_le_lem_326 : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

private theorem place_ne_zero_of_finrank_log_lem (hB : numberFieldPlaceProdDef_3) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * finrankExpDef F) + aux_sym_4393 c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < finrankExpDef F := by linarith [(aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).2.1]
  have h3μ : (0 : ℝ) < 3 * finrankExpDef F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExpDef F) with h_step_50861
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_step_5457 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * aux_sym_4393 c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs1995.finrank_norm_eq_lem c hc, Real.exp_log hpos]
  have aux_sym_8200 : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExpDef F) := by
      simp only [h_step_50861, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact aux_sym_8200)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have aux_sym_6589 := hw v
    have e1 : finrankExpDef F * N v = T v / 3 := by simp only [h_step_50861]; field_simp
    have e2 : 3 * finrankExpDef F * N v = T v := by simp only [h_step_50861]; field_simp
    exact ⟨e1 ▸ aux_sym_6589.1, e2 ▸ aux_sym_6589.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

end AuxNs122

open AuxNs122 in
theorem aux_sym_1809 : auxDef_11073 := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν h_step_14042
  have hP : aux_sym_5167.AuxNs477.numberFieldPlaceFinrankDef_74 := aux_sym_5167.AuxNs477.aux_lem_22450 aux_sym_5167.F.aux_lem_19110
  have hC := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497
  have hμ : 2 ≤ finrankExpDef F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * finrankExpDef F := by linarith
  have h_step_5457 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have aux_sym_514 : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, aux_sym_2439, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero aux_sym_2439
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_31550 hB hP hC F p q hq
  have h_step_6802 : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -h_step_6802
  have h_step_28892 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := aux_sym_4157.ht ((p : F) / q) with hh
  have aux_sym_8602 : 0 ≤ h := by rw [hh]; unfold aux_sym_4157.ht; positivity
  have h_step_15489 : 0 ≤ Real.log (3 * finrankExpDef F) := Real.log_nonneg (by linarith)
  have h_step_25028 : 0 ≤ aux_sym_2211 Δ := Real.log_nonneg (le_max_left _ _)
  have h_step_12390 : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have h_step_54337 : 0 ≤ θ := by linarith
  obtain ⟨M, h_step_20107⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have h_step_43725 : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [h_step_20107]
  have aux_sym_7333 : ∀ w, 0 < M w := fun w => by rw [h_step_43725]; exact lt_max_of_lt_right (lt_of_place_lem_8 hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [h_step_43725]; exact le_max_left _ _
  have h_step_26101 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [h_step_43725]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * finrankExpDef F * Real.exp h := fun w => by rw [h_step_43725]; exact (hM w).2
  have h_step_20208 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * finrankExpDef F) + h) := by
    rw [← h_step_5457, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * finrankExpDef F) + h = Real.log (3 * finrankExpDef F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (aux_sym_7333 w) (hM3 w)
  have h_step_14679 := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_3630 F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * finrankExpDef F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * finrankExpDef F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, h_step_46145, hu0, aux_sym_1520⟩ := place_ne_zero_of_finrank_log_lem hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [aux_sym_7333 w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [aux_sym_7333 w]), Real.log_exp,
        Real.log_mul (by norm_num) (aux_sym_7333 w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457]
    have aux_sym_7472 : (Real.log (3 * finrankExpDef F) + aux_sym_4393 Δ) + (Real.log (3 * finrankExpDef F) + h) ≤
        θ - Real.log 4 := by linarith [h_step_14679.2.1]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_7472 hd.le])
  have h_step_41736 : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (aux_sym_1520 w).2 hz (le_of_place_lem_86 w _) (by have := aux_sym_7333 w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (aux_sym_7333 w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [h_step_26101 w, aux_sym_7333 w]
  have h_step_9664 : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← aux_sym_514]; norm_cast
    rw [e, eq_of_place_lem_68]; linarith [hP₁ w, aux_sym_7333 w]
  have h_step_30829 : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← aux_sym_514]; norm_cast
    rw [e, eq_of_place_lem_68]; linarith [h_step_26101 w, aux_sym_7333 w]
  have h_step_52751 : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← aux_sym_514]; norm_cast
    rw [e, eq_of_place_lem_68]; linarith [h_step_26101 w, hP₁ w, le_of_place_lem_71 w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← aux_sym_514]; norm_cast
    rw [e]
    have := le_of_place_lem_71 w (q₁ : F) (2 * p₁)
    rw [eq_of_place_lem_68] at this
    linarith [h_step_26101 w, hP₁ w, aux_sym_7333 w]
  have h_step_39849 : ∀ j : Fin 3, aux_sym_215 j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [aux_sym_215, aux_sym_196] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left h_step_46145 _, dvd_mul_of_dvd_left h_step_46145 _, hΔ, ?_⟩,
    ⟨le_of_place_lem_124 h_step_54337 fun w => h_step_41736 w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← aux_sym_514]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [h_step_39849 j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 h_step_28892)]
  · linarith
  · intro j; rw [h_step_39849 j]; fin_cases j
    exacts [le_of_place_lem_124 h_step_54337 fun w => h_step_41736 w _ (hbq w), le_of_place_lem_124 h_step_54337 fun w => h_step_41736 w _ (h_step_9664 w),
      le_of_place_lem_124 h_step_54337 fun w => h_step_41736 w _ (h_step_52751 w)]
  · intro w
    have aux_sym_10896 : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← aux_sym_514]; norm_cast
    have aux_sym_8738 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [aux_sym_10896, aux_sym_8738, map_mul, map_mul, ← mul_max_of_nonneg _ _ (le_of_place_lem_86 w _)]
    have h_step_388 : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [h_step_43725]
      refine max_le ?_ (le_max_right _ _)
      have h1 := le_of_place_lem_71 w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, eq_of_place_lem_68] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have h_step_54372 := (aux_sym_7333 w).ne'
    have aux_sym_8976 : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (aux_sym_1520 w).1 (aux_sym_7333 w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) exp_le_lem_326
      _ ≤ w (u : F) * M w := aux_sym_8976
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_388 (le_of_place_lem_86 w _)
  · have h_step_54353 : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have h_step_45966 : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have h_step_15765 : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs4798.ideal_lt_lem_9 h_step_54353
    have h_step_41110 : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd h_step_15765 (Ideal.absNorm_dvd_absNorm_of_le h_step_45966)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs4798.ideal_lt_lem_9 (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) h_step_54353
    have aux_sym_8683 : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← aux_sym_514]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← aux_sym_514]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast h_step_54353) hQ, e1, e2]; linear_combination (2 * (u : F)) * h_step_6802
    rw [aux_sym_8683, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (lt_of_place_lem_8 h_step_54353 w))]
      exact max_le (h_step_41736 w _ (h_step_9664 w)) (h_step_41736 w _ (h_step_30829 w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← h_step_5457, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have h_step_36284 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos h_step_41110
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end aux_sym_5167.Flat.One
