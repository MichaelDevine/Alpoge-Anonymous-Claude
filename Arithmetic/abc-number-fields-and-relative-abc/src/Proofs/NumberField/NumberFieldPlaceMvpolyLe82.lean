import Proofs.NumberField.NumberFieldPlaceMvpoly141
import Proofs.NumberField.NumberFieldFinrankRingHomLe3
import Proofs.NumberField.NumberFieldIdealLogEq2

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open scoped nonZeroDivisors

namespace AuxNs4715
variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_37 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem le_of_place_lem_90 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem log_le_lem_300 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : aux_sym_2211 x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem log_le_lem_537 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    aux_sym_2211 x ≤ Real.log B + aux_sym_2211 y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc aux_sym_2211 x ≤ Real.log (B * max 1 (house (y : F))) :=
        log_le_lem_300 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + aux_sym_2211 y := Real.log_mul (by linarith) (by linarith)

theorem place_ideal_ne_zero_of_finrank_lem (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExpDef F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExpDef F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * numberFieldLogDef_15 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExpDef F) ^ finrank ℚ F := by
            rw [numberFieldLogDef_15, ← Real.log_pow, Real.exp_log (by positivity)]

end AuxNs4715

open AuxNs4715 in
theorem aux_lem_26992 (hB : numberFieldPlaceProdDef_3) (hR : numberFieldPlaceDef_8) (hC : numberFieldFinrankLogDef_63) :
    AuxNs4715 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExpDef F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := place_ideal_ne_zero_of_finrank_lem x y hx (by linarith) hN
  obtain ⟨u, h_step_31596, hu⟩ := hB F _ (fun _ => 3 * finrankExpDef F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_step_31596
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExpDef F with h_step_44800
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : numberFieldLogDef_15 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h_step_256 : house (M : F) ≤ (3 * μ) ^ 2 :=
      le_of_place_lem_37 _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc aux_sym_2211 M ≤ Real.log ((3 * μ) ^ 2) := log_le_lem_300 M (one_le_pow₀ (by linarith)) h_step_256
      _ = 2 * numberFieldLogDef_15 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      le_of_place_lem_37 _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (le_of_place_lem_115 w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := log_le_lem_537 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (le_of_place_lem_90 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have h_step_45293 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left h_step_45293 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine le_of_place_lem_37 _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (le_of_place_lem_115 w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := log_le_lem_537 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

variable {F : Type} [Field F] [NumberField F]

private theorem eval_eq_lem_43 {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have aux_sym_8921 : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra aux_sym_8036
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero aux_sym_8036)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem eval_ne_zero_of_mvpoly_lem {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (aux_sym_6589 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have aux_sym_7047 : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [aux_sym_7047]
  rw [eval_eq_lem_43 hG, eval_eq_lem_43 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) aux_sym_6589 h1.symm

private theorem le_of_place_lem_124 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    aux_sym_2211 x ≤ Real.log B := by
  unfold aux_sym_2211
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem le_of_exp_lem_27 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    aux_sym_2211 x ≤ H := by
  unfold aux_sym_2211
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem aux_decl_739 (hB : AuxNs4798) (hC : numberFieldFinrankLogDef_63) (hSC : aux_sym_5167.AuxNs477.AuxNs5858)
    (hSA : aux_sym_5167.AuxNs477.AuxNs4181) (hSK : aux_sym_5167.AuxNs477.numberFieldMvpolyLogDef_3)
    (hV : aux_sym_5167.AuxNs477.AuxNs1152)
    (hR : aux_sym_5167.AuxNs477.AuxNs1212) (hTS : aux_sym_5167.AuxNs477.AuxNs4851)
    (h_step_32104 : aux_sym_5167.AuxNs477.numberFieldMvpolyDef_2) : numberFieldPlaceMvpolyDef_26 := by
  intro F _ _ q G H a b hG hH hcoeff hb aux_sym_6589 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, h_step_12597, hnorm⟩ := hB F a b hb
  set h := aux_sym_4157.ht ((a : F) / b)
  set μ := finrankExpDef F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have h_step_41509 : G ≠ 0 := by rintro rfl; simp at aux_sym_6589
  have h_step_40290 : 0 < μ := by linarith
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_11020 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have h_step_14704 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have aux_sym_8602 : 0 ≤ h := by linarith
  have h_step_47213 : Real.log (3 * μ * Real.exp h) = numberFieldLogDef_15 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp aux_sym_8602]
  have h_step_53970 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul h_step_40290.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (h_step_12597 w).1
  obtain ⟨j, hj, h_step_26091, hwx⟩ := hSC F q G h_step_41509 hG a₁ b₁ _ h_step_53970
  obtain ⟨-, h_step_37406, h_step_28788, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have aux_sym_1515 : eval ![a₁ + j * b₁, b₁] (mvpolyAevalDef_6 j G) = eval ![a₁, b₁] G := h_step_37406 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_ne_zero_of_mvpoly_lem hG hb₁ hab aux_sym_6589
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have h_step_26873 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_step_35353 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_step_21006 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_3605 : ∀ i, aux_sym_2211 (G.coeff i) ≤ H := fun i => le_of_exp_lem_27 hH (hcoeff i)
  have h_step_41736 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → aux_sym_2211 c ≤
      h + numberFieldLogDef_15 F :=
    fun c hc => (le_of_place_lem_124 hB1 hc).trans h_step_47213.le |>.trans (by linarith)
  have ha₁ : aux_sym_2211 a₁ ≤ h + numberFieldLogDef_15 F := h_step_41736 a₁ fun w => (le_max_left _ _).trans (h_step_12597 w).2
  have h_step_37923 : aux_sym_2211 b₁ ≤ h + numberFieldLogDef_15 F := h_step_41736 b₁ fun w => (le_max_right _ _).trans (h_step_12597 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_step_37923, ?_,
      ?_, ?_, ?_⟩
  · show aux_sym_5167.AuxNs477.auxDef_426 (aux_sym_5167.AuxNs477.aux_sym_4519 (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_step_28788]
    exact h_step_26091
  · rw [aux_sym_1515]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (h_step_12597 w).2
      have h_step_16121 := (le_max_right _ _).trans (h_step_12597 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (le_of_place_lem_124 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), h_step_47213]
    linarith [Real.log_le_log (by positivity) h_step_35353]
  · rw [h_step_26873]; exact hnorm
  · rw [aux_sym_1515]
    refine (hV F q G H a₁ b₁ hG hH h_step_3605).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_step_37923]
  · have h_step_3470 := hR F q (aux_sym_5167.AuxNs477.aux_sym_4519 (j : 𝓞 F) G) _ _ hb₁
      (show aux_sym_5167.AuxNs477.auxDef_426 _ _ _ ≠ 0 by rw [h_step_37406]; exact hv₁)
    rw [h_step_32104, hTS F q G a b a₁ b₁ hG hb hb₁ hab, h_step_26873] at h_step_3470
    rw [div_le_iff₀ h_step_21006]
    have : numberFieldMvpolyFinrankDef_55 q G a b = aux_sym_5167.AuxNs477.mvpolyFinrankIdealDef_2 q G a b := rfl
    rw [this]
    exact h_step_3470.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH h_step_3605 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left h_step_35353 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

private theorem eval_eq_of_mvpoly_lem_53 {R : Type} [CommRing R] {r : ℕ} (z : auxDef_13814 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : auxDef_13814 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : auxDef_13814 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem prod_le_of_number_field_place_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem le_of_number_field_place_lem_15 (hL : AuxNs1995) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        aux_sym_4393 x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have aux_sym_5417 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [aux_sym_5417] at key
  nlinarith

theorem aux_lem_10615 : ∀ (_ : numberFieldFinrankLogDef_63) (_ : AuxNs1995) (_ : numberFieldPlaceMvpolyDef_26) (_ : numberFieldDef_192)
    (_ : AuxNs2699) (_ : AuxNs936) (_ : AuxNs4715), numberFieldMvpolyFinrankDef_117 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_step_36023 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, h_step_13788, h_step_18595, hnorm, h_step_5984, h_step_3470, h_step_53808⟩ :=
    hP F q G H a b hG hH h_step_36023 hb hab hh
  set Y := eval ![x, y] (mvpolyAevalDef_6 j G) with h_step_47949
  obtain ⟨β, ζ, s₀, h_step_4607, hs₀, h_step_44107, h_step_13748, h_step_50320⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, h_step_53096, h_step_44340, hlu, h_step_9456, h_step_9445, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have h_step_43690 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have h_step_1004 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) h_step_43690
  have h_step_37626 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    prod_le_of_number_field_place_lem_2 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, h_step_23995, h_step_30245⟩ := hS F β ζ s₀ (x ^ K * ψ) h_step_4607 h_step_1004 h_step_37626
  obtain ⟨s', t', M, h_step_20222, aux_sym_7333, h_step_5770, hlt', h_step_5071⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_step_51966 : aux_sym_4157.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4393 x :=
    le_of_number_field_place_lem_15 hL x hx0 _ fun w => (hw w).2
  have hlφ : aux_sym_4393 (x ^ K * ψ) = K * aux_sym_4393 x + aux_sym_4393 ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) h_step_43690).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have h_step_15458 : aux_sym_2211 (x ^ K * ψ) ≤ K * aux_sym_2211 x + aux_sym_2211 ψ := by
    linarith [(aux_sym_5167.F.aux_lem_7820 F (x ^ K) ψ).1, aux_sym_5167.F.aux_le_lem_8553 aux_sym_5167.F.aux_lem_7820 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      aux_sym_6685 := hY
      ne := ⟨hs₀, hn₀, aux_sym_7333, hx0, h_step_1004⟩
      coeff := h_step_53808
      const := ⟨h_step_44107, h_step_53096, h_step_5770⟩
      value := h_step_5984
      point := ⟨h_step_13788, h_step_18595, h_step_51966⟩
      unit := ⟨h_step_13748, h_step_50320⟩
      aux_sym_5421 := ?_
      fld_2701 := ?_
      sizes := ⟨h_step_23995, (by linarith : aux_sym_2211 ρ' ≤ aux_sym_2211 β + 3 * numberFieldLogDef_15 F), h_step_44340, h_step_5071, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvpolyDef_215, eval_eq_of_mvpoly_lem_53, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_step_47949]
    · rw [← h_step_4607]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_step_20222
  · show K * aux_sym_4393 x + ((1 - 2 / (r : ℝ)) * aux_sym_4393 Y - numberFieldMvpolyFinrankDef_55 q G a b - numberFieldLogDef_15 F) ≤
      aux_sym_4393 (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show aux_sym_2211 (x ^ K * ψ) ≤ K * aux_sym_2211 x + aux_sym_4393 Y + r ^ 4 * numberFieldLogDef_15 F
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end
