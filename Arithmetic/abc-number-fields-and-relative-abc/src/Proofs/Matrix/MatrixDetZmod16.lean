import Proofs.Topology.ZmodFilterDist3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

namespace AuxNs2344

private theorem aux_lem_32242 {K : Type} [Field K] {W : AuxStruct53 K} (g : auxDef_4947) (x : W.M.F) : aux_sym_2804 (g • x) =
    aux_sym_2804 x := by
  rw [aux_sym_2804, aux_sym_2804, ← dist_smul g x 0, aux_sym_9332]

private theorem aux_lem_10628 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {y : M.F} {R : ℝ}
    (hR : 0 ≤ R)
    (h : auxDef_4865 y 1 R) : aux_sym_10033.AuxNs2652 y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg,
        Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def aux_decl_114 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (aux_sym_6589 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, aux_sym_10033.AuxNs2652 (z a) (R a)) : aux_sym_10033.AuxStruct29 M k where
  g a := aux_sym_9362 K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [aux_sym_9362, Matrix.det_fin_two]
  aux_sym_6434 a b h e := h (aux_sym_6589 (by simpa [aux_sym_9362] using e.symm))
  z := z
  R := R
  int := hz

private theorem aux_injective_lem_49 {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a =>
        ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem aux_lem_26537 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (aux_sym_6589 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, aux_sym_10033.AuxNs2652 (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (aux_decl_114 v aux_sym_6589 z R hz).aux_sym_10349 ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [aux_decl_114, aux_sym_10033.AuxStruct29.aux_sym_378, aux_sym_9362, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n k : ℕ} {lam η : ℝ}

private theorem zmod_dist_le_lem_39 (S : AuxNs2966 aux_sym_1473 n lam η) {v : Fin k → ℕ}
    (aux_sym_6589 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → aux_sym_1473.M.F)
    (R : Fin k → ℕ)
    (hz : ∀ a, aux_sym_10033.AuxNs2652 (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0)
    (y : Fin k → S.W.M.F) :
    dist ((aux_decl_114 v aux_sym_6589 z R hz).aux_sym_347 (((0 : ℤ) : AlgebraicClosure (ZMod p)),
        ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.aux_decl_62 (aux_sym_5944 p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.aux_decl_62 (y a)) := by
  set D := aux_decl_114 v aux_sym_6589 z R hz
  have hQ : D.aux_sym_10349 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    aux_lem_26537 v aux_sym_6589 z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = aux_sym_10033.aux_sym_439 ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) :=
      fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, aux_decl_114, aux_sym_10033.aux_sym_439, aux_sym_9362]
  have e : D.aux_sym_347 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      aux_sym_5944 p (fun a => (v a : ℤ)) D.z 0 := by
    rw [aux_eq_lem_16577 p aux_sym_6589 aux_sym_1473.mass D hg, ← D.aux_eq_lem_13012 hQ, Int.cast_one]
  rw [e, AuxNs2966.aux_decl_62, ← aux_eq_lem_5917 p aux_sym_6589]
  exact dist_sum_le_lem_22 p aux_sym_6589 _ _ 0

private def auxDef_6539 {A : aux_sym_279} {k : ℕ} (E : aux_sym_10033.AuxStruct29 A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = aux_sym_9362 ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.AuxNs1526 (E.z a))
    (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : aux_sym_279.AuxNs3693 A k where
  toAuxStruct29 := E
  aux_sym_9587 a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem nnreal_eq_of_log_lem {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) {k R₀ : ℕ}
    (hk : 0 < k)
    (E : aux_sym_279.AuxNs3693 A k) (aux_sym_5603 : E.aux_sym_10349 (aux_sym_154 (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).aux_sym_181 = μ) (h_step_55639 : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_2728 (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_181 = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : aux_sym_154 (0, 1) ≠ 0 := aux_sym_5603.1
  have aux_sym_5734 : (E.aux_sym_5734 : ℝ) = k * R₀ := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  have fib := E.aux_eq_lem_13012 aux_sym_5603
  have mean : ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_181 = μ := by
    rw [aux_sym_6440.aux_sym_1080, ← fib, aux_sym_10033.AuxStruct29.sum_eq_lem_765 _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : aux_sym_740 ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1))) R₀ := by
    have := (AuxNs4126.aux_lem_5951 (E.aux_lem_3719 ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [aux_sym_5734]
    push_cast
    field_simp
  have fin := (aux_sym_279.aux_lem_29929 E.toAuxStruct29 E.fin (aux_sym_154 (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.aux_sym_2728 hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have aux_sym_9449 : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.fld_2069 E (0, 1) (isCoprime_zero_left.2 isUnit_one) aux_sym_5603
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.aux_sym_347 (aux_sym_154 (0, 1))) = (k : ℝ)⁻¹ * d.D (E.aux_sym_347 (aux_sym_154 (0, 1))) := by
    simpa using d.aux_sym_2338 (k : ℝ≥0)⁻¹ 0 (E.aux_sym_347 (aux_sym_154 (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [aux_sym_9449, aux_sym_5734] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem ne_of_log_lem {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (aux_sym_6589 : Function.Injective v)
    (aux_sym_10642 : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (aux_sym_5417 : 2 * Real.log V ≤ ε * aux_sym_8061 C₀ J)
    (hε : 0 ≤ ε) :
    AuxNs6603 ((k * k + k) * ε) fun p : aux_sym_4191 C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a,
          ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have h_step_39540 : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * aux_sym_8061 C₀ J :=
      fun m hm h =>
    le_trans (by gcongr) aux_sym_5417
  have pair : ∀ a b : Fin k, AuxNs6603 ε fun p : aux_sym_4191 C₀ J => a ≠ b →
      ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact AuxNs6603.aux_lem_362 hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (aux_sym_6589 (by exact_mod_cast e))
    refine (AuxNs6603.aux_lem_5863 hm (h_step_39540 _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast aux_sym_10642 a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast aux_sym_10642 b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, AuxNs6603 ε fun p : aux_sym_4191 C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := aux_sym_10642 a; omega
    refine AuxNs6603.aux_lem_5863 hm (h_step_39540 _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((AuxNs6603.aux_lem_4033 fun a => AuxNs6603.aux_lem_4033 (pair a)).aux_decl_400 (AuxNs6603.aux_lem_4033 one)).mono
      (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem aux_eq_lem_172 {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem log_le_lem_776 {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (aux_sym_5952 : 1 ≤ J)
    (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg aux_sym_5952).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem log_le_lem_396 {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t)
    (aux_sym_4070 : t ^ 6 ≤ l)
    (aux_sym_5270 : 0 ≤ k) (hk : k ≤ 2 * l) (aux_sym_7579 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2)
    (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have aux_sym_7933 : 0 ≤ l := le_trans (by positivity) aux_sym_4070
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) aux_sym_5270
        refine mul_le_mul_of_nonneg_right
            (mul_le_mul hk (pow_le_pow_left₀ aux_sym_7579 hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem aux_le_lem_2393 {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (aux_sym_4070 : t ^ 6 ≤ l) (aux_sym_6523 : 10 ^ 6 ≤ l)
    (h_step_25173 : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (aux_sym_5270 : 0 ≤ k) (hk : k ≤ 2 * l) (aux_sym_7579 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have aux_sym_7933 : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) aux_sym_4070
  have h_step_53081 : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR aux_sym_7579 (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have aux_sym_3490 : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := h_step_25173
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem log_le_lem_623 {t l J N : ℝ} (aux_sym_4070 : t ≤ l) (aux_sym_6523 : 10 ^ 6 ≤ l) (h_step_25173 : l ^ 20 ≤ J)
    (h_step_26998 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have aux_sym_7933 : 0 < l := by linarith
  have aux_sym_6704 : 1 ≤ J := (one_le_pow₀ (by linarith)).trans h_step_25173
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have aux_sym_5417 : Real.log J ≤ l := h_step_26998.trans aux_sym_4070
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right aux_sym_5417 (pow_nonneg aux_sym_7933.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := h_step_25173
    _ ≤ J ^ 9 := le_self_pow₀ aux_sym_6704 (by norm_num)
    _ ≤ N := hN

private theorem aux_le_lem_1542 {l k : ℝ} (aux_sym_6523 : 10 ^ 6 ≤ l) (aux_sym_5270 : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have aux_sym_7933 : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 aux_sym_7933
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ aux_sym_7933 (by norm_num)]; linarith
  have aux_sym_4128 : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ aux_sym_7933]; linarith
  have h_step_18895 : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 =
        l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem aux_le_lem_7428 {nu r Y aux_sym_5372 Ψ l t k : ℝ} (aux_sym_10686 : 0 ≤ nu) (aux_sym_6612 : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (aux_sym_6523 : 10 ^ 6 ≤ l) (aux_sym_8421 : 4 ≤ t)
    (aux_sym_4200 : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : aux_sym_5372 ≤ Y) : aux_sym_5372 ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have aux_sym_7933 : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) aux_sym_7933 hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ aux_sym_7933]
    nlinarith [pow_le_pow_left₀ aux_sym_6612 r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end AuxNs2344

theorem aux_lem_9478 (h_step_4789 : AuxNs3522) (h_step_19843 : auxDef_11911)
    (h_step_31005 : logDef_124)
    (h_step_44879 : AuxNs4020) : AuxNs2344 := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, aux_sym_2965, -⟩ := h_step_31005 hs
  have aux_sym_7625 : (10 : ℝ) ^ 6 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans ok.1
  have aux_sym_8854 : 57 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have aux_sym_4070 : aux_decl_268 s ^ 57 ≤ s.lam := ok.aux_le_lem_3895 aux_sym_8854
  have h_step_25173 : s.lam ^ 530 ≤ s.J := ok.aux_sym_501 aux_sym_5167.aux_sym_2357.AuxNs34.fld_299
  have h_step_26998 : Real.log s.J ≤ aux_decl_268 s := ok.2.2.2
  have hC : 198 * C ≤ aux_decl_268 s :=
    (aux_sym_5167.aux_sym_2357.aux_lem_22749 (by linarith only [(inferInstance : aux_sym_5167.aux_sym_2357.aux_sym_5701 C).le,
                                                   (aux_sym_5167.aux_sym_2357.AuxNs34.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ aux_decl_268 s := le_trans (by norm_num) aux_sym_7625
  have h_step_53724 : aux_decl_268 s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans aux_sym_4070
  have h_step_31717 : aux_decl_268 s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans aux_sym_4070
  have h_step_44344 : aux_decl_268 s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans h_step_53724
  have t11 : 11 * aux_decl_268 s ≤ s.lam := by nlinarith only [h_step_44344, aux_sym_7625, t1]
  have aux_sym_6523 : (10 : ℝ) ^ 6 ≤ s.lam := aux_sym_7625.trans h_step_31717
  have aux_sym_7933 : 0 < s.lam := by linarith only [aux_sym_6523]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [aux_sym_6523]
  have h_step_8576 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans h_step_25173
  have aux_sym_6704 : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans h_step_8576
  have h_step_23894 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans h_step_8576
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [aux_sym_6523]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans h_step_8576
  have h_step_13227 : s.J ≤ s.J ^ 10 := le_self_pow₀ aux_sym_6704 (by norm_num)
  have aux_sym_7579 : 0 ≤ R := AuxNs57.IsRat.aux_le_lem_620 st.rat
  obtain ⟨w, aux_sym_8393, h_step_47854, aux_sym_1715, h_step_33708, h_step_19840⟩ :=
      st.rat.aux_decl_82 hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have h_step_23774 : aux_sym_10033.AuxNs2652 w R₀ := hR₀ ▸ AuxNs2344.aux_lem_10628 (by linarith only [aux_sym_7579]) h_step_47854
  have h_step_17628 : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [aux_sym_7579])
  set g := (c.box i).g
  have aux_sym_5829 : ∀ t, aux_sym_10033.AuxNs2652 (g t • w) R₀ := fun t =>
    aux_iff_lem_984.1 ((aux_lem_28232 (g t) (δ := 1)).2 (aux_iff_lem_984.2 h_step_23774))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have aux_sym_8910 : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one aux_sym_7933.le).le.trans (by linarith only [l1])
  have aux_sym_5270 : 0 < k := by exact_mod_cast aux_sym_7933.trans_le aux_sym_8910
  have aux_sym_9143 : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have h_step_25808 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans h_step_13227)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at aux_sym_9143
      push_cast at aux_sym_9143
      linarith only [aux_sym_9143, pow_pos (by linarith only [aux_sym_6704] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, aux_sym_6589, h_step_6029, h_step_4522, h_step_6700, aux_sym_4200⟩ :=
      h_step_4789 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := aux_sym_2804 w) aux_sym_5270 m0 aux_sym_5829 (fun t => AuxNs2344.aux_lem_32242 _ _)
  have aux_sym_3596 : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.aux_sym_6434 hab (by simp [h_step_6029, aux_sym_9362, h])
  have h_step_8839 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero aux_sym_5270.ne' m0.ne')
  set Z := AuxNs2344.auxDef_6539 E v (k * m') h_step_6029 (fun a => by rw [h_step_4522]; exact aux_sym_8393.aux_sym_192 _)
      (fun a => (aux_sym_6589 a).2) h_step_8839 with h_step_28647
  have aux_sym_5603 : Z.aux_sym_10349 (aux_sym_154 (0, 1)) := ⟨by simp [aux_sym_154], fun a => by
    have := (aux_sym_6589 a).1
    simp [Z, AuxNs2344.auxDef_6539, aux_sym_10033.AuxStruct29.aux_sym_378, h_step_6029, aux_sym_9362, aux_sym_154]
    omega⟩
  have h_step_38456 : 2 ≤ s.lam * aux_decl_268 s ^ 2 :=
    le_trans (by linarith only [aux_sym_6523]) (le_mul_of_one_le_right aux_sym_7933.le (one_le_pow₀ t1))
  have h_step_49090 : (R₀ : ℝ) ≤ 3 * s.lam * aux_decl_268 s ^ 2 := by linarith only [h_step_17628, hR, h_step_38456]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact h_step_25808
  have hX := AuxNs2344.aux_le_lem_2393 t1 h_step_53724 aux_sym_6523 h_step_8576 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h_step_49090
  have h_step_43164 := AuxNs2344.log_le_lem_776 (by positivity) hX aux_sym_6704 h_step_26998
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    AuxNs2344.log_le_lem_396 C0 hC t1 h_step_53724 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h_step_49090 h_step_43164
  have h_step_27015 : (Z.aux_sym_5734 : ℝ) = k * R₀ := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, Z, AuxNs2344.auxDef_6539, h_step_6700]
  obtain ⟨aux_sym_7017, mean'⟩ := AuxNs2344.nnreal_eq_of_log_lem hA aux_sym_5270 Z aux_sym_5603 (fun a => h_step_6700 a) (B := B) (L := s.lam ^ 4)
      (μ := w.aux_sym_181)
    (fun a => by show d.D (E.z a) ≤ B; rw [h_step_4522]; exact (d.aux_eq_lem_5493 _ aux_sym_8393).trans_le aux_sym_1715)
    (fun a => by show (E.z a).aux_sym_181 = w.aux_sym_181; rw [h_step_4522]; exact (aux_eq_lem_2011 _ _).2)
        (by linarith only [h_step_19840]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.aux_sym_347 (aux_sym_154 (0, 1)) with hy
  have h_step_10213 : (Z.aux_sym_5734 : ℝ) ≤ s.lam ^ 5 := by
    rw [h_step_27015]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * aux_decl_268 s ^ 2) :=
          mul_le_mul hku h_step_49090 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * aux_decl_268 s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [aux_sym_6523]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have h_step_39491 : Real.log (2 * Z.H * Z.aux_sym_5734) ≤ s.lam ^ 5 := by
    rw [h_step_27015]
    exact h_step_43164.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have h_step_49687 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [h_step_4522]; exact (d.aux_eq_lem_5493 _ aux_sym_8393).trans_le aux_sym_1715
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ aux_sym_6704 (by norm_num)
  have h_step_23817 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_6 (C₀ := 10) hA le_rfl 5
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s ok Z h_step_10213 h_step_39491 h_step_49687
  have h_step_38524 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.eventually_le_lem_9 (C₀ := 10) le_rfl) s ok
  have h_step_4865 : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (aux_sym_6589 a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans h_step_25808
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, aux_sym_6523]
      _ = s.J ^ 11 := by ring
  have h_step_38651 : 2 * Real.log (s.J ^ 11) ≤ s.aux_sym_1530 7 * aux_sym_8061 10 s.J :=
    AuxNs2344.log_le_lem_623 h_step_31717 aux_sym_6523 h_step_8576 h_step_26998 h_step_38524
  have h_step_34090 := AuxNs2344.ne_of_log_lem (C₀ := 10) (J := s.J) aux_sym_3596 (fun a => (aux_sym_6589 a).1) h_step_4865 h_step_38651
    (by unfold Sc.aux_sym_1530; exact pow_nonneg (inv_nonneg.2 aux_sym_7933.le) _)
  have good := (st.good.aux_decl_400 h_step_23817).aux_decl_400 h_step_34090
  have hε : ς + s.aux_sym_1530 5 + (k * k + k) * s.aux_sym_1530 7 ≤ ς + 2 * s.aux_sym_1530 3 := by
    have := AuxNs2344.aux_le_lem_1542 aux_sym_6523 (Nat.cast_nonneg k) hku
    unfold Sc.aux_sym_1530
    linarith only [this]
  set Q : aux_sym_4191 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ AuxNs4698 (T.low p) c I δ (uo p) with hQ
  set h_step_6396 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • aux_sym_5944 (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with h_step_24066

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 :=
          ⟨_, rfl⟩
  have h_step_5570 : Ψ ≤ aux_sym_2804 w ^ 2 - aux_sym_2804 ((k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 + 4 * aux_sym_2804 w ^ 2 / k := by
    rw [hΨ]; exact aux_sym_4200
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have h_step_54180 : s.aux_sym_1530 5 ≤ 1 / 2 := by
    unfold Sc.aux_sym_1530
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), aux_sym_6523]
  have h_step_46704 : 0 ≤ s.aux_sym_1530 5 := by unfold Sc.aux_sym_1530; exact pow_nonneg (inv_nonneg.2 aux_sym_7933.le) _
  have aux_sym_8819 : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast aux_sym_5270)
  have aux_sym_5336 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_5270
  have aux_sym_7011 : ∀ p : aux_sym_4191 10 s.J, ((dist (A.auxDef_6224 p.1 u) ((𝒮 p).aux_decl_62 (uo p)) ≤ e ∧
      AuxNs4698 (T.low p) c I δ (uo p)) ∧
      (∀ E' : aux_sym_10033.AuxStruct29 (A.res p.1).M k, Z.AuxNs3959 p.1 E' → ∀ x : ℤ × ℤ, E'.aux_sym_10349 (x.1, x.2) →
        dist (A.auxDef_6224 p.1 (Z.aux_sym_347 (aux_sym_154 x))) (E'.aux_sym_347 (x.1, x.2)) ≤ s.aux_sym_1530 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.auxDef_6224 p.1 y.aux_sym_2728) ((𝒮 p).aux_decl_62 (h_step_6396 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      AuxNs2344.aux_injective_lem_49 (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := AuxNs2344.aux_decl_114 (M := (A.res P).M) v hc (fun a => A.auxDef_6224 P (E.z a)) E.R
      (fun a => aux_sym_279.aux_lem_9393 _ (E.int a)) with h_step_42058
    have h_step_23599 : Z.AuxNs3959 P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have aux_sym_4892 : dist (A.auxDef_6224 P w) ((𝒮 p).aux_decl_62 (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.auxDef_6224 P u) _).trans
          (add_le_add ((aux_lem_20003 P w u).trans (by linarith only [h_step_33708])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.auxDef_6224 P y.aux_sym_2728) (A.auxDef_6224 P y) ≤ 2 := by
        refine (aux_lem_20003 P _ _).trans ?_
        rw [show y.aux_sym_2728 = y.aux_sym_366 (-y.aux_sym_181) from rfl, aux_sym_6440.dist_eq_lem_42 (aux_eq_lem_4943 A),
            abs_neg, mean']
        linarith only [h_step_19840]
      have h_step_19014 : E'.aux_sym_10349 (((0 : ℤ) : AlgebraicClosure (ZMod P)),
          ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        AuxNs2344.aux_lem_26537 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' h_step_23599 (0, 1) h_step_19014
      have f2 := AuxNs2344.zmod_dist_le_lem_39 (𝒮 p) hc (fun a => A.auxDef_6224 P (E.z a)) E.R
        (fun a => aux_sym_279.aux_lem_9393 _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have aux_sym_2616 : ∑ a, dist (A.auxDef_6224 P (E.z a)) ((𝒮 p).aux_decl_62 (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.auxDef_6224 P (E.z a)) ((𝒮 p).aux_decl_62 (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [h_step_4522, aux_eq_lem_8263, AuxNs2966.aux_eq_lem_13208, _root_.dist_smul]
          exact aux_sym_4892
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.auxDef_6224 P y) ((𝒮 p).aux_decl_62 (h_step_6396 p)) ≤ s.aux_sym_1530 5 + (2 + e) := by
        simp only [h_step_24066, hq, ↓reduceIte]
        rw [AuxNs2966.eq_of_nnreal_lem_250, hy, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans aux_sym_2616))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [aux_sym_5336])]
        linarith only [this, mul_nonneg (sub_nonneg.2 aux_sym_5336) h_step_46704]
      linarith only [dist_triangle (A.auxDef_6224 P y.aux_sym_2728) (A.auxDef_6224 P y) ((𝒮 p).aux_decl_62 (h_step_6396 p)), e1, e2, h_step_54180]
    · have h_step_21241 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, aux_sym_6523]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ aux_sym_6704 (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, aux_sym_9143]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : aux_sym_7243 P) ≠ ((v a : ℕ) : aux_sym_7243 P)) →
          dist (A.auxDef_6224 P ((k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 ((x : ℚ), 1)))
              ((k : ℝ≥0)⁻¹ • E'.aux_sym_228.aux_sym_347 ((x : aux_sym_7243 P), 1)) ≤
            s.aux_sym_1530 5 := fun x hx => by
        have h_step_4871 : E.aux_sym_10349 ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_6029] at h
          simp [aux_sym_9362] at h
          have : x = v a := by exact_mod_cast
                                 (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have h_step_26034 : E'.aux_sym_10349 ((((x : ℤ)) : AlgebraicClosure (ZMod P)),
            ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          AuxNs2344.aux_lem_26537 _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' h_step_23599 ((x : ℤ), 1) h_step_26034
        have h_step_50438 := h_step_26034
        rw [Int.cast_natCast, Int.cast_one] at h_step_50438
        simp only [aux_sym_154, Int.cast_natCast, Int.cast_one] at f
        rw [E.aux_eq_lem_13012 h_step_4871, E'.aux_eq_lem_13012 h_step_50438, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
        exact (mul_le_of_le_one_left dist_nonneg aux_sym_8819).trans f
      have mv := AuxNs57.dist_le_lem_96 P (m := k * m' - 1) h_step_21241 h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.aux_sym_228.aux_sym_347 (x, 1))
        (fun a => ((v a : ℕ) : aux_sym_7243 P)) hξ
      have h_step_21521 := AuxNs2344.aux_eq_lem_172 hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have h_step_56152 : dist (g P • A.auxDef_6224 P w) (A.auxDef_6224 P w) ≤ 3 * √Ψ + 2 * s.aux_sym_1530 5 := by
        rw [hΨ, ← h_step_21521]
        exact mv
      rw [← AuxNs2966.dist_eq_lem_118 (𝒮 p), AuxNs2966.aux_eq_lem_13208]
      have t1 : dist (g P • (𝒮 p).aux_decl_62 (uo p)) (g P • A.auxDef_6224 P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact aux_sym_4892
      linarith only [dist_triangle4 (g P • (𝒮 p).aux_decl_62 (uo p)) (g P • A.auxDef_6224 P w) (A.auxDef_6224 P w)
          ((𝒮 p).aux_decl_62 (uo p)),
        dist_comm (A.auxDef_6224 P w) ((𝒮 p).aux_decl_62 (uo p)), t1, h_step_56152, aux_sym_4892, h_step_54180]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.aux_decl_53]⟩
  have h_step_23980 : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := aux_sym_2965 (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.aux_decl_53 n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have aux_sym_5010 : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.aux_decl_53]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [aux_sym_8910, aux_sym_6523])
  have hlk : (s.aux_sym_9989 : ℝ) ≤ k := by rw [Sc.aux_sym_9989, Real.coe_toNNReal _ aux_sym_7933.le]; exact aux_sym_8910
  have h_step_14195 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 :=
      fun a => (h_step_4865 a).trans (pow_le_pow_right₀ aux_sym_6704 (by norm_num))
  have h_step_51502 : ∀ p, Q p → aux_sym_34 (aux_sym_9859 I') (h_step_6396 p) ∧ AuxNs4698 (T.low p) c I' (δ + 2) (h_step_6396 p) := fun p hq => by
    simp only [h_step_24066, hq, ↓reduceIte]
    have num := h_step_19843 hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      AuxNs2344.aux_injective_lem_49 (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact h_step_44879 (T.low p) c i v num.1 num.2.1 h_step_23980 aux_sym_5010 le_rfl hmem
      ((st.fix p).mono (DistNnrealNs3.aux_lem_31701 sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (DistNnrealNs3.aux_lem_31701 sub))) h3 hlk
          h_step_14195 hinj
  have hnorm : aux_sym_2804 y.aux_sym_2728 ^ 2 ≤ aux_sym_2804 u ^ 2 - Ψ + 23 * s.lam * aux_decl_268 s ^ 2 := by
    have hy0 : aux_sym_2804 y.aux_sym_2728 ^ 2 ≤ aux_sym_2804 y ^ 2 := by
      rw [aux_sym_6440.aux_eq_lem_10909 (aux_eq_lem_4943 A)]
      linarith only [sq_nonneg y.aux_sym_181]
    have h_step_31063 : aux_sym_154 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [aux_sym_154]
    have h_step_40408 : y = (k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 (0, 1) := by
      rw [hy, h_step_31063, E.aux_eq_lem_13012 (h_step_31063 ▸ aux_sym_5603)]
      rfl
    have hr : aux_sym_2804 w ≤ aux_sym_2804 u + 2 := by
      unfold aux_sym_2804
      linarith only [dist_triangle w u 0, h_step_33708]
    rw [← h_step_40408] at h_step_5570
    exact AuxNs2344.aux_le_lem_7428 (aux_sym_6881 u) (aux_sym_6881 w) hr hu aux_sym_8910 aux_sym_6523
        (by linarith only [aux_sym_7625]) h_step_5570 hy0
  refine ⟨Ψ, y.aux_sym_2728, h_step_6396, ⟨aux_sym_7017.mono (by linarith only [h_step_17628]) le_rfl, fun j hj =>
      Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(aux_sym_7011 p hp).2.1, (h_step_51502 p (aux_sym_7011 p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (aux_sym_7011 p hp).2.2⟩
  by_cases hq : Q p
  · exact (h_step_51502 p hq).1
  · simp only [h_step_24066, hq, ↓reduceIte]
    exact fun h _ => aux_sym_9332 h

end aux_sym_5167.E.AuxNs6906
