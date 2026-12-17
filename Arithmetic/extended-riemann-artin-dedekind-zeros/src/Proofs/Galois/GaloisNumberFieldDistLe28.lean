module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldLog4
public import Proofs.General.LogLe65
public import Proofs.Measure.MeasureIntegrableGaloisEq
public import Proofs.Measure.MeasureGaloisNumberFieldEq14
public import Proofs.Galois.GaloisNumberFieldDistEq2
public import Proofs.Galois.GaloisNumberFieldDist4
public import Proofs.Measure.MeasureIntegralEventually2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs832

variable {h : AuxStruct6 L} {c : FinsetStruct h.toExt}

theorem aux_le_lem_4177 (p : aux_sym_360 L) : 0 ≤ h.logCardDef_9 p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem aux_le_lem_103 (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) : 0 ≤ aux_sym_153 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (aux_le_lem_4177 p) (S p).aux_sym_596

theorem dist_le_lem_164 {p : aux_sym_360 L} (T : AuxNs2966 h c p) (y z : h.W.M.F) : T.off y - T.off z ≤ dist y z * T.len := by
  rw [T.aux_sym_6076 y, T.aux_sym_6076 z]
  have e := T.aux_sym_7543 y.aux_sym_2728 z.aux_sym_2728 (aux_sym_6440.aux_eq_zero_lem_991 (MeasureIntegrableNs25.aux_sym_1852 h.toExt) y)
    (aux_sym_6440.aux_eq_zero_lem_991 (MeasureIntegrableNs25.aux_sym_1852 h.toExt) z)
  have d := aux_sym_6440.dist_le_lem_184 (MeasureIntegrableNs25.aux_sym_1852 h.toExt) y z
  have := (abs_le.1 e).2
  nlinarith [T.aux_sym_596]

theorem aux_le_lem_6126 {p : aux_sym_360 L} (T : AuxNs2966 h c p) (y : h.W.M.F) : T.off y ≤ aux_sym_2804 y * T.len := by
  have := dist_le_lem_164 T y 0
  rw [T.aux_sym_1396] at this
  simpa [aux_sym_2804] using this

theorem sum_le_of_finset_lem_93 (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) (y : h.W.M.F) :
    ∑ p ∈ s, h.logCardDef_9 p * (S p).off y ≤ aux_sym_2804 y * aux_sym_153 S s := by
  rw [aux_sym_153, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := aux_le_lem_6126 (S p) y
  nlinarith [aux_le_lem_4177 (h := h) p]

theorem le_of_finset_lem_58 (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) {y : h.W.M.F} (hy : h.AuxNs1526 y) :
    -(aux_sym_2804 y * aux_sym_153 S s) ≤ aux_sym_4240 S s y := by
  have h0 := MeasureIntegrableNs25.aux_sym_5700 h.toExt hy
  have := sum_le_of_finset_lem_93 S s y
  rw [aux_sym_4240]; linarith

theorem dist_le_of_finset_lem_5 (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) (y w : h.W.M.F) :
    aux_sym_4240 S s w - aux_sym_4240 S s y ≤ h.aux_decl_136 w - h.aux_decl_136 y + dist y w * aux_sym_153 S s := by
  have : ∑ p ∈ s, h.logCardDef_9 p * (S p).off y - ∑ p ∈ s, h.logCardDef_9 p * (S p).off w ≤ dist y w * aux_sym_153 S s := by
    rw [← Finset.sum_sub_distrib, aux_sym_153, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := dist_le_lem_164 (S p) y w
    nlinarith [aux_le_lem_4177 (h := h) p]
  rw [aux_sym_4240, aux_sym_4240]; linarith

theorem aux_sym_3086 (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) {y : h.W.M.F} (hy : y.aux_sym_181 = 0) :
    aux_sym_4240 S s y ≤ h.aux_decl_136 y + aux_sym_2804 (aux_sym_10645 y) * aux_sym_153 S s := by
  have : -(aux_sym_2804 (aux_sym_10645 y) * aux_sym_153 S s) ≤ ∑ p ∈ s, h.logCardDef_9 p * (S p).off y := by
    rw [aux_sym_153, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (S p).aux_sym_9573 y hy
    nlinarith [aux_le_lem_4177 (h := h) p]
  rw [aux_sym_4240]; linarith

end AuxNs832

namespace AuxNs832

variable {h : AuxStruct6 L} {c : FinsetStruct h.toExt}

theorem aux_le_lem_504 (x : h.W.M.F) : 0 ≤ aux_sym_2804 x := dist_nonneg

theorem iterate {aux_sym_9065 : ℝ} (hB : h.logDef_47 aux_sym_9065) (aux_sym_10160 : 0 ≤ aux_sym_9065) (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L))
    {w : h.W.M.F} {I : Finset aux_sym_247} {δ r Λ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (h_step_24673 : 0 ≤ Λ)
    (hw : h.AuxNs1526 w) (hI : AuxNs6681 I w) (hM : AuxNs3783 w δ r) (k : ℕ)
    (hk : ∀ j < k, Real.log (2 * (2 ^ j * r) / δ) ≤ Λ) :
    ∃ (m : h.W.M.F) (I' : Finset aux_sym_247), h.AuxNs1526 m ∧ AuxNs6681 I' m ∧ AuxNs3783 m δ (2 ^ k * r) ∧
      aux_sym_4240 S s m ≤ 2 ^ k * aux_sym_4240 S s w + k * 2 ^ k * (aux_sym_9065 * r * Λ) ∧
      aux_sym_2804 (aux_sym_10645 m) ≤ 2 ^ k * aux_sym_2804 (aux_sym_10645 w) ∧ aux_sym_2804 m ^ 2 ≤ 2 ^ k * aux_sym_2804 w ^ 2 + 4 ^ k * aux_sym_2804 (aux_sym_10645 w) ^ 2 := by
  induction k with
  | zero => exact ⟨w, I, hw, hI, by simpa using hM, by simp, by simp, by simp; positivity⟩
  | succ k ih =>
    obtain ⟨m, I', hm, hI', h_step_24035, hs, hp, hn⟩ := ih fun j hj => hk j (by omega)
    have hr : 0 < r := lt_of_lt_of_le hδ hδr
    have h_step_10441 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h_step_23905 : δ ≤ 2 ^ k * r := le_trans hδr (le_mul_of_one_le_left hr.le h_step_10441)
    obtain ⟨m', I'', hm', h_step_53395, h_step_8835, hs', hp', hn'⟩ := AuxNs4248.aux_decl_394 hB S s hδ h_step_23905 hm hI' h_step_24035
    have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have aux_sym_755 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have h_step_26119 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨m', I'', hm', h_step_53395, ?_, ?_, ?_, ?_⟩
    · rw [e2]; convert h_step_8835 using 1; ring
    · have hl := hk k (lt_add_one k)
      have h0 : 0 ≤ aux_sym_9065 * (2 ^ k * r) := by positivity
      have hX : aux_sym_9065 * (2 ^ k * r) * Real.log (2 * (2 ^ k * r) / δ) ≤ 2 ^ k * (aux_sym_9065 * r * Λ) := by
        have := mul_le_mul_of_nonneg_left hl h0
        linarith
      have h_step_54353 : 0 ≤ 2 ^ k * (aux_sym_9065 * r * Λ) := by positivity
      rw [e2]; push_cast
      nlinarith
    · rw [e2]; nlinarith
    · have hq : aux_sym_2804 (aux_sym_10645 m) ^ 2 ≤ 4 ^ k * aux_sym_2804 (aux_sym_10645 w) ^ 2 := by
        have := pow_le_pow_left₀ (aux_le_lem_504 (aux_sym_10645 m)) hp 2
        rw [mul_pow, h_step_26119] at this
        exact this
      rw [e2, aux_sym_755]; nlinarith

end AuxNs832

theorem aux_lem_63 : ∃ C : ℝ, 0 < C ∧ ∀ (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ), AuxNs263 h aux_sym_9065 m0 →
    ∀ (c : FinsetStruct h.toExt) (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) (y : h.W.M.F) (R B : ℝ),
      h.IsRat y R B → 1 ≤ R → aux_sym_2804 (aux_sym_10645 y) * (1 + aux_sym_153 S s) ≤ 1 →
        -(C * aux_sym_9065 * R * Real.log (2 * R * (1 + aux_sym_153 S s)) ^ 2) ≤ aux_sym_4240 S s y ∧ aux_sym_4240 S s y ≤ h.aux_decl_136 y + 1 := by
  obtain ⟨C, hC, hnum⟩ := AuxNs4248.log_le_lem_550
  refine ⟨C, hC, ?_⟩
  intro h aux_sym_9065 m0 hL c S s y R B hy hR hpr
  have h_step_23845 : 0 ≤ aux_sym_153 S s := AuxNs832.aux_le_lem_103 S s
  have h_step_37215 := AuxNs832.aux_le_lem_504 (h := h) (aux_sym_10645 y)
  have h_step_32491 : aux_sym_2804 (aux_sym_10645 y) * aux_sym_153 S s ≤ 1 := by nlinarith
  refine ⟨?_, by have := AuxNs832.aux_sym_3086 S s hy.mean; linarith⟩
  set Θ := aux_sym_153 S s with hΘ
  have aux_sym_10160 : 100 ≤ aux_sym_9065 := hL.hundred
  obtain ⟨ν, hN, hbound⟩ := hnum R Θ aux_sym_9065 hR h_step_23845 aux_sym_10160
  set δ : ℝ := 1 / (1 + Θ) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [h_step_52427, div_le_one (by linarith)]; linarith
  have h_step_42215 : δ * Θ ≤ 1 := by
    rw [h_step_52427, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hy' : h.IsRat y R (h.aux_decl_136 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hw, h_step_43837, h_step_16362, h_step_40688, -⟩ := MeasureIntegrableNs25.aux_decl_82 hy' hδ (show R + 2 * δ ≤ 3 * R by linarith)
  obtain ⟨I, hI⟩ := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs81.aux_exists_lem_83 h.toExt hw
  have h_step_40658 : AuxNs3783 w δ (3 * R) := MeasureGaloisNs125.aux_lem_26299 h h_step_43837 le_rfl
  set Λ := Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) with h_step_35466
  have h_step_24673 : 0 ≤ Λ := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 ^ (ν + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this (by linarith))
      (by linarith)
  have h_step_51770 : ∀ j < ν, Real.log (2 * (2 ^ j * (3 * R)) / δ) ≤ Λ := by
    intro j hj
    apply Real.log_le_log (by positivity)
    have e : 2 * (2 ^ j * (3 * R)) / δ = 2 ^ (j + 1) * (3 * R) * (1 + Θ) := by
      rw [h_step_52427]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ 3 * R * (1 + Θ) := by positivity
    nlinarith
  obtain ⟨m, -, hm, -, -, hs, -, hn⟩ :=
    AuxNs832.iterate hL.box (by linarith) S s hδ (by linarith) h_step_24673 hw hI h_step_40658 ν h_step_51770
  have h_step_42243 := MeasureIntegrableNs25.aux_sym_1852 h.toExt
  have h_step_36821 : aux_sym_2804 w ≤ 3 * R := aux_sym_1256.AuxNs6519.aux_le_lem_1753 h_step_42243 (by linarith) h_step_43837.2
  have h_step_5669 := AuxNs832.aux_le_lem_504 (h := h) w
  have h_step_38512 : aux_sym_2804 (aux_sym_10645 w) ≤ aux_sym_2804 (aux_sym_10645 y) + 2 * δ := by
    have := aux_sym_9833.Field.GaloisNumberFieldNs22.dist_le_lem_297 h.toExt w y
    linarith
  have h_step_10530 := AuxNs832.aux_le_lem_504 (h := h) (aux_sym_10645 w)
  have h_step_14097 : aux_sym_2804 (aux_sym_10645 w) * Θ ≤ 3 := by nlinarith
  set N : ℝ := 2 ^ ν with h_step_50861
  have aux_sym_6804 : 0 < N := by positivity
  have aux_sym_755 : (4 : ℝ) ^ ν = N ^ 2 := by rw [h_step_50861, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [aux_sym_755] at hn
  set aux_sym_1581 := Real.sqrt N with h_step_5553
  have hsN : aux_sym_1581 ^ 2 = N := Real.sq_sqrt aux_sym_6804.le
  have h_step_45125 : 0 ≤ aux_sym_1581 := Real.sqrt_nonneg N
  have hY : 3 * R * (1 + Θ) ≤ aux_sym_1581 := by
    have := Real.abs_le_sqrt hN
    rwa [abs_of_nonneg (by positivity)] at this
  have hnm : aux_sym_2804 m ≤ aux_sym_1581 * (3 * R) + N * aux_sym_2804 (aux_sym_10645 w) := by
    have hm0 := AuxNs832.aux_le_lem_504 (h := h) m
    have hsq : aux_sym_2804 m ^ 2 ≤ (aux_sym_1581 * (3 * R) + N * aux_sym_2804 (aux_sym_10645 w)) ^ 2 := by
      have : N * aux_sym_2804 w ^ 2 ≤ N * (3 * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ aux_sym_6804.le
        exact pow_le_pow_left₀ h_step_5669 h_step_36821 2
      nlinarith [mul_nonneg (mul_nonneg h_step_45125 (by linarith : (0 : ℝ) ≤ 3 * R)) (mul_nonneg aux_sym_6804.le h_step_10530)]
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 hsq
  have h_step_22233 : aux_sym_2804 m * Θ ≤ 4 * N := by
    have h1 : aux_sym_1581 * (3 * R) * Θ ≤ N := by
      have : 3 * R * Θ ≤ aux_sym_1581 := by nlinarith
      calc aux_sym_1581 * (3 * R) * Θ = aux_sym_1581 * (3 * R * Θ) := by ring
        _ ≤ aux_sym_1581 * aux_sym_1581 := mul_le_mul_of_nonneg_left this h_step_45125
        _ = N := by rw [← hsN]; ring
    have h2 : N * aux_sym_2804 (aux_sym_10645 w) * Θ ≤ 3 * N := by
      have := mul_le_mul_of_nonneg_left h_step_14097 aux_sym_6804.le
      linarith
    have := mul_le_mul_of_nonneg_right hnm h_step_23845
    linarith
  have aux_sym_8976 := AuxNs832.le_of_finset_lem_58 S s hm
  have h_step_18870 : 0 ≤ N * (aux_sym_4240 S s w + 4 + ν * (aux_sym_9065 * (3 * R) * Λ)) := by linarith
  have h_step_1767 : -(4 + ν * (aux_sym_9065 * (3 * R) * Λ)) ≤ aux_sym_4240 S s w := by
    have := (mul_nonneg_iff_of_pos_left aux_sym_6804).1 h_step_18870
    linarith
  have hyw : aux_sym_4240 S s w - aux_sym_4240 S s y ≤ 2 := by
    have := AuxNs832.dist_le_of_finset_lem_5 S s y w
    have hd : dist y w * Θ ≤ 2 * δ * Θ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_right h_step_40688 h_step_23845
    linarith
  linarith

end aux_sym_10207.AuxNs2966
