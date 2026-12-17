import Proofs.NumberField.NumberFieldMvpolyPolyEq28
import Proofs.NumberField.NumberFieldPolyComplexLe5
import Proofs.NumberField.NumberFieldMvpolyPoly51
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff3
import Proofs.NumberField.NumberFieldPlacePolyLe12
import Proofs.NumberField.NumberFieldPlacePolyLe10
import Proofs.NumberField.NumberFieldPolyRingHomLe
import Proofs.NumberField.NumberFieldPolyNorm2
import Proofs.NumberField.NumberFieldMvpolyPolyEq25
import Proofs.NumberField.NumberFieldPolyAlgHomExists
import Proofs.NumberField.NumberFieldMvpolyPoly52
import Proofs.NumberField.NumberFieldMvpolyPoly58
import Proofs.NumberField.NumberFieldPolyRingHomLe4
import Proofs.NumberField.NumberFieldPolyAlgHomEq3
import Proofs.NumberField.NumberFieldPlacePolyLe7
import Proofs.NumberField.NumberFieldPlacePolyIff
import Proofs.Galois.GaloisNumberFieldPlaceIff
import Proofs.NumberField.NumberFieldPlacePolyLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe36
import Proofs.NumberField.NumberFieldPolyFinrankLe11
import Proofs.NumberField.NumberFieldMvpolyPolyEq26
import Proofs.General.AuxLemmas523
import Proofs.NumberField.NumberFieldPlaceMvpoly99

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open NumberField Height Module Polynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_279

theorem aux_le_lem_9380 (G : ℕ → ℕ) (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem aux_le_lem_247 (G : ℕ → ℕ) (hG : aux_sym_8606 G) (b : ℕ) : 2 ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

theorem aux_le_lem_6225 (G : ℕ → ℕ) (hG : aux_sym_8606 G) (b : ℕ) : b * b ≤ G b := by
  have h1 : b * b ≤ (b + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact (h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

theorem aux_le_lem_1207 (G : ℕ → ℕ) (hG : aux_sym_8606 G) (g d : ℕ) (aux_sym_4448 : d ≤ g) (hd : 3 ≤ d) :
    2 * d * (g + 1) ≤ G g ∧ (d + 2) ^ 3 * (6 * d) ≤ G g := by
  have h5 : (g + 2) ^ 5 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ g + 2)).trans (hG.2 g)
  constructor
  · calc 2 * d * (g + 1) ≤ (g + 2) * (g + 2) * (g + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h5
  · calc (d + 2) ^ 3 * (6 * d) ≤ (g + 2) ^ 3 * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by nlinarith)
      _ = (g + 2) ^ 5 := by ring
      _ ≤ G g := h5

theorem aux_le_lem_6241 (G G' : ℕ → ℕ) (hl : Lift G G') (g d : ℕ) (aux_sym_4448 : d ≤ g)
    (hd : 3 ≤ d) : (G (G g) : ℝ) * aux_sym_8728 d ^ (6 * d) ≤ G' g := by
  obtain ⟨hG, aux_sym_6565⟩ := hl
  have hE := (aux_le_lem_1207 G hG g d aux_sym_4448 hd).2
  have h_step_32201 : aux_sym_8728 d ^ (6 * d) = ((2 ^ ((d + 2) ^ 3 * (6 * d)) : ℕ) : ℝ) := by
    unfold aux_sym_8728; push_cast; rw [← pow_mul]
  rw [h_step_32201]
  have hA : 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G g) :=
    (Nat.pow_le_pow_right (by norm_num) hE).trans (aux_le_lem_247 G hG _)
  have h3 : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G (G g)) :=
    (Nat.mul_le_mul_left _ hA).trans (aux_le_lem_6225 G hG _)
  have hmono : Monotone (fun n => G^[n] g) := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact aux_le_lem_9380 G hG _
  have h_step_46925 : G^[3] g ≤ G^[99] g := hmono (by norm_num)
  have hfin : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G' g := h3.trans (h_step_46925.trans (aux_sym_6565 g))
  exact_mod_cast hfin

theorem aux_lem_22037 {d : ℕ} {ε B B' : ℝ} (h : coeffDef_28 d ε B) (hB : B ≤ B') :
    coeffDef_28 d ε B' := by
  intro G L hG hsq hL x y H hxy hV0 hH
  have h1 := h G L hG hsq hL x y H hxy hV0 hH
  have h_step_14704 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h_step_8519 : 0 ≤ H := by rw [hH]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ aux_sym_6549 (MvPolynomial.eval ![x, y] G) := by
    linarith [aux_le_lem_5503 (MvPolynomial.eval ![x, y] G)]
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg h_step_8519 h_step_14704) _
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h_step_14704 _)
  exact mul_le_mul_of_nonneg_right hB hr

set_option maxHeartbeats 800000 in
theorem aux_lem_32153 (hsize : auxDef_11104) (h_step_15321 : mvpolyPolyCoeffDef_18) {d : ℕ} (hd : 3 ≤ d)
    {ε e aux_sym_9070 : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hde : 2 * d * e ≤ ε) (h_step_36441 : 0 ≤ aux_sym_9070)
    (h_step_40330 : mvpolyPolyEvalDef_4 d e aux_sym_9070) : coeffDef_28 d ε (aux_sym_9070 * aux_sym_8728 d ^ (6 * d)) := by
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_step_49860
  obtain ⟨f, t, ht, aux_sym_706, hfd, hD0, aux_sym_6822, hfG⟩ := h_step_15321 d G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_step_6581 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := h_step_40330 f hfd hD0 x (y - t * x) V hcop h_step_6581 hV0
  obtain ⟨h_step_46571, -, -, h_step_13759⟩ := hsize d f aux_sym_706 hfd
  have hS1 : 1 ≤ size f := le_of_poly_lem_3 f aux_sym_706
  set c := aux_sym_8728 d with hc
  clear_value c
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with h_step_6656
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have aux_sym_5826 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have h_step_40877 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have h_step_34190 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have h_step_8828 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have h_step_6123 : 0 ≤ H1 := (abs_nonneg _).trans h_step_40877
  have h_step_16835 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [aux_sym_5826]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have h_step_16617 : H1 ≤ ((d : ℝ) + 1) * H := by
    have h_step_8519 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [aux_sym_5826]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have h_step_45867 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at h_step_8828 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [h_step_49860])
  have aux_sym_9303 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp h_step_41509
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have aux_sym_9614 : S ≤ c * L := aux_sym_6822
  have hS0 : 0 ≤ S := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; unfold aux_sym_8728; exact one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by linarith
  have h_step_19773 : min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √c * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(c * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_step_46571
        _ = √c * S ^ (d - 1) := by
          rw [Real.sqrt_mul hc0]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √c * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √c * (c * L) ^ (2 * d - 3) := by gcongr
      _ = √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  set K : ℝ := c ^ 2 * c ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : aux_sym_6549 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_step_23407 : aux_sym_6549 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := aux_le_lem_4100 V D
      have h2 := aux_le_lem_494 V hV0
      have h3 := aux_le_lem_494 D hD0
      have h4 := aux_le_lem_5503 D
      calc aux_sym_6549 (V * D) ≤ aux_sym_6549 V * aux_sym_6549 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_step_33578 : |(V : ℝ)| ≤ c * S * H1 ^ d := by
      have := h_step_13759 x (y - t * x)
      rw [← h_step_6581] at this
      simpa [h_step_6656] using this
    have hbound : aux_sym_6549 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have h_step_14704 : 0 ≤ L := by linarith
      calc aux_sym_6549 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_step_23407
        _ ≤ (c * S * H1 ^ d) * (c * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_step_33578 h_step_46571 (abs_nonneg _); positivity
        _ = c ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ c ^ 2 * (c * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ aux_sym_6549 (V * D) := by linarith [aux_le_lem_5503 (V * D)]
    have hHL : 1 ≤ H * L := by nlinarith
    have h_step_33450 : 0 ≤ H * L := by linarith
    calc aux_sym_6549 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0
      _ = K ^ e * (H * L) ^ ((2 * d : ℕ) * e) := by
        rw [Real.mul_rpow hK0 (pow_nonneg h_step_33450 _), ← Real.rpow_natCast, ← Real.rpow_mul h_step_33450]
      _ ≤ K ^ e * (H * L) ^ ε := by
        gcongr
        push_cast
        linarith
  have h_step_49316 : 0 ≤ aux_sym_6549 V := by linarith [aux_le_lem_5503 V]
  have hm0 : 0 ≤ min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (aux_sym_6549 D) √|(D : ℝ)| :=
      le_min (by linarith [aux_le_lem_5503 D]) (Real.sqrt_nonneg _)
    positivity
  have h_step_14626 : 0 ≤ aux_sym_6549 (V * D) ^ e :=
    Real.rpow_nonneg (by linarith [aux_le_lem_5503 (V * D)]) _
  have hT' : H1 ^ (d - 2) ≤ aux_sym_9070 * aux_sym_6549 V * (min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2)) *
      aux_sym_6549 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ aux_sym_9070 * aux_sym_6549 V * min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) * aux_sym_6549 (V * D) ^ e := hT
      _ = aux_sym_9070 * aux_sym_6549 V * (min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2)) * aux_sym_6549 (V * D) ^ e := by ring
  have h_step_8519 : 0 ≤ H := by linarith
  have hdc : (d : ℝ) + 1 ≤ c := by
    have h1 : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + 1) ≤ 2 ^ ((d + 2) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _))
    have h3 : d + 1 ≤ 2 ^ ((d + 2) ^ 3) := by omega
    rw [hc]; unfold aux_sym_8728; exact_mod_cast h3
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hc1))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have aux_sym_5082 : K ^ e ≤ K := by
    calc K ^ e ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
      _ = K := Real.rpow_one K
  have hKc : K ≤ c ^ 2 * c ^ (2 * d - 1) * c ^ d := by rw [hK]; gcongr
  have h_step_34354 : √c ≤ c := by
    calc √c ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hc0 hc1)
      _ = c := Real.sqrt_sq hc0
  have hconst : ((d : ℝ) + 1) ^ (d - 2) * aux_sym_9070 * (√c * c ^ (2 * d - 3)) * K ^ e ≤
      aux_sym_9070 * c ^ (6 * d) := by
    calc ((d : ℝ) + 1) ^ (d - 2) * aux_sym_9070 * (√c * c ^ (2 * d - 3)) * K ^ e
        ≤ c ^ (d - 2) * aux_sym_9070 * (c * c ^ (2 * d - 3)) * (c ^ 2 * c ^ (2 * d - 1) * c ^ d) := by
          gcongr
          exact aux_sym_5082.trans hKc
      _ = aux_sym_9070 * c ^ (6 * d - 3) := by
          rw [show 6 * d - 3 = (d - 2) + 1 + (2 * d - 3) + 2 + (2 * d - 1) + d by omega]
          simp only [pow_add, pow_one]
          ring
      _ ≤ aux_sym_9070 * c ^ (6 * d) := by
          gcongr
          omega
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h_step_32702 : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_step_8519 h_step_16835 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (aux_sym_9070 * aux_sym_6549 V * (√c * c ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = (((d : ℝ) + 1) ^ (d - 2) * aux_sym_9070 * (√c * c ^ (2 * d - 3)) * K ^ e) * aux_sym_6549 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring
    _ ≤ aux_sym_9070 * c ^ (6 * d) * aux_sym_6549 V * L ^ (2 * d - 3) * (H * L) ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_right hconst h_step_49316

theorem aux_lem_5878 : auxDef_6883 := by
  intro hsize h_step_15321 G G' hlift hP g d aux_sym_4448 hd
  have hB := aux_le_lem_6241 G G' hlift g d aux_sym_4448 hd
  have h_step_47354 : 2 * d * (g + 1) ≤ G g := (aux_le_lem_1207 G hlift.1 g d aux_sym_4448 hd).1
  have h_step_21523 : d ≤ G g := by nlinarith
  have hT := hP (G g) d h_step_21523 hd
  have he1 : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  have hde : 2 * (d : ℝ) * (1 / ((G g : ℕ) + 1 : ℝ)) ≤ 1 / ((g : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * d * (g + 1) : ℝ) ≤ G g := by exact_mod_cast h_step_47354
    nlinarith
  exact aux_lem_22037
    (aux_lem_32153 hsize h_step_15321 hd (by positivity) he1 hde (by positivity) hT) hB

end aux_sym_5167.aux_sym_7962.AuxNs2938
