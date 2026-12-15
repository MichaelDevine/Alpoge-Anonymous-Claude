module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod

@[expose] public section

namespace Corollaries.CombinatoricsGraphNs388

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def zmodMatrixZmodDef_10 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) : ZMod p :=
  v 0 * (J *ᵥ v) 1 - v 1 * (J *ᵥ v) 0

theorem combinatorics_graph_ne_zero_lem_112 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (polynomial_rings_eq_lem_496 : b 0 ≠ 0) : J 1 0 ≠ 0 := by
  intro h_step_hyp_48100
  have CoreArithmeticNs3744 := congrFun haJ 0
  have PolynomialRingsNs606 := congrFun h_step_hyp_53618 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, h_step_hyp_48100, mul_zero,
    add_zero] at CoreArithmeticNs3744 PolynomialRingsNs606
  have h1 : J 0 0 = c := by
    have : a 0 * (J 0 0 - c) = 0 := by linear_combination CoreArithmeticNs3744
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0)
  have h2 : J 0 0 = -c := by
    have : b 0 * (J 0 0 + c) = 0 := by linear_combination PolynomialRingsNs606
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left polynomial_rings_eq_lem_496)
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have : 2 * c = 0 := by linear_combination h2 - h1
  exact hc ((mul_eq_zero.1 this).resolve_left h2p)

theorem combinatorics_graph_eq_of_matrix_zmod_lem_38 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (polynomial_rings_eq_lem_496 : b 0 ≠ 0) : J 1 1 = -J 0 0 ∧ J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2 := by
  have CoreArithmeticNs3744 := congrFun haJ 0
  have E2 := congrFun haJ 1
  have PolynomialRingsNs606 := congrFun h_step_hyp_53618 0
  have CoreArithmeticNs2568 := congrFun h_step_hyp_53618 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at CoreArithmeticNs3744 E2 PolynomialRingsNs606 CoreArithmeticNs2568
  have PolynomialRingsNs244 : (J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0 = 0 := by
    have : a 0 * ((J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 - c) * CoreArithmeticNs3744 - J 1 0 * E2
    exact (mul_eq_zero.1 this).resolve_left ha0
  have BinaryPolynomial : (J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0 = 0 := by
    have : b 0 * ((J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 + c) * PolynomialRingsNs606 - J 1 0 * CoreArithmeticNs2568
    exact (mul_eq_zero.1 this).resolve_left polynomial_rings_eq_lem_496
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have matrix_linear_mem_lem_1702 : J 0 0 + J 1 1 = 0 := by
    have : (2 * c) * (J 0 0 + J 1 1) = 0 := by linear_combination BinaryPolynomial - PolynomialRingsNs244
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2p hc)
  refine ⟨by linear_combination matrix_linear_mem_lem_1702, ?_⟩
  linear_combination PolynomialRingsNs244 + c * matrix_linear_mem_lem_1702

theorem combinatorics_graph_eq_of_zmod_lem_102 (g : SL(2, ZMod p)) (v w : Fin 2 → ZMod p) :
    (g.1 *ᵥ v) 0 * (g.1 *ᵥ w) 1 - (g.1 *ᵥ v) 1 * (g.1 *ᵥ w) 0 = v 0 * w 1 - v 1 * w 0 := by
  have diff_det_eq_of_matrix_lem_6 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * diff_det_eq_of_matrix_lem_6

theorem combinatorics_graph_eq_of_matrix_zmod_lem_6 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) (v : Fin 2 → ZMod p) :
    zmodMatrixZmodDef_10 J (g.1 *ᵥ v) = zmodMatrixZmodDef_10 J v ∨ zmodMatrixZmodDef_10 J (g.1 *ᵥ v) = -zmodMatrixZmodDef_10 J v := by
  simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · left
    have matrix_eq_zero_lem_168 : J *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ (J *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec, h]
    unfold zmodMatrixZmodDef_10
    rw [matrix_eq_zero_lem_168, combinatorics_graph_eq_of_zmod_lem_102]
  · right
    have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
    have matrix_eq_zero_lem_168 : J *ᵥ (g.1 *ᵥ v) = -(g.1 *ᵥ (J *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, h', neg_mulVec]
    unfold zmodMatrixZmodDef_10
    rw [matrix_eq_zero_lem_168]
    have := combinatorics_graph_eq_of_zmod_lem_102 g v (J *ᵥ v)
    simp only [Pi.neg_apply]
    linear_combination -this

theorem combinatorics_graph_eq_of_matrix_zmod_lem_40 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (polynomial_rings_eq_lem_496 : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) (h_step_hyp_48100 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 1 1 = -g 0 0 ∧ g 0 1 * J 1 0 = -2 * J 0 0 * g 0 0 ∧ g 0 0 ^ 2 = -1 := by
  have h_lt_hyp_822 := combinatorics_graph_ne_zero_lem_112 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496
  have diff_det_eq_of_matrix_lem_6 : g.1 0 0 * g.1 1 1 = 1 := by
    have := g.2
    rw [det_fin_two, h_step_hyp_48100, mul_zero, sub_zero] at this
    exact this
  simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exfalso
    have artin_galois_ne_zero_lem_828 := congrFun (congrFun h 1) 0
    have matrix_linear_eq_lem_8896 := congrFun (congrFun h 0) 0
    simp only [mul_apply, Fin.sum_univ_two, h_step_hyp_48100, zero_mul, mul_zero, zero_add, add_zero] at artin_galois_ne_zero_lem_828 matrix_linear_eq_lem_8896
    have hd : g.1 1 1 = g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 - g.1 0 0) = 0 := by linear_combination artin_galois_ne_zero_lem_828
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_lt_hyp_822)
    have hb : g.1 0 1 = 0 := by
      have : J 1 0 * g.1 0 1 = 0 := by linear_combination matrix_linear_eq_lem_8896
      exact (mul_eq_zero.1 this).resolve_left h_lt_hyp_822
    rw [hd] at diff_det_eq_of_matrix_lem_6
    have hsq : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination diff_det_eq_of_matrix_lem_6
    rcases mul_eq_zero.1 hsq with hx | hx
    · apply h1
      have hx' : g.1 0 0 = 1 := sub_eq_zero.1 hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, h_step_hyp_48100, hd]
    · apply h2
      have hx' : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, h_step_hyp_48100, hd]
  · have artin_galois_ne_zero_lem_828 := congrFun (congrFun h 1) 0
    have matrix_linear_eq_lem_8896 := congrFun (congrFun h 0) 0
    simp only [Matrix.neg_apply, mul_apply, Fin.sum_univ_two, h_step_hyp_48100, zero_mul, mul_zero, zero_add,
      add_zero] at artin_galois_ne_zero_lem_828 matrix_linear_eq_lem_8896
    have hd : g.1 1 1 = -g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 + g.1 0 0) = 0 := by linear_combination artin_galois_ne_zero_lem_828
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left h_lt_hyp_822)
    refine ⟨hd, by linear_combination matrix_linear_eq_lem_8896, ?_⟩
    rw [hd] at diff_det_eq_of_matrix_lem_6
    linear_combination -diff_det_eq_of_matrix_lem_6

theorem combinatorics_graph_eq_of_matrix_zmod_lem_26 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (polynomial_rings_eq_lem_496 : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) (h_step_hyp_48100 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 0 0 ^ 2 = -1 :=
  (combinatorics_graph_eq_of_matrix_zmod_lem_40 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hg h_step_hyp_48100 h1 h2).2.2

theorem card_zmod_le_lem_54 :
    (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ 2 := by
  by_cases coeff_ne_zero_of_val_lem : (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).Nonempty
  · obtain ⟨r, hr⟩ := coeff_ne_zero_of_val_lem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    calc (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ ({r, -r} : Finset (ZMod p)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : (x - r) * (x + r) = 0 := by linear_combination hx - hr
          rcases mul_eq_zero.1 this with h | h
          · simp [sub_eq_zero.1 h]
          · simp [eq_neg_of_add_eq_zero_left h]
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 coeff_ne_zero_of_val_lem]
    simp

theorem card_eq_zero_of_matrix_zmod_lem_2 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (polynomial_rings_eq_lem_496 : b 0 ≠ 0) :
    ((matrixZmodMatrixDef_20 J).filter fun g => g 1 0 = 0 ∧ g ≠ 1 ∧ g ≠ -1).card ≤ 2 := by
  have h_lt_hyp_822 := combinatorics_graph_ne_zero_lem_112 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496
  refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => g 0 0) ?_ ?_)
    card_zmod_le_lem_54
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact combinatorics_graph_eq_of_matrix_zmod_lem_26 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  · intro g hg g' hg' hgg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg hg'
    simp only at hgg
    obtain ⟨d1, c1, -⟩ := combinatorics_graph_eq_of_matrix_zmod_lem_40 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    obtain ⟨d2, c2, -⟩ :=
      combinatorics_graph_eq_of_matrix_zmod_lem_40 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2
    have matrix_linear_le_lem_662 : g.1 0 1 = g'.1 0 1 := by
      have : J 1 0 * (g.1 0 1 - g'.1 0 1) = 0 := by linear_combination c1 - c2 - 2 * J 0 0 * hgg
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_lt_hyp_822)
    ext i j
    fin_cases i <;> fin_cases j
    · exact hgg
    · exact matrix_linear_le_lem_662
    · simp [hg.2.1, hg'.2.1]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [d1, d2, hgg]



theorem zmod_ne_zero_lem_120 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem combinatorics_graph_eq_of_zmod_lem_140 {h : SL(2, ZMod p)} {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h 0 0 + h 1 1 = 2 := by
  have h0 : (h.1 - 1) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hfix, sub_self]
  have diff_det_eq_of_matrix_lem_6 : (h.1 - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, core_arithmetic_eq_lem_15176, h0⟩
  have core_arithmetic_eq_lem_3242 : h.1.det = 1 := h.2
  rw [det_fin_two] at diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_3242
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at diff_det_eq_of_matrix_lem_6
  linear_combination core_arithmetic_eq_lem_3242 - diff_det_eq_of_matrix_lem_6

theorem combinatorics_graph_eq_of_matrix_zmod_lem_14 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {c : ZMod p}
    (hc : c ≠ 0) (hl : J 1 0 ≠ 0) (matrix_linear_mem_lem_1702 : J 1 1 = -J 0 0)
    (diff_det_eq_of_matrix_lem_6 : J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2) {h : SL(2, ZMod p)}
    (hh : h.1 * J = J * h.1 ∨ h.1 * J = -(J * h.1)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h = 1 := by
  have htwo := combinatorics_graph_eq_of_zmod_lem_140 core_arithmetic_eq_lem_15176 hfix
  have h2 := zmod_ne_zero_lem_120 hp
  have core_arithmetic_eq_lem_3242 : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have hd : h.1.det = 1 := h.2
    rwa [det_fin_two] at hd
  have hC : J 0 0 ^ 2 + J 0 1 * J 1 0 = c ^ 2 := by
    rw [matrix_linear_mem_lem_1702] at diff_det_eq_of_matrix_lem_6
    linear_combination -diff_det_eq_of_matrix_lem_6
  rcases hh with hh | hh
  · have matrix_linear_eq_lem_8896 := congrFun (congrFun hh 0) 0
    have artin_galois_ne_zero_lem_828 := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two] at matrix_linear_eq_lem_8896 artin_galois_ne_zero_lem_828
    have h1 : h 0 1 * J 1 0 = J 0 1 * h 1 0 := by linear_combination matrix_linear_eq_lem_8896
    have h3 : J 1 0 * (h 0 0 - h 1 1) = 2 * J 0 0 * h 1 0 := by
      rw [matrix_linear_mem_lem_1702] at artin_galois_ne_zero_lem_828
      linear_combination -artin_galois_ne_zero_lem_828
    have hz : 4 * c ^ 2 * h 1 0 ^ 2 = 0 := by
      linear_combination (-4 * h 1 0 ^ 2) * hC -
        (2 * J 0 0 * h 1 0 + J 1 0 * (h 0 0 - h 1 1)) * h3 - 4 * J 1 0 * h 1 0 * h1 +
        J 1 0 ^ 2 * (h 0 0 + h 1 1 + 2) * htwo - 4 * J 1 0 ^ 2 * core_arithmetic_eq_lem_3242
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hz' : h 1 0 = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' h4
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h'') hc
      · exact pow_eq_zero_iff two_ne_zero |>.1 h'
    have hy : h 0 1 = 0 := by
      rw [hz', mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hl
    have hxw : h 0 0 = h 1 1 := by
      rw [hz', mul_zero] at h3
      have := (mul_eq_zero.1 h3).resolve_left hl
      linear_combination this
    have hx : h 0 0 = 1 := by
      have : 2 * (h 0 0 - 1) = 0 := by linear_combination htwo + hxw
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination this
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hx
    · simpa using hy
    · simpa using hz'
    · simpa [← hxw] using hx
  · have artin_galois_ne_zero_lem_828 := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at artin_galois_ne_zero_lem_828
    rw [matrix_linear_mem_lem_1702] at artin_galois_ne_zero_lem_828
    have hs : J 1 0 * (h 0 0 + h 1 1) = 0 := by linear_combination artin_galois_ne_zero_lem_828
    have := (mul_eq_zero.1 hs).resolve_left hl
    rw [htwo] at this
    exact absurd this h2

theorem combinatorics_graph_eq_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} {s : ZMod p}
    (hs : s * s = 1) (e : g.1 * J = s • (J * g.1)) : (g⁻¹).1 * J = s • (J * (g⁻¹).1) := by
  have hl : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hr : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have e' : J * g.1 = s • (g.1 * J) := by
    rw [e, smul_smul, hs, one_smul]
  calc (g⁻¹).1 * J = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
    _ = s • ((g⁻¹).1 * g.1 * J * (g⁻¹).1) := by
        rw [e', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (g⁻¹).1 g.1 J]
    _ = s • (J * (g⁻¹).1) := by rw [hl, Matrix.one_mul]

theorem zmod_eq_of_matrix_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) : ∃ s : ZMod p, s * s = 1 ∧ (s = 1 ∨ s = -1) ∧
      g.1 * J = s • (J * g.1) := by
  simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, by ring, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, Or.inr rfl, by rw [h, neg_one_smul]⟩

theorem matrix_linear_eq_of_matrix_zmod_lem_24 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (polynomial_rings_eq_lem_496 : b 0 ≠ 0) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    {g g' : SL(2, ZMod p)} (hg : g ∈ matrixZmodMatrixDef_20 J) (hg' : g' ∈ matrixZmodMatrixDef_20 J)
    (e : g.1 *ᵥ v = g'.1 *ᵥ v) : g = g' := by
  have hl := combinatorics_graph_ne_zero_lem_112 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496
  obtain ⟨matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6⟩ := combinatorics_graph_eq_of_matrix_zmod_lem_38 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496
  obtain ⟨s, hss, hs1, hs⟩ := zmod_eq_of_matrix_lem_2 hg
  obtain ⟨s', hss', h_le_hyp_8820, hs'⟩ := zmod_eq_of_matrix_lem_2 hg'
  have hi := combinatorics_graph_eq_of_matrix_zmod_lem hss' hs'
  have hm : (g'⁻¹ * g).1 = (g'⁻¹).1 * g.1 := rfl
  have mvpoly_poly_tot_deg_le_lem_206 : (g'⁻¹ * g).1 * J = (s * s') • (J * (g'⁻¹ * g).1) := by
    rw [hm, Matrix.mul_assoc, hs, Matrix.mul_smul, ← Matrix.mul_assoc, hi,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have h_step_hyp_63322 : (g'⁻¹ * g).1 * J = J * (g'⁻¹ * g).1 ∨ (g'⁻¹ * g).1 * J = -(J * (g'⁻¹ * g).1) := by
    rcases hs1 with rfl | rfl <;> rcases h_le_hyp_8820 with rfl | rfl
    · left; simpa using mvpoly_poly_tot_deg_le_lem_206
    · right; simpa using mvpoly_poly_tot_deg_le_lem_206
    · right; simpa using mvpoly_poly_tot_deg_le_lem_206
    · left; simpa using mvpoly_poly_tot_deg_le_lem_206
  have hfix : (g'⁻¹ * g).1 *ᵥ v = v := by
    have val_fld_1682 : (g'⁻¹).1 * g'.1 = 1 := congrArg Subtype.val (inv_mul_cancel g')
    rw [hm, ← mulVec_mulVec, e, mulVec_mulVec, val_fld_1682, one_mulVec]
  have h1 := combinatorics_graph_eq_of_matrix_zmod_lem_14 hp hc hl matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 h_step_hyp_63322 core_arithmetic_eq_lem_15176 hfix
  exact (inv_mul_eq_one.1 h1).symm

theorem card_le_lem_380 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (polynomial_rings_eq_lem_496 : b 0 ≠ 0) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (w : Fin 2 → ZMod p) : ((matrixZmodMatrixDef_20 J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  refine (Finset.card_le_one.2 fun g hg g' hg' => ?_).trans (by norm_num)
  simp only [Finset.mem_filter] at hg hg'
  exact matrix_linear_eq_of_matrix_zmod_lem_24 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 core_arithmetic_eq_lem_15176 hg.1 hg'.1 (hg.2.trans hg'.2.symm)

theorem card_le_of_matrix_zmod_lem_6 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_hyp_53618 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (polynomial_rings_eq_lem_496 : b 0 ≠ 0) :
    (matrixZmodMatrixDef_20 J).card ≤ 2 * p := by
  have hl := combinatorics_graph_ne_zero_lem_112 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496
  obtain ⟨matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6⟩ := combinatorics_graph_eq_of_matrix_zmod_lem_38 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496
  set α : Fin 2 → ZMod p := ![c + J 0 0, J 1 0] with h_step_hyp_17980
  have hα : α ≠ 0 := fun h => hl (by simpa [α] using congrFun h 1)
  have h_step_hyp_24740 : J *ᵥ α = c • α := by
    ext i
    fin_cases i
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      rw [matrix_linear_mem_lem_1702] at diff_det_eq_of_matrix_lem_6
      linear_combination -diff_det_eq_of_matrix_lem_6
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      rw [matrix_linear_mem_lem_1702]
      ring
  have hK : ∀ μ : ZMod p, (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card ≤ p := by
    intro μ
    calc (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card
        ≤ (Finset.univ : Finset (ZMod p)).card := by
          refine Finset.card_le_card_of_injOn (fun u => u 1) (by intro u _; simp) ?_
          intro u hu u' hu' e
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hu'
          have h1 := congrFun hu 1
          have h_eq_hyp_8490 := congrFun hu' 1
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1 h_eq_hyp_8490
          have e' : u 1 = u' 1 := e
          have h0 : u 0 = u' 0 := by
            apply mul_left_cancel₀ hl
            linear_combination h1 - h_eq_hyp_8490 + (μ - J 1 1) * e'
          funext i
          fin_cases i
          · exact h0
          · exact e'
      _ = p := by simp [ZMod.card]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g.1 *ᵥ α) (matrixZmodMatrixDef_20 J) :=
    fun g hg g' hg' e => matrix_linear_eq_of_matrix_zmod_lem_24 hp hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hα hg hg' e
  have hsub : (matrixZmodMatrixDef_20 J).image (fun g : SL(2, ZMod p) => g.1 *ᵥ α) ⊆
      (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = c • u) ∪
        (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = (-c) • u) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hg with h | h
    · left
      rw [mulVec_mulVec, ← h, ← mulVec_mulVec, h_step_hyp_24740, mulVec_smul]
    · right
      have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
      rw [mulVec_mulVec, h', neg_mulVec, ← mulVec_mulVec, h_step_hyp_24740, mulVec_smul]
      simp
  calc (matrixZmodMatrixDef_20 J).card
      = ((matrixZmodMatrixDef_20 J).image fun g : SL(2, ZMod p) => g.1 *ᵥ α).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p + p := add_le_add (hK c) (hK (-c))
    _ = 2 * p := by ring

end Corollaries.CombinatoricsGraphNs388
