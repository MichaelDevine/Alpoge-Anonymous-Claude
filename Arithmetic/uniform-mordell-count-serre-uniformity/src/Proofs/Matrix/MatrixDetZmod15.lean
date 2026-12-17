module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34

@[expose] public section

namespace AuxNs3019.AuxNs2613

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def aux_sym_3856 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) : ZMod p :=
  v 0 * (J *ᵥ v) 1 - v 1 * (J *ᵥ v) 0

theorem aux_ne_zero_lem_242 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (aux_sym_989 : b 0 ≠ 0) : J 1 0 ≠ 0 := by
  intro h_step_42554
  have aux_sym_10280 := congrFun haJ 0
  have aux_sym_2639 := congrFun h_step_47458 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, h_step_42554, mul_zero,
    add_zero] at aux_sym_10280 aux_sym_2639
  have h1 : J 0 0 = c := by
    have : a 0 * (J 0 0 - c) = 0 := by linear_combination aux_sym_10280
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0)
  have h2 : J 0 0 = -c := by
    have : b 0 * (J 0 0 + c) = 0 := by linear_combination aux_sym_2639
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left aux_sym_989)
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have : 2 * c = 0 := by linear_combination h2 - h1
  exact hc ((mul_eq_zero.1 this).resolve_left h2p)

theorem eq_of_matrix_zmod_lem_88 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (aux_sym_989 : b 0 ≠ 0) : J 1 1 = -J 0 0 ∧ J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2 := by
  have aux_sym_10280 := congrFun haJ 0
  have E2 := congrFun haJ 1
  have aux_sym_2639 := congrFun h_step_47458 0
  have aux_sym_6929 := congrFun h_step_47458 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at aux_sym_10280 E2 aux_sym_2639 aux_sym_6929
  have aux_sym_918 : (J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0 = 0 := by
    have : a 0 * ((J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 - c) * aux_sym_10280 - J 1 0 * E2
    exact (mul_eq_zero.1 this).resolve_left ha0
  have aux_sym_3199 : (J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0 = 0 := by
    have : b 0 * ((J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 + c) * aux_sym_2639 - J 1 0 * aux_sym_6929
    exact (mul_eq_zero.1 this).resolve_left aux_sym_989
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have aux_sym_6778 : J 0 0 + J 1 1 = 0 := by
    have : (2 * c) * (J 0 0 + J 1 1) = 0 := by linear_combination aux_sym_3199 - aux_sym_918
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2p hc)
  refine ⟨by linear_combination aux_sym_6778, ?_⟩
  linear_combination aux_sym_918 + c * aux_sym_6778

theorem eq_of_zmod_lem_230 (g : SL(2, ZMod p)) (v w : Fin 2 → ZMod p) :
    (g.1 *ᵥ v) 0 * (g.1 *ᵥ w) 1 - (g.1 *ᵥ v) 1 * (g.1 *ᵥ w) 0 = v 0 * w 1 - v 1 * w 0 := by
  have aux_sym_6395 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * aux_sym_6395

theorem eq_of_matrix_zmod_lem_21 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) (v : Fin 2 → ZMod p) :
    aux_sym_3856 J (g.1 *ᵥ v) = aux_sym_3856 J v ∨ aux_sym_3856 J (g.1 *ᵥ v) = -aux_sym_3856 J v := by
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · left
    have aux_sym_5952 : J *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ (J *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec, h]
    unfold aux_sym_3856
    rw [aux_sym_5952, eq_of_zmod_lem_230]
  · right
    have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
    have aux_sym_5952 : J *ᵥ (g.1 *ᵥ v) = -(g.1 *ᵥ (J *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, h', neg_mulVec]
    unfold aux_sym_3856
    rw [aux_sym_5952]
    have := eq_of_zmod_lem_230 g v (J *ᵥ v)
    simp only [Pi.neg_apply]
    linear_combination -this

theorem eq_of_matrix_zmod_lem_89 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (aux_sym_989 : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) (h_step_42554 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 1 1 = -g 0 0 ∧ g 0 1 * J 1 0 = -2 * J 0 0 * g 0 0 ∧ g 0 0 ^ 2 = -1 := by
  have h_step_20615 := aux_ne_zero_lem_242 hp hc haJ h_step_47458 ha0 aux_sym_989
  have aux_sym_6395 : g.1 0 0 * g.1 1 1 = 1 := by
    have := g.2
    rw [det_fin_two, h_step_42554, mul_zero, sub_zero] at this
    exact this
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exfalso
    have aux_sym_10327 := congrFun (congrFun h 1) 0
    have aux_sym_6981 := congrFun (congrFun h 0) 0
    simp only [mul_apply, Fin.sum_univ_two, h_step_42554, zero_mul, mul_zero, zero_add, add_zero] at aux_sym_10327 aux_sym_6981
    have hd : g.1 1 1 = g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 - g.1 0 0) = 0 := by linear_combination aux_sym_10327
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_step_20615)
    have hb : g.1 0 1 = 0 := by
      have : J 1 0 * g.1 0 1 = 0 := by linear_combination aux_sym_6981
      exact (mul_eq_zero.1 this).resolve_left h_step_20615
    rw [hd] at aux_sym_6395
    have hsq : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination aux_sym_6395
    rcases mul_eq_zero.1 hsq with hx | hx
    · apply h1
      have hx' : g.1 0 0 = 1 := sub_eq_zero.1 hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, h_step_42554, hd]
    · apply h2
      have hx' : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, h_step_42554, hd]
  · have aux_sym_10327 := congrFun (congrFun h 1) 0
    have aux_sym_6981 := congrFun (congrFun h 0) 0
    simp only [Matrix.neg_apply, mul_apply, Fin.sum_univ_two, h_step_42554, zero_mul, mul_zero, zero_add,
      add_zero] at aux_sym_10327 aux_sym_6981
    have hd : g.1 1 1 = -g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 + g.1 0 0) = 0 := by linear_combination aux_sym_10327
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left h_step_20615)
    refine ⟨hd, by linear_combination aux_sym_6981, ?_⟩
    rw [hd] at aux_sym_6395
    linear_combination -aux_sym_6395

theorem eq_of_matrix_zmod_lem_60 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (aux_sym_989 : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) (h_step_42554 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 0 0 ^ 2 = -1 :=
  (eq_of_matrix_zmod_lem_89 hp hc haJ h_step_47458 ha0 aux_sym_989 hg h_step_42554 h1 h2).2.2

theorem zmod_finset_le_lem_30 :
    (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ 2 := by
  by_cases aux_sym_8036 : (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).Nonempty
  · obtain ⟨r, hr⟩ := aux_sym_8036
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    calc (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ ({r, -r} : Finset (ZMod p)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : (x - r) * (x + r) = 0 := by linear_combination hx - hr
          rcases mul_eq_zero.1 this with h | h
          · simp [sub_eq_zero.1 h]
          · simp [eq_neg_of_add_eq_zero_left h]
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 aux_sym_8036]
    simp

theorem card_eq_zero_of_matrix_zmod_lem_2 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (aux_sym_989 : b 0 ≠ 0) :
    ((matrixZmodFinsetDef_7 J).filter fun g => g 1 0 = 0 ∧ g ≠ 1 ∧ g ≠ -1).card ≤ 2 := by
  have h_step_20615 := aux_ne_zero_lem_242 hp hc haJ h_step_47458 ha0 aux_sym_989
  refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => g 0 0) ?_ ?_)
    zmod_finset_le_lem_30
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact eq_of_matrix_zmod_lem_60 hp hc haJ h_step_47458 ha0 aux_sym_989 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  · intro g hg g' hg' hgg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg hg'
    simp only at hgg
    obtain ⟨d1, c1, -⟩ := eq_of_matrix_zmod_lem_89 hp hc haJ h_step_47458 ha0 aux_sym_989 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    obtain ⟨d2, c2, -⟩ :=
      eq_of_matrix_zmod_lem_89 hp hc haJ h_step_47458 ha0 aux_sym_989 hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2
    have aux_sym_3145 : g.1 0 1 = g'.1 0 1 := by
      have : J 1 0 * (g.1 0 1 - g'.1 0 1) = 0 := by linear_combination c1 - c2 - 2 * J 0 0 * hgg
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_step_20615)
    ext i j
    fin_cases i <;> fin_cases j
    · exact hgg
    · exact aux_sym_3145
    · simp [hg.2.1, hg'.2.1]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [d1, d2, hgg]



theorem zmod_ne_zero_lem_25 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem eq_of_zmod_lem_337 {h : SL(2, ZMod p)} {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h 0 0 + h 1 1 = 2 := by
  have h0 : (h.1 - 1) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hfix, sub_self]
  have aux_sym_6395 : (h.1 - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, aux_sym_6589, h0⟩
  have aux_sym_1538 : h.1.det = 1 := h.2
  rw [det_fin_two] at aux_sym_6395 aux_sym_1538
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at aux_sym_6395
  linear_combination aux_sym_1538 - aux_sym_6395

theorem eq_of_matrix_zmod_lem_41 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {c : ZMod p}
    (hc : c ≠ 0) (hl : J 1 0 ≠ 0) (aux_sym_6778 : J 1 1 = -J 0 0)
    (aux_sym_6395 : J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2) {h : SL(2, ZMod p)}
    (hh : h.1 * J = J * h.1 ∨ h.1 * J = -(J * h.1)) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h = 1 := by
  have htwo := eq_of_zmod_lem_337 aux_sym_6589 hfix
  have h2 := zmod_ne_zero_lem_25 hp
  have aux_sym_1538 : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have hd : h.1.det = 1 := h.2
    rwa [det_fin_two] at hd
  have hC : J 0 0 ^ 2 + J 0 1 * J 1 0 = c ^ 2 := by
    rw [aux_sym_6778] at aux_sym_6395
    linear_combination -aux_sym_6395
  rcases hh with hh | hh
  · have aux_sym_6981 := congrFun (congrFun hh 0) 0
    have aux_sym_10327 := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two] at aux_sym_6981 aux_sym_10327
    have h1 : h 0 1 * J 1 0 = J 0 1 * h 1 0 := by linear_combination aux_sym_6981
    have h3 : J 1 0 * (h 0 0 - h 1 1) = 2 * J 0 0 * h 1 0 := by
      rw [aux_sym_6778] at aux_sym_10327
      linear_combination -aux_sym_10327
    have hz : 4 * c ^ 2 * h 1 0 ^ 2 = 0 := by
      linear_combination (-4 * h 1 0 ^ 2) * hC -
        (2 * J 0 0 * h 1 0 + J 1 0 * (h 0 0 - h 1 1)) * h3 - 4 * J 1 0 * h 1 0 * h1 +
        J 1 0 ^ 2 * (h 0 0 + h 1 1 + 2) * htwo - 4 * J 1 0 ^ 2 * aux_sym_1538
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
  · have aux_sym_10327 := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at aux_sym_10327
    rw [aux_sym_6778] at aux_sym_10327
    have hs : J 1 0 * (h 0 0 + h 1 1) = 0 := by linear_combination aux_sym_10327
    have := (mul_eq_zero.1 hs).resolve_left hl
    rw [htwo] at this
    exact absurd this h2

theorem eq_of_matrix_zmod_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} {s : ZMod p}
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

theorem zmod_eq_of_matrix_lem_4 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) : ∃ s : ZMod p, s * s = 1 ∧ (s = 1 ∨ s = -1) ∧
      g.1 * J = s • (J * g.1) := by
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, by ring, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, Or.inr rfl, by rw [h, neg_one_smul]⟩

theorem eq_of_matrix_zmod_lem_39 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (aux_sym_989 : b 0 ≠ 0) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0)
    {g g' : SL(2, ZMod p)} (hg : g ∈ matrixZmodFinsetDef_7 J) (hg' : g' ∈ matrixZmodFinsetDef_7 J)
    (e : g.1 *ᵥ v = g'.1 *ᵥ v) : g = g' := by
  have hl := aux_ne_zero_lem_242 hp hc haJ h_step_47458 ha0 aux_sym_989
  obtain ⟨aux_sym_6778, aux_sym_6395⟩ := eq_of_matrix_zmod_lem_88 hp hc haJ h_step_47458 ha0 aux_sym_989
  obtain ⟨s, hss, hs1, hs⟩ := zmod_eq_of_matrix_lem_4 hg
  obtain ⟨s', hss', h_step_31579, hs'⟩ := zmod_eq_of_matrix_lem_4 hg'
  have hi := eq_of_matrix_zmod_lem_2 hss' hs'
  have hm : (g'⁻¹ * g).1 = (g'⁻¹).1 * g.1 := rfl
  have aux_sym_8200 : (g'⁻¹ * g).1 * J = (s * s') • (J * (g'⁻¹ * g).1) := by
    rw [hm, Matrix.mul_assoc, hs, Matrix.mul_smul, ← Matrix.mul_assoc, hi,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have h_step_56076 : (g'⁻¹ * g).1 * J = J * (g'⁻¹ * g).1 ∨ (g'⁻¹ * g).1 * J = -(J * (g'⁻¹ * g).1) := by
    rcases hs1 with rfl | rfl <;> rcases h_step_31579 with rfl | rfl
    · left; simpa using aux_sym_8200
    · right; simpa using aux_sym_8200
    · right; simpa using aux_sym_8200
    · left; simpa using aux_sym_8200
  have hfix : (g'⁻¹ * g).1 *ᵥ v = v := by
    have aux_sym_2961 : (g'⁻¹).1 * g'.1 = 1 := congrArg Subtype.val (inv_mul_cancel g')
    rw [hm, ← mulVec_mulVec, e, mulVec_mulVec, aux_sym_2961, one_mulVec]
  have h1 := eq_of_matrix_zmod_lem_41 hp hc hl aux_sym_6778 aux_sym_6395 h_step_56076 aux_sym_6589 hfix
  exact (inv_mul_eq_one.1 h1).symm

theorem card_le_lem_144 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (aux_sym_989 : b 0 ≠ 0) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0)
    (w : Fin 2 → ZMod p) : ((matrixZmodFinsetDef_7 J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  refine (Finset.card_le_one.2 fun g hg g' hg' => ?_).trans (by norm_num)
  simp only [Finset.mem_filter] at hg hg'
  exact eq_of_matrix_zmod_lem_39 hp hc haJ h_step_47458 ha0 aux_sym_989 aux_sym_6589 hg.1 hg'.1 (hg.2.trans hg'.2.symm)

theorem card_le_of_matrix_zmod_lem_3 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_47458 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (aux_sym_989 : b 0 ≠ 0) :
    (matrixZmodFinsetDef_7 J).card ≤ 2 * p := by
  have hl := aux_ne_zero_lem_242 hp hc haJ h_step_47458 ha0 aux_sym_989
  obtain ⟨aux_sym_6778, aux_sym_6395⟩ := eq_of_matrix_zmod_lem_88 hp hc haJ h_step_47458 ha0 aux_sym_989
  set α : Fin 2 → ZMod p := ![c + J 0 0, J 1 0] with h_step_15877
  have hα : α ≠ 0 := fun h => hl (by simpa [α] using congrFun h 1)
  have h_step_21893 : J *ᵥ α = c • α := by
    ext i
    fin_cases i
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      rw [aux_sym_6778] at aux_sym_6395
      linear_combination -aux_sym_6395
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      rw [aux_sym_6778]
      ring
  have hK : ∀ μ : ZMod p, (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card ≤ p := by
    intro μ
    calc (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card
        ≤ (Finset.univ : Finset (ZMod p)).card := by
          refine Finset.card_le_card_of_injOn (fun u => u 1) (by intro u _; simp) ?_
          intro u hu u' hu' e
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hu'
          have h1 := congrFun hu 1
          have h_step_48525 := congrFun hu' 1
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1 h_step_48525
          have e' : u 1 = u' 1 := e
          have h0 : u 0 = u' 0 := by
            apply mul_left_cancel₀ hl
            linear_combination h1 - h_step_48525 + (μ - J 1 1) * e'
          funext i
          fin_cases i
          · exact h0
          · exact e'
      _ = p := by simp [ZMod.card]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g.1 *ᵥ α) (matrixZmodFinsetDef_7 J) :=
    fun g hg g' hg' e => eq_of_matrix_zmod_lem_39 hp hc haJ h_step_47458 ha0 aux_sym_989 hα hg hg' e
  have hsub : (matrixZmodFinsetDef_7 J).image (fun g : SL(2, ZMod p) => g.1 *ᵥ α) ⊆
      (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = c • u) ∪
        (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = (-c) • u) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hg with h | h
    · left
      rw [mulVec_mulVec, ← h, ← mulVec_mulVec, h_step_21893, mulVec_smul]
    · right
      have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
      rw [mulVec_mulVec, h', neg_mulVec, ← mulVec_mulVec, h_step_21893, mulVec_smul]
      simp
  calc (matrixZmodFinsetDef_7 J).card
      = ((matrixZmodFinsetDef_7 J).image fun g : SL(2, ZMod p) => g.1 *ᵥ α).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p + p := add_le_add (hK c) (hK (-c))
    _ = 2 * p := by ring

end AuxNs3019.AuxNs2613
