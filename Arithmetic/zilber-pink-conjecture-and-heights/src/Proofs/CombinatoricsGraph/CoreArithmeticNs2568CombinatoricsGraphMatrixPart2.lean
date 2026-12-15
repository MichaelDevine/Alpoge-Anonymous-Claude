import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit

set_option autoImplicit false

namespace PureShimura.CoreArithmeticNs2568
open Matrix

theorem combinatorics_graph_prop_of_matrix_lem_24 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : MatrixLinearNs2280 v r A) (hr : r ≤ r') : MatrixLinearNs2280 v r' A := fun i j => (h i j).trans hr

theorem norm_eq_of_prime_lem_54 {l : ℕ} [Fact l.Prime] (i : ℕ) (z : ℚ_[l]) :
    ‖(l : ℚ_[l]) ^ i * z‖ = ((l : ℝ) ^ i)⁻¹ * ‖z‖ := by
  rw [norm_mul, Padic.norm_p_pow, _root_.zpow_neg, _root_.zpow_natCast]

theorem abs_prop_of_prime_lem_2 {n l : ℕ} [Fact l.Prime] (i j : ℕ) (a g : GL (Fin n) ℚ_[l])
    (ha : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ i) (a⁻¹).1) (hd : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ (i + j))⁻¹) (g.1 - a.1)) :
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (a⁻¹ * g).1 ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |((l : ℝ) ^ j)⁻¹| ((a⁻¹ * g).1 - 1) := by
  have e : (a⁻¹ * g).1 - 1 = (a⁻¹).1 * (g.1 - a.1) := by
    rw [Units.val_mul, mul_sub, Units.inv_mul]
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hp : (0 : ℝ) < (l : ℝ) ^ i := by positivity
  have r : (l : ℝ) ^ i * ((l : ℝ) ^ (i + j))⁻¹ = ((l : ℝ) ^ j)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have b : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |((l : ℝ) ^ j)⁻¹| ((a⁻¹ * g).1 - 1) := by
    rw [e, abs_of_nonneg (by positivity), ← r]
    exact ha.mul hd (by positivity) (by positivity)
  refine ⟨?_, b⟩
  have : (a⁻¹ * g).1 = 1 + ((a⁻¹ * g).1 - 1) := by abel
  rw [this]
  refine MatrixLinearNs2280.add mvpoly_poly_matrix_le_lem_16 (combinatorics_graph_prop_of_matrix_lem_24 b ?_)
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hl)

theorem norm_le_of_prime_lem_26 {l : ℕ} [Fact l.Prime] (i N : ℕ) (x y : ℚ_[l]) (hx : ‖(l : ℚ_[l]) ^ i * x‖ ≤ 1)
    (hy : ‖(l : ℚ_[l]) ^ i * y‖ ≤ 1)
    (h : PadicInt.toZModPow N (⟨_, hx⟩ : ℤ_[l]) = PadicInt.toZModPow N (⟨_, hy⟩ : ℤ_[l])) :
    ‖(l : ℚ_[l]) ^ i * (x - y)‖ ≤ (l : ℝ) ^ (-(N : ℤ)) := by
  let x' : ℤ_[l] := ⟨_, hx⟩
  let y' : ℤ_[l] := ⟨_, hy⟩
  have hm : x' - y' ∈ Ideal.span {(l : ℤ_[l]) ^ N} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, sub_self]
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ N).2 hm
  rw [PadicInt.norm_def, PadicInt.coe_sub] at this
  rw [mul_sub]
  exact this

noncomputable def matrixZmodMatrixDef_2 {n l : ℕ} [Fact l.Prime] (i N : ℕ) (A : Matrix (Fin n) (Fin n) ℚ_[l]) :
    Matrix (Fin n) (Fin n) (ZMod (l ^ N)) :=
  Matrix.of fun k m => if h : ‖(l : ℚ_[l]) ^ i * A k m‖ ≤ 1 then PadicInt.toZModPow N ⟨_, h⟩ else 0

theorem combinatorics_graph_prop_of_matrix_prime_lem {n l : ℕ} [Fact l.Prime] (i j : ℕ) (A B : Matrix (Fin n) (Fin n) ℚ_[l])
    (hA : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ i) A) (hB : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ i) B)
    (h : matrixZmodMatrixDef_2 i (2 * i + j) A = matrixZmodMatrixDef_2 i (2 * i + j) B) :
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ (i + j))⁻¹) (A - B) := by
  intro k m
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hp : (0 : ℝ) < (l : ℝ) ^ i := by positivity
  have hx : ‖(l : ℚ_[l]) ^ i * A k m‖ ≤ 1 := by
    rw [norm_eq_of_prime_lem_54, inv_mul_le_iff₀ hp, mul_one]; exact hA k m
  have hy : ‖(l : ℚ_[l]) ^ i * B k m‖ ≤ 1 := by
    rw [norm_eq_of_prime_lem_54, inv_mul_le_iff₀ hp, mul_one]; exact hB k m
  have e := congrFun (congrFun h k) m
  simp only [matrixZmodMatrixDef_2, Matrix.of_apply] at e
  rw [dif_pos hx, dif_pos hy] at e
  have := norm_le_of_prime_lem_26 i (2 * i + j) _ _ hx hy e
  rw [norm_eq_of_prime_lem_54, _root_.zpow_neg, _root_.zpow_natCast, inv_mul_le_iff₀ hp] at this
  show ‖(A - B) k m‖ ≤ _
  rw [Matrix.sub_apply]
  calc ‖A k m - B k m‖ ≤ (l : ℝ) ^ i * ((l : ℝ) ^ (2 * i + j))⁻¹ := this
    _ = ((l : ℝ) ^ (i + j))⁻¹ := by
      rw [show 2 * i + j = i + (i + j) by ring, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem prime_eq_lem_270 : IsArtinGaloisEqPred1374 := by
  intro n L l _ i j
  classical
  have combinatorics_graph_ne_zero_lem_98 : l.Prime := Fact.out
  haveI : NeZero (l ^ (2 * i + j)) := ⟨pow_ne_zero _ combinatorics_graph_ne_zero_lem_98.ne_zero⟩
  let X : GL (Fin n) ℚ_[l] → Prop := fun g => g ∈ G L ℚ_[l] ∧ AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ i) g
  let f : Matrix (Fin n) (Fin n) (ZMod (l ^ (2 * i + j))) → GL (Fin n) ℚ_[l] := fun M =>
    if h : ∃ g, X g ∧ matrixZmodMatrixDef_2 i (2 * i + j) g.1 = M then h.choose else 1
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_eq_nat_card]
    apply le_of_eq
    show Nat.card (Fin n → Fin n → ZMod (l ^ (2 * i + j))) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  · intro g hg hb
    have h : ∃ g', X g' ∧ matrixZmodMatrixDef_2 i (2 * i + j) g'.1 = matrixZmodMatrixDef_2 i (2 * i + j) g.1 := ⟨g, ⟨hg, hb⟩, rfl⟩
    refine ⟨f (matrixZmodMatrixDef_2 i (2 * i + j) g.1), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hf : f (matrixZmodMatrixDef_2 i (2 * i + j) g.1) = h.choose := dif_pos h
    rw [hf]
    obtain ⟨⟨haG, h_step_hyp_15194⟩, hac⟩ := h.choose_spec
    have d1 := combinatorics_graph_prop_of_matrix_prime_lem i j _ _ hb.1 h_step_hyp_15194.1 hac.symm
    have d2 := combinatorics_graph_prop_of_matrix_prime_lem i j _ _ h_step_hyp_15194.1 hb.1 hac
    refine Subgroup.mem_inf.2 ⟨(G L ℚ_[l]).mul_mem ((G L ℚ_[l]).inv_mem haG) hg, ?_⟩
    refine (Submonoid.mem_units_iff _ _).2 ⟨abs_prop_of_prime_lem_2 i j _ g h_step_hyp_15194.2 d1, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv]
    exact abs_prop_of_prime_lem_2 i j g _ hb.2 d2

end PureShimura.CoreArithmeticNs2568
