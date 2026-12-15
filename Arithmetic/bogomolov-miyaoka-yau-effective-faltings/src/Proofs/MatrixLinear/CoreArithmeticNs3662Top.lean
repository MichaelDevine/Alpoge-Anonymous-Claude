import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module
open scoped NNReal Classical

namespace MatrixLinearNs1316

open Polynomial Finset

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

def Top (q : Polynomial Ω) (s : ℝ≥0) : Prop := (∀ k, b (q.coeff k) ≤ s) ∧ ∃ k, b (q.coeff k) = s

theorem Top.matrix_linear_eq_lem_192 {q : Polynomial Ω} {s : ℝ≥0} (h : Top b q s) (y : Ω) : Top b ((X - C y) * q) (max 1 (b y) * s) := by
  have c0 : ((X - C y) * q).coeff 0 = -(y * q.coeff 0) := by simp
  have c1 : ∀ k, ((X - C y) * q).coeff (k + 1) = q.coeff k - y * q.coeff (k + 1) := fun k => by simp [sub_mul]
  have l1 : ∀ k, b (y * q.coeff k) ≤ max 1 (b y) * s := fun k => by
    rw [map_mul]
    exact mul_le_mul' (le_max_right _ _) (h.1 k)
  have up : ∀ k, b (((X - C y) * q).coeff k) ≤ max 1 (b y) * s := fun k => by
    cases k with
    | zero => simpa [c0] using l1 0
    | succ k => exact c1 k ▸ b.map_sub_le ((h.1 k).trans (le_mul_of_one_le_left' (le_max_left _ _))) (l1 _)
  refine ⟨up, ?_⟩
  rcases eq_or_ne s 0 with rfl | s0
  · exact ⟨0, le_antisymm (up 0) (by simp)⟩
  rcases le_or_gt (b y) 1 with hy | hy
  · obtain ⟨k, hk, hm⟩ := (q.support.filter fun k => b (q.coeff k) = s).exists_max_image id (h.2.imp fun k hk =>
      mem_filter.2 ⟨mem_support_iff.2 (b.ne_zero_iff.1 (hk.trans_ne s0)), hk⟩)
    have h1 := (mem_filter.1 hk).2
    refine ⟨k + 1, ?_⟩
    rw [c1, max_eq_left hy, one_mul, b.map_sub_eq_of_lt_left, h1]
    rw [h1, map_mul]
    refine (mul_le_of_le_one_left' hy).trans_lt (lt_of_le_of_ne (h.1 _) fun e => ?_)
    simpa using hm _ (mem_filter.2 ⟨mem_support_iff.2 (b.ne_zero_iff.1 (e.trans_ne s0)), e⟩)
  · obtain ⟨k, hk⟩ := h.2
    refine ⟨k, ?_⟩
    rw [max_eq_right hy.le]
    cases k with
    | zero => rw [c0, Valuation.map_neg, map_mul, hk]
    | succ k =>
      rw [c1, b.map_sub_eq_of_lt_right, map_mul, hk]
      rw [map_mul, hk]
      exact (h.1 k).trans_lt (lt_mul_of_one_lt_left (pos_iff_ne_zero.2 s0) hy)

def M (n : Ω → Ω → ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := b p.leadingCoeff * (p.roots.map fun x => n (-x) 1 / n 1 0).prod

theorem abs_lt_of_poly_lem_2 (n : Ω → Ω → ℝ≥0) (p q : Polynomial Ω) : M b n (p * q) = M b n p * M b n q := by
  rcases eq_or_ne (p * q) 0 with h | h
  · rcases mul_eq_zero.1 h with rfl | rfl <;> simp [M]
  · rw [M, M, M, roots_mul h, leadingCoeff_mul, map_mul, Multiset.map_add, Multiset.prod_add, mul_mul_mul_comm]

def CoreArithmeticNs1322 (n : Ω → Ω → ℝ≥0) (α β c : Ω) : Prop :=
  α ≠ 0 ∧ β ≠ 0 ∧ ∀ x y, n (x * α - y * β * c) (y * β) = max (b x) (b y)

theorem CoreArithmeticNs1322.on [IsAlgClosed Ω] {n : Ω → Ω → ℝ≥0} {α β c : Ω} (h : CoreArithmeticNs1322 b n α β c) (j : ℕ) :
    MatrixLinearNs1310 b (fun p => n 1 0 ^ j * M b n p) fun k : Fin (j + 1) => C (α ^ j) * (C (β / α) * (X - C c)) ^ k.1 := by
  obtain ⟨a0, matrix_linear_eq_lem_4104, h⟩ := h
  have a1 := b.ne_zero_iff.2 a0
  have mvpoly_poly_eq_lem_1986 := b.ne_zero_iff.2 matrix_linear_eq_lem_4104
  have n1 : n 1 0 = (b α)⁻¹ := by simpa [a0] using h α⁻¹ 0
  have MC : ∀ a, M b n (C a) = b a := fun a => by simp [M]
  have lin : ∀ y, M b n (C (β / α) * (X - C c) - C y) = max 1 (b y) := fun y => by
    have e1 : C (β / α) * (X - C c) - C y = C (β / α) * (X - C (c + y * α / β)) := by
      rw [map_add, ← sub_sub, mul_sub _ (X - C c), ← map_mul]
      congr 2
      field_simp
    have e2 := h (-y / β) β⁻¹
    rw [show -y / β * α - β⁻¹ * β * c = -(c + y * α / β) by field_simp; ring, inv_mul_cancel₀ matrix_linear_eq_lem_4104] at e2
    rw [e1, abs_lt_of_poly_lem_2, MC, M, roots_X_sub_C, leadingCoeff_X_sub_C, map_one, one_mul, Multiset.map_singleton,
      Multiset.prod_singleton, e2, n1, map_div₀, map_div₀, Valuation.map_neg, map_inv₀, ← one_div (b β),
      max_div_div_right zero_le, max_comm]
    field_simp
  have key : ∀ q : Polynomial Ω, Top b q (M b n (q.comp (C (β / α) * (X - C c)))) := fun q => by
    rw [(IsAlgClosed.splits q).eq_prod_roots]
    generalize q.leadingCoeff = a, q.roots = s
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, C_comp, MC]
      exact ⟨fun k => by rw [coeff_C]; split_ifs <;> simp, 0, by simp⟩
    | cons y s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comp, abs_lt_of_poly_lem_2, sub_comp, X_comp, C_comp, lin]
      exact ih.matrix_linear_eq_lem_192 b y
  intro a
  obtain ⟨linear_recurrence_eq_lem_486, k, linear_recurrence_eq_lem_500⟩ := key (∑ k : Fin (j + 1), monomial k (a k))
  have cf : ∀ k : Fin (j + 1), (∑ k : Fin (j + 1), monomial k.1 (a k)).coeff k = a k := fun k => by
    simp [coeff_monomial, Fin.val_inj]
  have e1 : ∑ k : Fin (j + 1), a k • (C (α ^ j) * (C (β / α) * (X - C c)) ^ k.1) =
      C (α ^ j) * (∑ k : Fin (j + 1), monomial k (a k)).comp (C (β / α) * (X - C c)) := by
    rw [Polynomial.sum_comp, mul_sum]
    exact sum_congr rfl fun k _ => by rw [monomial_comp, smul_eq_C_mul, mul_left_comm]
  simp only
  rw [e1, abs_lt_of_poly_lem_2, MC, n1, map_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ a1, one_pow, one_mul]
  refine le_antisymm ?_ (Finset.sup_le fun i _ => cf i ▸ linear_recurrence_eq_lem_486 i)
  rw [← linear_recurrence_eq_lem_500, finset_sum_coeff]
  refine b.map_sum_le fun i _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact le_sup (f := fun i => b (a i)) (mem_univ i)
  · simp

theorem det_eq_lem_342 {n : Ω → Ω → ℝ≥0} (N : Subfield Ω) {p q r s : Ω} (hp : p ∈ N) (hq : q ∈ N) (hr : r ∈ N) (hs : s ∈ N)
    (hle : b q ≤ b s) (h : ∀ x y, n (x * p + y * r) (x * q + y * s) = max (b x) (b y)) :
    ∃ α ∈ N, ∃ β ∈ N, ∃ c ∈ N, CoreArithmeticNs1322 b n α β c := by
  have z : ∀ x y, x * p + y * r = 0 → x * q + y * s = 0 → x = 0 ∧ y = 0 := fun x y h1 h2 => by
    have := (h x y).symm.trans ((congrArg₂ n (by simp [h1]) (by simp [h2])).trans (h 0 0))
    simpa using this
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain rfl : q = 0 := by simpa using hle
    obtain ⟨rfl, -⟩ := z r (-p) (by ring) (by ring)
    simpa using z 0 1
  refine ⟨p - q / s * r, sub_mem hp (mul_mem (div_mem hq hs) hr), s, hs, -r / s, div_mem (neg_mem hr) hs,
    fun e => one_ne_zero (z 1 (-(q / s)) (by linear_combination e) (by field_simp; ring)).1, s0, fun x y => ?_⟩
  refine ((congrArg₂ n (by field_simp; ring) (by field_simp; ring)).trans (h x (y - x * (q / s)))).trans ?_
  have l : b (x * (q / s)) ≤ b x := by
    rw [map_mul, map_div₀]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ hle zero_le)
  rcases le_or_gt (b y) (b x) with h1 | h1
  · rw [max_eq_left h1, max_eq_left (b.map_sub_le h1 l)]
  · rw [b.map_sub_eq_of_lt_left (l.trans_lt h1)]

theorem submodule_det_eq_of_matrix_lem {V : Type} [AddCommGroup V] [Module Ω V] (h : IsContCompactNormExistsPred Ω V V b) {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    {g : Matrix (Fin r) (Fin r) Ω} (hg : g.det ≠ 0) (on : MatrixLinearNs1310 b ν fun i => ∑ j, g i j • e j) :
    matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν e) = -matrixLinearDef_900 (b g.det) ∧
      Submodule.span Ω (Set.range fun i => ∑ j, g i j • e j) = .span Ω (Set.range e) := by
  have e1 : ∀ i, ∑ j, g⁻¹ i j • ∑ k, g j k • e k = e i := fun i => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hg), Matrix.one_apply]
  have := h.matrix_prod_eq_lem_10 ν r _ g⁻¹ on
  simp only [e1] at this
  refine ⟨by rw [this, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, log_le_lem_40],
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact e1 i ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end MatrixLinearNs1316

open MatrixLinearNs1316 Polynomial Finset in
theorem matrix_linear_eq_lem_8352 : IsArtinGaloisEqPred1108 := by
  intro hN hM _ _ hB hL hS hK L Ω _ _ _ t hb V _ _ _ _ _ _ _ _ ν W ε hW h2 hε
  have matrixLinearDef_444 := hM L Ω t hb
  have := hb.closed
  obtain ⟨e, li, rfl⟩ : ∃ e : Fin 2 → V, LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W := by
    have := Module.finite_of_finrank_pos (h2 ▸ two_pos)
    exact h2 ▸ ⟨ArtinGaloisStruct12 W, lin_indep_submodule_eq_lem_10 W⟩
  obtain ⟨schemesCurvesDef_666, mv, ⟨N₀, abelianHeightsDef_526⟩, poly_iff_of_inj_lem⟩ := hB L Ω t hb V V V ν 2 e hW li
  obtain ⟨N, -, rat, prod_mem_of_submodule_lem_12⟩ := hS L Ω t hb V V V N₀ ν 2 e li abelianHeightsDef_526 hW
  obtain ⟨h, mk⟩ := hK L Ω t hb N
  obtain ⟨j, hj⟩ := exists_nat_gt (h / ε)
  let n : ArtinGaloisDefsNs6 L t → Ω → Ω → ℝ≥0 := fun b x y => ν b (x • e 0 + y • e 1)
  let G : ArtinGaloisDefsNs6 L t → Polynomial Ω → ℝ≥0 := fun b p => n b 1 0 ^ j * M b.1 (n b) p
  let E : Fin (j + 1) → Polynomial Ω := fun k => X ^ k.1
  have witt_subspace_eq_of_fin_place_val_lem_2 : ∀ f : Fin 2 → ℝ≥0, univ.sup f = max (f 0) (f 1) := fun f => by simp [univ_fin2]
  have polynomial_rings_exists_lem_626 : ∀ b (g : Matrix (Fin 2) (Fin 2) Ω), MatrixLinearNs1310 b.1 (ν b) (fun i => ∑ j, g i j • e j) ↔
      ∀ x y, n b (x * g 0 0 + y * g 1 0) (x * g 0 1 + y * g 1 1) = max (b.1 x) (b.1 y) := fun b g => by
    have : ∀ a : Fin 2 → Ω, ν b (∑ i, a i • ∑ j, g i j • e j) =
        n b (a 0 * g 0 0 + a 1 * g 1 0) (a 0 * g 0 1 + a 1 * g 1 1) := fun a => congrArg (ν b) (by
      simp only [Fin.sum_univ_two]
      module)
    exact ⟨fun h x y => ((this ![x, y]).symm.trans (h _)).trans (witt_subspace_eq_of_fin_place_val_lem_2 _), fun h a => by rw [this, h, witt_subspace_eq_of_fin_place_val_lem_2]⟩
  have loc : ∀ b, ∃ g : Matrix (Fin (j + 1)) (Fin (j + 1)) Ω, (∀ i k, g i k ∈ N.1) ∧
      MatrixLinearNs1310 b.1 (G b) (fun i => ∑ k, g i k • E k) ∧ g.det ≠ 0 ∧
      -matrixLinearDef_900 (b.1 g.det) = (j + 1) * (j / 2) * matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e) := fun b => by
    obtain ⟨g, g1, g2⟩ := prod_mem_of_submodule_lem_12 b
    rw [polynomial_rings_exists_lem_626] at g2
    obtain ⟨α, a1, β, mvpoly_poly_eq_lem_1986, c, c1, T⟩ : ∃ α ∈ N.1, ∃ β ∈ N.1, ∃ c ∈ N.1, CoreArithmeticNs1322 b.1 (n b) α β c := by
      rcases le_total (b.1 (g 0 1)) (b.1 (g 1 1)) with h | h
      · exact det_eq_lem_342 b.1 N.1.toSubfield (g1 0 0) (g1 0 1) (g1 1 0) (g1 1 1) h g2
      · exact det_eq_lem_342 b.1 N.1.toSubfield (g1 1 0) (g1 1 1) (g1 0 0) (g1 0 1) h fun x y => by
          rw [add_comm, add_comm (x * _), g2, max_comm]
    have d2 : (!![α, 0; -(β * c), β]).det = α * β := by simp
    have v2 := (submodule_det_eq_of_matrix_lem b.1 (hN Ω V V b.1) (d2 ▸ mul_ne_zero T.1 T.2.1) ((polynomial_rings_exists_lem_626 b _).2 fun x y => by
      simpa [sub_eq_add_neg, mul_assoc] using T.2.2 x y)).1
    have sh : ∀ k : ℕ, C (α ^ j) * (C (β / α) * (X - C c)) ^ k = C (α ^ j * (β / α) ^ k) * (X + C (-c)) ^ k :=
      fun k => by rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, map_neg, sub_eq_add_neg]
    have dt : (Matrix.of fun i k : Fin (j + 1) => α ^ j * (β / α) ^ i.1 * ((-c) ^ (i.1 - k.1) * i.1.choose k)).det =
        ∏ i : Fin (j + 1), α ^ j * (β / α) ^ i.1 := by
      rw [Matrix.det_of_lowerTriangular _ fun i k h => by simp [Nat.choose_eq_zero_of_lt (show i.1 < k.1 from h)]]
      simp
    have a0 := b.1.ne_zero_iff.2 T.1
    have matrix_linear_eq_lem_4104 := b.1.ne_zero_iff.2 T.2.1
    refine ⟨_, fun i k => mul_mem (mul_mem (pow_mem a1 _) (pow_mem (div_mem mvpoly_poly_eq_lem_1986 a1) _))
      (mul_mem (pow_mem (neg_mem c1) _) (N.1.natCast_mem _)), ?_, dt ▸ prod_ne_zero_iff.2 fun i _ =>
        mul_ne_zero (pow_ne_zero _ T.1) (pow_ne_zero _ (div_ne_zero T.2.1 T.1)), ?_⟩
    · convert T.on b.1 j using 2 with i
      rw [sh, as_sum_range' (_ * _) (j + 1) (((natDegree_C_mul_le _ _).trans natDegree_pow_le).trans_lt (by
        rw [natDegree_X_add_C, mul_one]; exact i.2)), sum_range]
      exact sum_congr rfl fun k _ => by rw [coeff_C_mul, coeff_X_add_C_pow, ← smul_X_eq_monomial]
    · have s1 : ∑ i : Fin (j + 1), (i.1 : ℝ) = (j + 1) * (j / 2) := by
        have := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two (j + 1))
        rw [sum_range] at this
        push_cast at this
        linarith
      refine (congrArg (fun x => -matrixLinearDef_900 (b.1 x)) dt).trans ?_
      rw [v2, d2, map_prod, sum_prod_mem_lem_42 _ _ fun i _ => by simp [T.1, T.2.1], map_mul, artin_galois_le_lem_1172 a0 matrix_linear_eq_lem_4104]
      simp only [map_mul, map_pow, div_eq_mul_inv β, map_inv₀, artin_galois_le_lem_1172 (pow_ne_zero _ a0)
        (pow_ne_zero _ (mul_ne_zero matrix_linear_eq_lem_4104 (inv_ne_zero a0))), card_eq_lem_550, artin_galois_le_lem_1172 matrix_linear_eq_lem_4104 (inv_ne_zero a0), log_le_lem_40]
      rw [sum_add_distrib, ← sum_mul _ _ (_ + _), s1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have h_step_hyp_53102 : WittSubspaceNs60 N G E := fun γ b b' hm a => by
    have h1 : ∀ x y, n b' x y = n b (γ x) (γ y) := fun x y => by simpa using rat γ b b' hm ![x, y]
    have h3 : ∑ i, γ (a i) • E i = (∑ i, a i • E i).map γ.toRingEquiv.toRingHom := by
      simp [E, Polynomial.map_sum]
    simp only [G, M]
    rw [h3, (IsAlgClosed.splits _).roots_map, leadingCoeff_map, Multiset.map_map, hm]
    simp [h1]
  have h_lin_indep_hyp_26 : LinearIndependent Ω E := by
    simpa [E, Function.comp_def, X_pow_eq_monomial] using
      (basisMonomials Ω).linearIndependent.comp (fun k : Fin (j + 1) => k.1) Fin.val_injective
  have h_step_hyp_13028 : MatrixLinearLocalNs G (.span Ω (Set.range E)) := ⟨fun b => by
    obtain ⟨g, -, g2, coreArithmeticDef_2204, -⟩ := loc b
    exact ⟨_, _, (submodule_det_eq_of_matrix_lem b.1 (hN Ω _ _ b.1) coreArithmeticDef_2204 g2).2, g2⟩, N, _, E, rfl, h_step_hyp_53102, poly_iff_of_inj_lem.imp fun a ha => ⟨ha.1, fun b h => by
      simpa using CoreArithmeticNs1322.on b.1 (n := n b) (α := 1) (β := 1) (c := 0) ⟨one_ne_zero, one_ne_zero, fun x y => by
        simpa [witt_subspace_eq_of_fin_place_val_lem_2] using ha.2 b h ![x, y]⟩ j⟩⟩
  have derivSumDef_2 : submoduleDef_78 G (.span Ω (Set.range E)) = (j + 1) * (j / 2) * submoduleDef_78 ν (.span Ω (Set.range e)) := by
    rw [(hB L Ω t hb _ V V G _ E h_step_hyp_13028 h_lin_indep_hyp_26).2.1, mv, ← matrixLinearDef_444.val_fld_2324.smul _ _ schemesCurvesDef_666]
    congr 1
    funext b
    obtain ⟨g, -, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := loc b
    exact (submodule_det_eq_of_matrix_lem b.1 (hN Ω _ _ b.1) coreArithmeticDef_2204 g2).1.trans artin_galois_eq_lem_10278
  obtain ⟨p, p1, p0, p2⟩ := mk _ G _ E j.succ_pos h_lin_indep_hyp_26 ⟨h_step_hyp_53102, fun b => (loc b).imp fun g h => ⟨h.1, h.2.1⟩⟩ h_step_hyp_13028
  by_contra hc
  push Not at hc
  have vec : ∀ x y : Ω, x ≠ 0 ∨ y ≠ 0 → (∀ b, n b x y ≠ 0) ∧ ConvexMeasureNs18 (fun b => matrixLinearDef_900 (n b x y)) ∧
      integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (n b x y)) ≤ submoduleDef_78 ν (.span Ω (Set.range e)) / 2 - ε := fun x y h => by
    have m : x • e 0 + y • e 1 ∈ Submodule.span Ω (Set.range e) := add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have z : x • e 0 + y • e 1 ≠ 0 := fun h' => by
      have := Fintype.linearIndependent_iff.1 li ![x, y] (by simpa using h')
      exact h.elim (fun h => h (this 0)) fun h => h (this 1)
    refine ⟨fun b h' => z ?_, (hL L Ω t hb V V V ν _ _ hW m z).1, (hc _ m z).le⟩
    obtain ⟨r, o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := hW.1 b
    obtain ⟨a, ha⟩ := MatrixLinearNs1310.submodule_mem_lem_4 _ (matrix_linear_le_lem_2040.ge m)
    have := ((polynomial_rings_le_lem_1078 a).symm.trans (congrArg (ν b) ha.symm)).trans h'
    rw [ha]
    exact sum_eq_zero fun i _ => by
      rw [b.1.zero_iff.1 (le_zero_iff.1 ((le_sup (f := fun i => b.1 (a i)) (mem_univ i)).trans_eq this)), zero_smul]
  obtain ⟨z0, s0, m0⟩ := vec 1 0 (.inl one_ne_zero)
  generalize submoduleDef_78 ν (.span Ω (Set.range e)) = A at *
  have pr : ∀ s : Multiset Ω, (∀ b, (s.map fun x => n b (-x) 1 / n b 1 0).prod ≠ 0) ∧
      ConvexMeasureNs18 (fun b => matrixLinearDef_900 (s.map fun x => n b (-x) 1 / n b 1 0).prod) ∧
      integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (s.map fun x => n b (-x) 1 / n b 1 0).prod) ≤
        s.card * (A / 2 - ε - integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (n b 1 0)) := fun s => by
    induction s using Multiset.induction_on with
    | empty => simpa [matrix_linear_eq_zero_lem_146] using ⟨matrix_linear_eq_zero_lem_1228, matrixLinearDef_444.val_fld_2324.mvpoly_poly_eq_lem_20.le⟩
    | cons x s ih =>
      obtain ⟨matrix_linear_mem_lem_1776, s1, m1⟩ := vec (-x) 1 (.inr one_ne_zero)
      have s2 := matrixLinearDef_444.map₂ (fun u v => u - v) _ _ (sub_self _) s1 s0
      have e1 : (fun b => matrixLinearDef_900 ((x ::ₘ s).map fun x => n b (-x) 1 / n b 1 0).prod) = ((fun b => matrixLinearDef_900 (n b (-x) 1)) -
          fun b => matrixLinearDef_900 (n b 1 0)) + fun b => matrixLinearDef_900 (s.map fun x => n b (-x) 1 / n b 1 0).prod := funext fun b => by
        rw [Multiset.map_cons, Multiset.prod_cons, artin_galois_le_lem_1172 (div_ne_zero (matrix_linear_mem_lem_1776 b) (z0 b)) (ih.1 b), div_eq_mul_inv,
          artin_galois_le_lem_1172 (matrix_linear_mem_lem_1776 b) (inv_ne_zero (z0 b)), log_le_lem_40]
        rfl
      rw [e1]
      refine ⟨fun b => by simpa [matrix_linear_mem_lem_1776 b, z0 b] using ih.1 b, matrixLinearDef_444.map₂ (· + ·) _ _ (add_zero _) s2 ih.2.1,
        (matrixLinearDef_444.val_fld_2324.add _ _ s2 ih.2.1).trans_le ?_⟩
      have := matrixLinearDef_444.val_fld_2324.core_arithmetic_prop_lem_12 matrixLinearDef_444.both s1 s0
      rw [Multiset.card_cons, Nat.cast_succ]
      linarith! [ih.2.2]
  obtain ⟨matrix_linear_mem_lem_1776, s1, m1⟩ := pr p.roots
  obtain ⟨s2, log_sum_prod_exists_lem⟩ := matrixLinearDef_444.product _ (leadingCoeff_ne_zero.2 p0)
  have lc := fun b : ArtinGaloisDefsNs6 L t => b.1.ne_zero_iff.2 (leadingCoeff_ne_zero.2 p0)
  have e1 : submoduleDef_186 G p = integrable_integral_eq_of_tendsto_lem (((j : ℝ) • fun b => matrixLinearDef_900 (n b 1 0)) + ((fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 p.leadingCoeff)) +
      fun b => matrixLinearDef_900 (p.roots.map fun x => n b (-x) 1 / n b 1 0).prod)) := congrArg integrable_integral_eq_of_tendsto_lem (funext fun b => by
    simp only [G, M]
    rw [artin_galois_le_lem_1172 (pow_ne_zero _ (z0 b)) (mul_ne_zero (lc b) (matrix_linear_mem_lem_1776 b)), card_eq_lem_550, artin_galois_le_lem_1172 (lc b) (matrix_linear_mem_lem_1776 b)]
    rfl)
  rw [matrixLinearDef_444.val_fld_2324.add ((j : ℝ) • _) (_ + _) (matrixLinearDef_444.map₂ (fun u _ => j * u) _ _ (mul_zero _) s0 s0)
    (matrixLinearDef_444.map₂ (· + ·) _ _ (add_zero _) s2 s1), matrixLinearDef_444.val_fld_2324.smul _ _ s0, matrixLinearDef_444.val_fld_2324.add _ _ s2 s1, log_sum_prod_exists_lem] at e1
  have dp : (p.roots.card : ℝ) ≤ j := by
    obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 p p1
    exact Nat.cast_le.2 ((card_roots' _).trans (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_smul_le _ _).trans ((natDegree_X_pow_le _).trans (Fin.is_le i))))
  have h3 := mul_le_mul_of_nonneg_right dp (sub_nonneg.2 m0)
  rw [derivSumDef_2, Nat.cast_succ, mul_assoc, mul_div_cancel_left₀ _ (by positivity)] at p2
  have := (div_lt_iff₀ hε).1 hj
  linarith

end Arithmetic2.CoreArithmeticNs3662
