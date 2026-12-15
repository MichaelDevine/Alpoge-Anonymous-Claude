module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

public section

namespace Corollaries

open AbcStatement WeierstrassCurve Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {E : WeierstrassCurve (ZMod p)}

section Degrees

variable {k L : Type} [Field k] [Field L] [Algebra k L] {V : WeierstrassCurve k}

private lemma combinatorics_graph_ne_zero_lem_84 (Q : (V.baseChange L).toAffine.Point) :
    Q.xRep 0 ≠ 0 ∨ Q.xRep 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  exact Q.xRep_ne_zero (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])

private lemma nat_deg_eq_of_poly_lem_2 (h_mem_hyp_3828 : PolyCoprimeNatDegStruct2) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D N' D' : Polynomial k}
    (h : IsPolyPropPred10 ξ Q N D) (h' : IsPolyPropPred10 ξ Q N' D') :
    max N.natDegree D.natDegree = max N'.natDegree D'.natDegree := by
  have := h_mem_hyp_3828 k L ξ ξ (Q.xRep 0) (Q.xRep 1) Polynomial.X 1 N' D' N D hξ isCoprime_one_right
    h'.1 h.1 (combinatorics_graph_ne_zero_lem_84 Q) (by simp) h'.2 h.2
  simpa using this

private lemma coprime_exists_lem_16 (ξ : L) : IsPolyPropPred10 ξ (0 : (V.baseChange L).toAffine.Point) 1 0 :=
  ⟨isCoprime_one_left, by simp⟩

private lemma abelian_heights_exists_lem_130 {Q : (V.baseChange L).toAffine.Point} (hQ : Q ≠ 0) :
    ∃ x y h, Q = Affine.Point.some x y h := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact ⟨x, y, h, rfl⟩

private lemma combinatorics_graph_exists_of_poly_nat_deg_lem (h_mem_hyp_3828 : PolyCoprimeNatDegStruct2) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D : Polynomial k} (h : IsPolyPropPred10 ξ Q N D)
    (hpos : 0 < max N.natDegree D.natDegree) :
    ∃ η y hh, Q = Affine.Point.some η y hh ∧ Transcendental k η := by
  by_cases hQ : Q = 0
  · subst hQ
    have := nat_deg_eq_of_poly_lem_2 h_mem_hyp_3828 hξ h (coprime_exists_lem_16 ξ)
    simp at this
    omega
  obtain ⟨η, y, hh, rfl⟩ := abelian_heights_exists_lem_130 hQ
  refine ⟨η, y, hh, rfl, ?_⟩
  rintro ⟨m, hm0, hm⟩
  have h2 : η * Polynomial.aeval ξ D = Polynomial.aeval ξ N := by simpa using h.2
  have := h_mem_hyp_3828 k L ξ η 0 1 N D m 1 0 1 hξ h.1 isCoprime_one_right isCoprime_one_right
    (Or.inr one_ne_zero) h2 (by simp [hm]) (by simp)
  have hz : m.natDegree * max N.natDegree D.natDegree = 0 := by simpa [eq_comm] using this
  have hm' : m.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hz with h | h
    · exact h
    · omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hm'] at hm hm0
  simp at hm hm0
  exact hm0 hm

end Degrees

private lemma zmod_prop_lem_30 {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) : IsAlgebraic (ZMod p) y := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hm : ∀ a : ZMod p, algebraMap (ZMod p) K a ∈ L := fun a => L.algebraMap_mem a
  let b : L := ⟨algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃,
    add_mem (mul_mem (hm _) hxL) (hm _)⟩
  let c : L := ⟨x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆, add_mem (add_mem (add_mem (pow_mem hxL 3)
      (mul_mem (hm _) (pow_mem hxL 2))) (mul_mem (hm _) hxL)) (hm _)⟩
  have hq : (X ^ 2 + C b * X - C c : L[X]).Monic := by monicity!
  have hint : IsIntegral L y := by
    refine ⟨_, hq, ?_⟩
    have he := (Affine.equation_iff _ _).mp h.1
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, b, c]
    change y ^ 2 + (algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃) * y -
      (x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆) = 0
    linear_combination he
  have : IsIntegral (ZMod p) y := isIntegral_trans y hint
  exact this.isAlgebraic

private lemma artin_galois_mem_of_ideal_lem_2 {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) :
    Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hyL : y ∈ L := mem_algebraicClosure_iff.mpr (zmod_prop_lem_30 h hx)
  have h' : (E.baseChange L).toAffine.Nonsingular ⟨x, hxL⟩ ⟨y, hyL⟩ :=
    (Affine.baseChange_nonsingular E L.val.injective _ _).mp h
  exact ⟨Affine.Point.some _ _ h', by rw [Affine.Point.map_some]; rfl⟩

private lemma combinatorics_graph_prop_lem_982 {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hm : Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range) : IsAlgebraic (ZMod p) x := by
  obtain ⟨Q, hQ⟩ := hm
  cases Q with
  | zero => exact absurd hQ (fun h' => by cases h')
  | some x' y' h' =>
    rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
    rw [← hQ.1]
    exact mem_algebraicClosure_iff.mp x'.2

private lemma zmod_prop_lem_20 (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hT : primeZmodDef_34 E φ s 1 0 (.some x y h) = 0) : IsAlgebraic (ZMod p) x := by
  have hF : Affine.Point.map (W' := E) φ (.some x y h) =
      -((s : ℤ) • Affine.Point.some x y h) := by
    simp only [primeZmodDef_34, one_smul, zero_smul, add_zero] at hT
    exact eq_neg_of_add_eq_zero_right hT
  have hx : x ^ p = x := by
    have := congrFun (congrArg Affine.Point.xRep hF) 0
    rw [Affine.Point.map_some, Affine.Point.xRep_some, hφ, Affine.Point.xRep_neg] at this
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using this
    · simpa using this
  refine ⟨X ^ p - X, FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hx]

private lemma combinatorics_graph_eq_lem_6112 (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q R : (E.baseChange K).toAffine.Point) :
    primeZmodDef_34 E φ i j l (Q + R) =
      primeZmodDef_34 E φ i j l Q + primeZmodDef_34 E φ i j l R := by
  simp only [primeZmodDef_34, map_add, smul_add]
  abel

private lemma combinatorics_graph_eq_of_zmod_lem_50 (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    primeZmodDef_34 E φ i j l (-Q) = -primeZmodDef_34 E φ i j l Q := by
  simp only [primeZmodDef_34, map_neg, smul_neg]
  abel

private lemma convex_measure_eq_lem_3516 (φ : K →ₐ[ZMod p] K) (s : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    primeZmodDef_34 E φ (2 * s) 2 0 Q =
      primeZmodDef_34 E φ s 1 0 Q + primeZmodDef_34 E φ s 1 0 Q := by
  simp only [primeZmodDef_34, zero_smul, add_zero, one_smul, two_mul, add_smul, two_zsmul]
  abel

private theorem combinatorics_graph_prop_of_poly_zmod_lem [IsAlgClosed K] (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    (N D : Polynomial (ZMod p)) (h_eq_hyp_3928 : ∀ x y h, Transcendental (ZMod p) x →
      IsPolyPropPred10 x (primeZmodDef_34 E φ s 1 0 (.some x y h)) N D)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x)
    (hr : Transcendental (ZMod p) ((primeZmodDef_34 E φ s 1 0 (.some x y h)).xRep 0))
    (coeff_ne_zero_of_val_lem : primeZmodDef_34 E φ s 1 0 (.some x y h) ≠ 0)
    (h2 : primeZmodDef_34 E φ (2 * s) 2 0 (.some x y h) ≠ 0) :
    Nat.card {T // primeZmodDef_34 E φ s 1 0 T = 0} ≤ max N.natDegree D.natDegree := by
  have hcop : IsCoprime N D := (h_eq_hyp_3928 x y h hx).1
  obtain ⟨r, r', hr', h_mem_hyp_2264⟩ := abelian_heights_exists_lem_130 coeff_ne_zero_of_val_lem
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : Transcendental (ZMod p) r := by simpa [h_mem_hyp_2264] using hr
  have key : ∀ T : {T // primeZmodDef_34 E φ s 1 0 T = 0}, ∃ ξ η hh,
      Affine.Point.some x y h + T.1 = Affine.Point.some ξ η hh ∧
        Transcendental (ZMod p) ξ := by
    intro T
    have h_step_hyp_11710 : Affine.Point.some x y h + T.1 ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      have hT : T.1 = -Affine.Point.some x y h := eq_neg_of_add_eq_zero_right h0
      have h1 := T.2
      rw [hT, combinatorics_graph_eq_of_zmod_lem_50] at h1
      exact neg_eq_zero.mp h1
    obtain ⟨ξ, η, hh, hq⟩ := abelian_heights_exists_lem_130 h_step_hyp_11710
    refine ⟨ξ, η, hh, hq, fun halg => hx ?_⟩
    have hS1 : Affine.Point.some x y h + T.1 ∈ (Affine.Point.map (W' := E)
        (algebraicClosure (ZMod p) K).val).range := by
      rw [hq]; exact artin_galois_mem_of_ideal_lem_2 hh halg
    have hS2 : T.1 ∈ (Affine.Point.map (W' := E) (algebraicClosure (ZMod p) K).val).range := by
      obtain ⟨T', hT'⟩ := T
      cases T' with
      | zero => exact zero_mem _
      | some u v core_arithmetic_eq_lem_15176 => exact artin_galois_mem_of_ideal_lem_2 core_arithmetic_eq_lem_15176 (zmod_prop_lem_20 φ hφ s core_arithmetic_eq_lem_15176 hT')
    have hS := sub_mem hS1 hS2
    rw [add_sub_cancel_right] at hS
    exact combinatorics_graph_prop_lem_982 h hS
  choose ξ η hh h_step_hyp_50318 hξ using key
  set f : K[X] := N.map (algebraMap (ZMod p) K) - C r * D.map (algebraMap (ZMod p) K) with h_step_hyp_24744
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ T, f.eval (ξ T) = 0 := by
    intro T
    have h1 := (h_eq_hyp_3928 _ _ (hh T) (hξ T)).2
    rw [← h_step_hyp_50318 T, combinatorics_graph_eq_lem_6112, T.2, add_zero, h_mem_hyp_2264, Affine.Point.xRep_some] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
    simp only [h_step_hyp_24744, eval_sub, eval_mul, eval_C, eval_map_algebraMap]
    rw [← h1, sub_self]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    intro hf
    have h_eq_hyp_1912 : N.map (algebraMap (ZMod p) K) = C r * D.map (algebraMap (ZMod p) K) :=
      sub_eq_zero.mp hf
    by_cases hD : D = 0
    · have hu : IsUnit N := isCoprime_zero_right.mp (hD ▸ hcop)
      rw [hD, Polynomial.map_zero, mul_zero] at h_eq_hyp_1912
      exact hu.ne_zero ((Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective).mp h_eq_hyp_1912)
    · have hc := congrArg (fun q => q.coeff D.natDegree) h_eq_hyp_1912
      simp only [coeff_map, coeff_C_mul] at hc
      have hlc : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hD
      apply log_height_finrank_eq_zero_of_mvpoly_poly_lem
      have norm_le_lem_480 : r = algebraMap (ZMod p) K (N.coeff D.natDegree / D.coeff D.natDegree) := by
        rw [map_div₀, hc, mul_div_assoc, div_self ((_root_.map_ne_zero _).mpr hlc), mul_one]
      rw [norm_le_lem_480]
      exact isAlgebraic_algebraMap _
  have hinj : Function.Injective ξ := by
    intro T T' hT
    have hx2 : (Affine.Point.some x y h + T.1).xRep = (Affine.Point.some x y h + T'.1).xRep := by
      rw [h_step_hyp_50318, h_step_hyp_50318, Affine.Point.xRep_some, Affine.Point.xRep_some, hT]
    rcases Affine.Point.xRep_eq_xRep_iff.mp hx2 with h1 | h1
    · exact Subtype.ext (add_left_cancel h1)
    · exfalso
      apply h2
      have h0 : Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) = 0 := by
        rw [h1]; exact neg_add_cancel _
      have h3 : Affine.Point.some x y h + Affine.Point.some x y h = -(T.1 + T'.1) :=
        eq_neg_of_add_eq_zero_left (by
          calc _ = Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) := by abel
            _ = 0 := h0)
      rw [convex_measure_eq_lem_3516, ← combinatorics_graph_eq_lem_6112, h3, combinatorics_graph_eq_of_zmod_lem_50, combinatorics_graph_eq_lem_6112, T.2, T'.2, add_zero, neg_zero]
  have hmem : ∀ T, ξ T ∈ f.roots.toFinset := fun T =>
    Multiset.mem_toFinset.mpr ((mem_roots core_arithmetic_eq_zero_lem_46).mpr (witt_subspace_prop_of_mvpoly_poly_lem_138 T))
  have hfin : Nat.card {T // primeZmodDef_34 E φ s 1 0 T = 0} ≤ f.natDegree :=
    calc Nat.card {T // primeZmodDef_34 E φ s 1 0 T = 0} ≤ Nat.card f.roots.toFinset :=
          Nat.card_le_card_of_injective (fun T => ⟨ξ T, hmem T⟩)
            (fun T T' hT => hinj (congrArg Subtype.val hT))
      _ = f.roots.toFinset.card := Nat.card_eq_finsetCard _
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := card_roots' f
  have IsPolyCoeffNatDegLePred6 : f.natDegree ≤ max N.natDegree D.natDegree :=
    (natDegree_sub_le _ _).trans (max_le_max natDegree_map_le
      ((natDegree_C_mul_le _ _).trans natDegree_map_le))
  omega

section h_step_hyp_58564

variable {G : Type} [AddCommGroup G] {f : G → ℤ}

private lemma convex_measure_eq_zero_lem_1000 (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : f 0 = 0 := by
  have := hf 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma matrix_linear_prop_lem_1870 (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : G) :
    f (-x) = f x := by
  have := hf 0 x
  simp only [zero_add, zero_sub] at this
  rw [convex_measure_eq_zero_lem_1000 hf] at this
  linarith

private lemma combinatorics_graph_eq_lem_5884 (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y)
    (x x' y : G) : f (x + x' + y) - f (x + x' - y) =
      (f (x + y) - f (x - y)) + (f (x' + y) - f (x' - y)) := by
  have j : ∀ a b : G, (f (a + b + y) - f (a + b - y)) + (f (a - b + y) - f (a - b - y)) =
      2 * (f (a + y) - f (a - y)) := by
    intro a b
    have h1 := hf (a + y) b
    have h2 := hf (a - y) b
    rw [show a + y + b = a + b + y by abel, show a + y - b = a - b + y by abel] at h1
    rw [show a - y + b = a + b - y by abel, show a - y - b = a - b - y by abel] at h2
    linarith
  have h1 := j x x'
  have h2 := j x' x
  have h3 : f (-(x - x') + y) - f (-(x - x') - y) = -(f (x - x' + y) - f (x - x' - y)) := by
    rw [show -(x - x') + y = -(x - x' - y) by abel, show -(x - x') - y = -(x - x' + y) by abel,
      matrix_linear_prop_lem_1870 hf, matrix_linear_prop_lem_1870 hf]
    ring
  rw [show x' - x = -(x - x') by abel, show x' + x = x + x' by abel] at h2
  linarith

private def matrixDef_20 (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : G) :
    G →+ ℤ :=
  AddMonoidHom.mk' (fun x => f (x + y) - f (x - y)) (fun x x' => combinatorics_graph_eq_lem_5884 hf x x' y)

private lemma combinatorics_graph_eq_lem_1776 {F : ℤ × ℤ × ℤ → ℤ}
    (hf : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y) (i j l : ℤ) :
    4 * F (i, j, l) = 4 * i ^ 2 * F (1, 0, 0) + 4 * j ^ 2 * F (0, 1, 0) + 4 * l ^ 2 * F (0, 0, 1) +
      2 * i * j * (F (1, 1, 0) - F (1, -1, 0)) + 2 * i * l * (F (1, 0, 1) - F (1, 0, -1)) +
      2 * j * l * (F (0, 1, 1) - F (0, 1, -1)) := by
  set e₁ : ℤ × ℤ × ℤ := (1, 0, 0)
  set e₂ : ℤ × ℤ × ℤ := (0, 1, 0)
  set e₃ : ℤ × ℤ × ℤ := (0, 0, 1)
  set v : ℤ × ℤ × ℤ := (i, j, l)
  have core_arithmetic_eq_lem_15176 : v = i • e₁ + j • e₂ + l • e₃ := by simp [v, e₁, e₂, e₃]
  have val : ∀ x y, matrixDef_20 hf y x = F (x + y) - F (x - y) := fun _ _ => rfl
  have lin : ∀ y, matrixDef_20 hf y v =
      i * matrixDef_20 hf y e₁ + j * matrixDef_20 hf y e₂ + l * matrixDef_20 hf y e₃ := by
    intro y
    rw [core_arithmetic_eq_lem_15176, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    simp
  have sym : ∀ x y, matrixDef_20 hf y x = matrixDef_20 hf x y := by
    intro x y
    rw [val, val, show y - x = -(x - y) by abel, matrix_linear_prop_lem_1870 hf, add_comm]
  have matrix_eq_lem_1490 : ∀ x, matrixDef_20 hf x x = 4 * F x := by
    intro x
    have := hf x x
    rw [val, sub_self, convex_measure_eq_zero_lem_1000 hf]
    rw [sub_self, convex_measure_eq_zero_lem_1000 hf] at this
    linarith
  have n₁ : F (-1, 1, 0) = F (1, -1, 0) := by rw [← matrix_linear_prop_lem_1870 hf (1, -1, 0)]; simp
  have n₂ : F (-1, 0, 1) = F (1, 0, -1) := by rw [← matrix_linear_prop_lem_1870 hf (1, 0, -1)]; simp
  have n₃ : F (0, -1, 1) = F (0, 1, -1) := by rw [← matrix_linear_prop_lem_1870 hf (0, 1, -1)]; simp
  have val_fld_5336 : matrixDef_20 hf e₁ e₂ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂, n₁]
  have h_step_hyp_48510 : matrixDef_20 hf e₂ e₁ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂]
  have artin_galois_exists_lem_954 : matrixDef_20 hf e₁ e₃ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃, n₂]
  have h_step_hyp_31842 : matrixDef_20 hf e₃ e₁ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃]
  have val_fld_3040 : matrixDef_20 hf e₂ e₃ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃, n₃]
  have h_eq_hyp_8720 : matrixDef_20 hf e₃ e₂ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃]
  rw [← matrix_eq_lem_1490 v, lin v, sym e₁ v, sym e₂ v, sym e₃ v, lin e₁, lin e₂, lin e₃, matrix_eq_lem_1490, matrix_eq_lem_1490, matrix_eq_lem_1490, val_fld_5336, h_step_hyp_48510, artin_galois_exists_lem_954, h_step_hyp_31842, val_fld_3040, h_eq_hyp_8720]
  ring

end h_step_hyp_58564


private lemma combinatorics_graph_eq_of_zmod_lem_18 (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    primeZmodDef_34 E φ (i + i') (j + j') (l + l') Q =
      primeZmodDef_34 E φ i j l Q + primeZmodDef_34 E φ i' j' l' Q := by
  simp only [primeZmodDef_34, add_smul]
  abel

private lemma combinatorics_graph_eq_of_zmod_lem_42 (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    primeZmodDef_34 E φ (i - i') (j - j') (l - l') Q =
      primeZmodDef_34 E φ i j l Q - primeZmodDef_34 E φ i' j' l' Q := by
  simp only [primeZmodDef_34, sub_smul]
  abel

private lemma matrix_linear_mem_lem_68 (φ : K →ₐ[ZMod p] K) (i j : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := E) φ (primeZmodDef_34 E φ i j 0 Q) =
      primeZmodDef_34 E φ 0 i j Q := by
  simp only [primeZmodDef_34, map_add, map_zsmul, zero_smul, add_zero, zero_add]

private lemma combinatorics_graph_eq_of_zmod_lem_58 (φ : K →ₐ[ZMod p] K) (Q : (E.baseChange K).toAffine.Point) :
    primeZmodDef_34 E φ (-1) 1 0 (primeZmodDef_34 E φ 1 1 0 Q) =
      primeZmodDef_34 E φ (-1) 0 1 Q := by
  simp only [primeZmodDef_34, map_add, zero_smul, add_zero, one_smul, neg_smul, smul_add]
  abel

private lemma combinatorics_graph_exists_lem_396 [IsAlgClosed K] (hE : E.Δ ≠ 0) (x : K) :
    ∃ y, (E.baseChange K).toAffine.Nonsingular x y := by
  set b := algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃
  set c := x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆
  have IsPolyCoeffNatDegLePred6 : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X]).degree
      = 2 := by compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X])
    (by rw [IsPolyCoeffNatDegLePred6]; norm_num)
  refine ⟨y, (Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp ?_⟩
  · simpa [baseChange, map_Δ] using hE
  · rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, b, c] at hy
    change y ^ 2 + algebraMap (ZMod p) K E.a₁ * x * y + algebraMap (ZMod p) K E.a₃ * y =
      x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆
    linear_combination hy

theorem combinatorics_graph_eq_lem_6294 : IsAbelianHeightsEqPred294 := by
  intro h_eq_hyp_7458 h_mem_hyp_3828 h_step_hyp_61504 hKC W p _ hp
  set E := W.map (Int.castRingHom (ZMod p)) with h_step_hyp_46612
  have hE : E.Δ ≠ 0 := by rw [h_step_hyp_46612, map_Δ]; simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hp
  choose Nf CoreArithmeticNs2824 h_eq_hyp_3928 using h_step_hyp_61504 p E hE
  obtain ⟨mvpoly_poly_det_exists_lem_2, h_diff_on_diff_hyp_6⟩ : ∃ mvpoly_poly_det_exists_lem_2 : ℤ → ℤ → ℤ → ℕ, ∀ i j l,
      mvpoly_poly_det_exists_lem_2 i j l = max (Nf i j l).natDegree (CoreArithmeticNs2824 i j l).natDegree := ⟨_, fun _ _ _ => rfl⟩
  set a := cardZmodDef W p with ha
  let K₀ := AlgebraicClosure (RatFunc (ZMod p))
  let φ₀ : K₀ →ₐ[ZMod p] K₀ := FiniteField.frobeniusAlgHom (ZMod p) K₀
  have hφ₀ : ∀ z, φ₀ z = z ^ p := fun z => by simp [φ₀, ZMod.card]
  set h_poly_hyp_58 : K₀ := algebraMap (RatFunc (ZMod p)) K₀ RatFunc.X
  have h_step_hyp_19986 : Transcendental (ZMod p) h_poly_hyp_58 :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) K₀).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨y₀, hy₀⟩ := combinatorics_graph_exists_lem_396 hE h_poly_hyp_58
  set P₀ := Affine.Point.some h_poly_hyp_58 y₀ hy₀
  have rat : ∀ i j l,
      IsPolyPropPred10 h_poly_hyp_58 (primeZmodDef_34 E φ₀ i j l P₀) (Nf i j l) (CoreArithmeticNs2824 i j l) :=
    fun i j l => h_eq_hyp_3928 i j l K₀ φ₀ hφ₀ h_poly_hyp_58 y₀ hy₀ h_step_hyp_19986
  have hz : ∀ i j l, primeZmodDef_34 E φ₀ i j l P₀ = 0 → mvpoly_poly_det_exists_lem_2 i j l = 0 := by
    intro i j l h0
    have := nat_deg_eq_of_poly_lem_2 h_mem_hyp_3828 h_step_hyp_19986 (rat i j l) (by rw [h0]; exact coprime_exists_lem_16 h_poly_hyp_58)
    rw [h_diff_on_diff_hyp_6, this]
    simp
  have h_le_hyp_11280 : mvpoly_poly_det_exists_lem_2 1 0 0 = 1 := by
    have h1 : primeZmodDef_34 E φ₀ 1 0 0 P₀ = P₀ := by simp [primeZmodDef_34]
    have h2 : IsPolyPropPred10 h_poly_hyp_58 P₀ Polynomial.X 1 := ⟨isCoprime_one_right, by simp [P₀]⟩
    rw [h_diff_on_diff_hyp_6, nat_deg_eq_of_poly_lem_2 h_mem_hyp_3828 h_step_hyp_19986 (rat 1 0 0) (h1 ▸ h2)]
    simp
  have h_coeff_sum_eq_hyp_2 : ∀ i j : ℤ, mvpoly_poly_det_exists_lem_2 0 i j = p * mvpoly_poly_det_exists_lem_2 i j 0 := by
    intro i j
    have h2 := rat 0 i j
    rw [← matrix_linear_mem_lem_68] at h2
    have h1 := rat i j 0
    by_cases hq : primeZmodDef_34 E φ₀ i j 0 P₀ = 0
    · rw [hq, map_zero] at h2
      rw [hz i j 0 hq, h_diff_on_diff_hyp_6, nat_deg_eq_of_poly_lem_2 h_mem_hyp_3828 h_step_hyp_19986 h2 (coprime_exists_lem_16 h_poly_hyp_58)]
      simp
    obtain ⟨x, y, h, hxy⟩ := abelian_heights_exists_lem_130 hq
    rw [hxy, Affine.Point.map_some] at h2
    rw [hxy] at h1
    have := h_mem_hyp_3828 (ZMod p) K₀ h_poly_hyp_58 x (x ^ p) 1 (Nf i j 0) (CoreArithmeticNs2824 i j 0) (Polynomial.X ^ p) 1
      (Nf 0 i j) (CoreArithmeticNs2824 0 i j) h_step_hyp_19986 h1.1 isCoprime_one_right h2.1 (Or.inr one_ne_zero)
      (by simpa using h1.2) (by simp) (by simpa [hφ₀] using h2.2)
    rw [h_diff_on_diff_hyp_6, h_diff_on_diff_hyp_6, this]
    simp
  have h_step_hyp_13770 : ∀ i j l i' j' l' : ℤ,
      mvpoly_poly_det_exists_lem_2 (i + i') (j + j') (l + l') + mvpoly_poly_det_exists_lem_2 (i - i') (j - j') (l - l') =
        2 * mvpoly_poly_det_exists_lem_2 i j l + 2 * mvpoly_poly_det_exists_lem_2 i' j' l' := by
    intro i j l i' j' l'
    have h1 := rat (i + i') (j + j') (l + l')
    have h2 := rat (i - i') (j - j') (l - l')
    rw [combinatorics_graph_eq_of_zmod_lem_18] at h1
    rw [combinatorics_graph_eq_of_zmod_lem_42] at h2
    have := h_eq_hyp_7458 (ZMod p) K₀ E hE h_poly_hyp_58 h_step_hyp_19986 _ _
      ![Nf i j l, Nf i' j' l', Nf (i + i') (j + j') (l + l'), Nf (i - i') (j - j') (l - l')]
      ![CoreArithmeticNs2824 i j l, CoreArithmeticNs2824 i' j' l', CoreArithmeticNs2824 (i + i') (j + j') (l + l'), CoreArithmeticNs2824 (i - i') (j - j') (l - l')]
      (rat i j l) (rat i' j' l') h1 h2
    simp only [h_diff_on_diff_hyp_6]
    simpa using this
  obtain ⟨F, hF⟩ : ∃ F : ℤ × ℤ × ℤ → ℤ, ∀ i j l, F (i, j, l) = mvpoly_poly_det_exists_lem_2 i j l :=
    ⟨fun v => mvpoly_poly_det_exists_lem_2 v.1 v.2.1 v.2.2, fun _ _ _ => rfl⟩
  have coreArithmeticDef_1500 : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y := by
    rintro ⟨i, j, l⟩ ⟨i', j', l'⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, hF]
    exact_mod_cast h_step_hyp_13770 i j l i' j' l'
  have hneg : ∀ i j l, F (-i, -j, -l) = F (i, j, l) := fun i j l => matrix_linear_prop_lem_1870 coreArithmeticDef_1500 (i, j, l)
  have hnn : ∀ i j l, 0 ≤ F (i, j, l) := fun i j l => by rw [hF]; positivity
  have h_step_hyp_3714 : F (1, 0, 0) = 1 := by rw [hF, h_le_hyp_11280]; rfl
  have h_step_hyp_18800 : F (0, 1, 0) = p := by rw [hF, h_coeff_sum_eq_hyp_2, h_le_hyp_11280]; simp
  have h_step_hyp_55916 : F (0, 0, 1) = p ^ 2 := by rw [hF, h_coeff_sum_eq_hyp_2, h_coeff_sum_eq_hyp_2, h_le_hyp_11280]; push_cast; ring
  have h_step_hyp_11006 : F (0, 1, 1) = p * F (1, 1, 0) := by rw [hF, hF, h_coeff_sum_eq_hyp_2]; push_cast; ring
  have h_step_hyp_10102 : F (0, 1, -1) = p * F (1, -1, 0) := by rw [hF, hF, h_coeff_sum_eq_hyp_2]; push_cast; ring
  have h_step_hyp_56078 : F (1, 1, 0) + F (1, -1, 0) = 2 + 2 * p := by
    have := coreArithmeticDef_1500 (1, 0, 0) (0, 1, 0)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [h_step_hyp_3714, h_step_hyp_18800] at this
    linarith
  have h_step_hyp_45070 : F (1, 0, 1) + F (1, 0, -1) = 2 + 2 * p ^ 2 := by
    have := coreArithmeticDef_1500 (1, 0, 0) (0, 0, 1)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [h_step_hyp_3714, h_step_hyp_55916] at this
    linarith
  set s := F (1, 1, 0) - 1 - p with hs
  have det_eq_lem_132 : s ^ 2 ≤ 4 * p := by
    have := combinatorics_graph_eq_lem_1776 coreArithmeticDef_1500 (-s) 2 0
    have h0 := hnn (-s) 2 0
    rw [h_step_hyp_3714, h_step_hyp_18800, h_step_hyp_55916] at this
    have hd : F (1, 1, 0) - F (1, -1, 0) = 2 * s := by linarith
    rw [hd] at this
    nlinarith
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_lt_hyp_2276 : 0 < F (1, 1, 0) := by nlinarith
  have h_lt_hyp_114 : 0 < F (1, -1, 0) := by nlinarith
  have h_card_hyp_132 : ∀ σ : ℤˣ, 0 < F (σ, 1, 0) → (p : ℤ) + 1 + σ * a ≤ F (σ, 1, 0) := by
    intro σ hσ
    rw [hF] at hσ ⊢
    have hσ' : 0 < mvpoly_poly_det_exists_lem_2 σ 1 0 := by exact_mod_cast hσ
    obtain ⟨η, h_step_hyp_5530, hη, hQ, h_step_hyp_27462⟩ :=
      combinatorics_graph_exists_of_poly_nat_deg_lem h_mem_hyp_3828 h_step_hyp_19986 (rat σ 1 0) (h_diff_on_diff_hyp_6 σ 1 0 ▸ hσ')
    have coeff_ne_zero_of_val_lem : primeZmodDef_34 E φ₀ σ 1 0 P₀ ≠ 0 := fun h0 => by
      have := hz _ _ _ h0; omega
    have h2 : primeZmodDef_34 E φ₀ (2 * σ) 2 0 P₀ ≠ 0 := by
      intro h0
      have h4 := hz _ _ _ h0
      have := h_step_hyp_13770 σ 1 0 σ 1 0
      simp only [sub_self] at this
      have h_step_hyp_21172 : mvpoly_poly_det_exists_lem_2 0 0 0 = 0 := by have := h_step_hyp_13770 0 0 0 0 0 0; simp at this; omega
      rw [h_step_hyp_21172, show (σ : ℤ) + σ = 2 * σ by ring, show (1 : ℤ) + 1 = 2 by norm_num,
        show (0 : ℤ) + 0 = 0 by norm_num, h4] at this
      omega
    have hle := combinatorics_graph_prop_of_poly_zmod_lem φ₀ hφ₀ σ (Nf σ 1 0) (CoreArithmeticNs2824 σ 1 0)
      (fun x y h hx => h_eq_hyp_3928 σ 1 0 K₀ φ₀ hφ₀ x y h hx) hy₀ h_step_hyp_19986
      (by rw [hQ]; simpa using h_step_hyp_27462) coeff_ne_zero_of_val_lem h2
    rw [← h_diff_on_diff_hyp_6] at hle
    have hk := hKC W p hp K₀ φ₀ hφ₀ σ
    have : ((Nat.card {T // primeZmodDef_34 E φ₀ σ 1 0 T = 0} : ℕ) : ℤ) ≤
        mvpoly_poly_det_exists_lem_2 σ 1 0 := by
      exact_mod_cast hle
    rw [← h_step_hyp_46612] at hk
    linarith
  have c1 := h_card_hyp_132 1 (by simpa using h_lt_hyp_2276)
  have c2 := h_card_hyp_132 (-1) (by
    have := hneg 1 (-1) 0
    simp at this
    simpa [this] using h_lt_hyp_114)
  have hmid : F (-1, 1, 0) = F (1, -1, 0) := by have := hneg 1 (-1) 0; simpa using this
  simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at c1 c2
  rw [hmid] at c2
  have convex_measure_prop_lem_1812 : a = s := by linarith
  have hcomp : F (-1, 0, 1) = F (-1, 1, 0) * F (1, 1, 0) := by
    rw [hF, hF, hF]
    have hpos : 0 < mvpoly_poly_det_exists_lem_2 1 1 0 := by have h' := h_lt_hyp_2276; rw [hF] at h'; exact_mod_cast h'
    obtain ⟨η, h_step_hyp_5530, hη, hQ, h_step_hyp_27462⟩ :=
      combinatorics_graph_exists_of_poly_nat_deg_lem h_mem_hyp_3828 h_step_hyp_19986 (rat 1 1 0) (h_diff_on_diff_hyp_6 1 1 0 ▸ hpos)
    have hr := h_eq_hyp_3928 (-1) 1 0 K₀ φ₀ hφ₀ η h_step_hyp_5530 hη h_step_hyp_27462
    rw [← hQ, combinatorics_graph_eq_of_zmod_lem_58] at hr
    have h1 := rat 1 1 0
    rw [hQ] at h1
    have := h_mem_hyp_3828 (ZMod p) K₀ h_poly_hyp_58 η _ _ (Nf 1 1 0) (CoreArithmeticNs2824 1 1 0) (Nf (-1) 1 0) (CoreArithmeticNs2824 (-1) 1 0)
      (Nf (-1) 0 1) (CoreArithmeticNs2824 (-1) 0 1) h_step_hyp_19986 h1.1 hr.1 (rat (-1) 0 1).1 (combinatorics_graph_ne_zero_lem_84 _)
      (by simpa using h1.2) hr.2 (rat (-1) 0 1).2
    rw [h_diff_on_diff_hyp_6, h_diff_on_diff_hyp_6, h_diff_on_diff_hyp_6, this]
    push_cast
    ring
  have h_step_hyp_61038 : F (1, 0, -1) = F (-1, 0, 1) := by have := hneg 1 0 (-1); simpa using this.symm
  have h_card_le_hyp_212 := combinatorics_graph_eq_lem_1776 coreArithmeticDef_1500 p (-a) 1
  rw [h_step_hyp_3714, h_step_hyp_18800, h_step_hyp_55916, h_step_hyp_11006, h_step_hyp_10102] at h_card_le_hyp_212
  have witt_subspace_eq_zero_lem_174 : F (p, -a, 1) = 0 := by
    rw [hmid] at hcomp
    have h_step_hyp_22882 : F (1, 1, 0) = 1 + a + p := by rw [convex_measure_prop_lem_1812]; linarith
    have h_step_hyp_2180 : F (1, -1, 0) = 1 - a + p := by linarith
    rw [h_step_hyp_22882, h_step_hyp_2180] at h_card_le_hyp_212 hcomp
    have h_eq_hyp_5946 : F (1, 0, 1) = 2 + 2 * p ^ 2 - (1 - a + p) * (1 + a + p) := by
      rw [← hcomp, ← h_step_hyp_61038]; linarith
    rw [h_eq_hyp_5946, h_step_hyp_61038, hcomp] at h_card_le_hyp_212
    nlinarith
  have core_arithmetic_exists_lem_828 : max (Nf p (-a) 1).natDegree (CoreArithmeticNs2824 p (-a) 1).natDegree = 0 := by
    rw [← h_diff_on_diff_hyp_6]
    have := hF p (-a) 1
    rw [witt_subspace_eq_zero_lem_174] at this
    exact_mod_cast this.symm
  refine ⟨by rw [convex_measure_prop_lem_1812]; exact det_eq_lem_132, ?_⟩
  intro K _ _ φ hφ x y h hx
  have hr := h_eq_hyp_3928 p (-a) 1 K φ hφ x y h hx
  have hN : (Nf p (-a) 1).natDegree = 0 := by omega
  have hD : (CoreArithmeticNs2824 p (-a) 1).natDegree = 0 := by omega
  obtain ⟨hcop, heq⟩ := hr
  rw [Polynomial.eq_C_of_natDegree_eq_zero hN, Polynomial.eq_C_of_natDegree_eq_zero hD] at heq hcop
  simp only [Polynomial.aeval_C] at heq
  set Q := primeZmodDef_34 E φ p (-a) 1 (Affine.Point.some x y h)
  by_cases hQ : Q = 0
  · rw [hQ]
    simpa using isAlgebraic_one
  obtain ⟨x', y', h', hxy⟩ := abelian_heights_exists_lem_130 hQ
  rw [hxy] at heq ⊢
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at heq ⊢
  by_cases he : (CoreArithmeticNs2824 p (-a) 1).coeff 0 = 0
  · rw [he] at hcop heq
    simp only [map_zero, mul_zero] at heq
    rw [eq_comm, map_eq_zero_iff _ (algebraMap (ZMod p) K).injective] at heq
    rw [heq] at hcop
    simp only [map_zero] at hcop
    exact (not_isUnit_zero (isCoprime_zero_left.mp hcop)).elim
  · have : x' = algebraMap (ZMod p) K ((Nf p (-a) 1).coeff 0 / (CoreArithmeticNs2824 p (-a) 1).coeff 0) := by
      have hne' : algebraMap (ZMod p) K ((CoreArithmeticNs2824 p (-a) 1).coeff 0) ≠ 0 :=
        (_root_.map_ne_zero _).mpr he
      rw [map_div₀, ← heq, mul_div_assoc, div_self hne', mul_one]
    rw [this]
    exact isAlgebraic_algebraMap _

end Corollaries
