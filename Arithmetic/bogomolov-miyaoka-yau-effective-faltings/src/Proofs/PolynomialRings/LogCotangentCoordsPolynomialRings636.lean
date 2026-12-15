module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsCoordsNs
variable {k : Type} [Field k] {t : ℕ}

def polynomialRingsDef_636 (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).succ

def IsPolynomialRingsExistsPred260 (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).succ

theorem abs_exists_lem_192 (l : Fin (t + t + 1)) : l = 0 ∨ (∃ i, l = polynomialRingsDef_636 i) ∨ ∃ i, l = IsPolynomialRingsExistsPred260 i := by
  induction l using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.addCases with
    | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem polynomial_rings_ne_zero_lem_452 (i : Fin t) : polynomialRingsDef_636 i ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem polynomial_rings_ne_zero_lem_34 (i : Fin t) : IsPolynomialRingsExistsPred260 i ≠ 0 := Fin.succ_ne_zero _

theorem polynomial_rings_eq_lem_6752 {α : Type} {f g : Fin (t + t + 1) → α} (h0 : f 0 = g 0) (hu : ∀ i, f (polynomialRingsDef_636 i) = g (polynomialRingsDef_636 i))
    (core_arithmetic_eq_lem_15176 : ∀ i, f (IsPolynomialRingsExistsPred260 i) = g (IsPolynomialRingsExistsPred260 i)) : f = g := by
  funext l
  rcases abs_exists_lem_192 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h0, hu i, core_arithmetic_eq_lem_15176 i]

def combinatorics_graph_eq_of_finrank_lem {L : Type} [Field L] (w : Fin t → Lˣ) : Fin (t + t + 1) → L :=
  Fin.cons 1 (Fin.append (fun i => (w i : L)) fun i => ((w i)⁻¹ : Lˣ))

section coords
variable {L : Type} [Field L] (w : Fin t → Lˣ)
@[simp] theorem polynomial_rings_eq_zero_lem_320 : combinatorics_graph_eq_of_finrank_lem w 0 = 1 := rfl
@[simp] theorem polynomial_rings_eq_lem_1220 (i : Fin t) : combinatorics_graph_eq_of_finrank_lem w (polynomialRingsDef_636 i) = w i := by
  simp [combinatorics_graph_eq_of_finrank_lem, polynomialRingsDef_636]
@[simp] theorem polynomial_rings_eq_lem_5932 (i : Fin t) : combinatorics_graph_eq_of_finrank_lem w (IsPolynomialRingsExistsPred260 i) = ((w i : L))⁻¹ := by
  simp only [combinatorics_graph_eq_of_finrank_lem, IsPolynomialRingsExistsPred260, Fin.cons_succ, Fin.append_right, Units.val_inv_eq_inv_val]
end coords

def swap : Fin (t + t + 1) → Fin (t + t + 1) :=
  Fin.cons (0 : Fin (t + t + 1)) (Fin.append (fun i => IsPolynomialRingsExistsPred260 i) fun i => polynomialRingsDef_636 i : Fin (t + t) → Fin (t + t + 1))

@[simp] theorem polynomial_rings_eq_zero_lem_308 : swap (0 : Fin (t + t + 1)) = 0 := rfl
@[simp] theorem polynomial_rings_eq_lem_778 (i : Fin t) : swap (polynomialRingsDef_636 i) = IsPolynomialRingsExistsPred260 i := by simp [swap, polynomialRingsDef_636]
@[simp] theorem mvpoly_poly_eq_lem_1172 (i : Fin t) : swap (IsPolynomialRingsExistsPred260 i) = polynomialRingsDef_636 i := by
  simp only [swap, IsPolynomialRingsExistsPred260, Fin.cons_succ, Fin.append_right]

variable (k t)

def equations : Fin t → MvPolynomial (Fin (t + t + 1)) k :=
  fun i => X (polynomialRingsDef_636 i) * X (IsPolynomialRingsExistsPred260 i) - X 0 ^ 2

theorem polynomial_rings_eq_lem_1648 : Homogeneous2 (equations k t) := fun _ =>
  ⟨2, ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)⟩

def IsPolynomialRingsIffPred8 (b : Fin (t + t + 1)) : Finset (Fin (t + t + 1)) := if b = 0 then ∅ else Finset.univ

def coeff (a : Fin t) (b l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1)) k :=
  if l = polynomialRingsDef_636 a then (if b = 0 then X (IsPolynomialRingsExistsPred260 a) else X b) else if l = 0 then -X b else 0

variable {k t}

theorem polynomial_rings_iff_lem_220 {b : Fin (t + t + 1)} : IsPolynomialRingsIffPred8 t b = ∅ ↔ b = 0 := by
  unfold IsPolynomialRingsIffPred8
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => absurd h' Finset.univ_nonempty.ne_empty, fun h' => absurd h' h⟩

theorem polynomial_rings_iff_lem_354 {L : Type} [Field L] {x : Fin (t + t + 1) → L} : Interior (IsPolynomialRingsIffPred8 t) x ↔ x 0 ≠ 0 := by
  refine ⟨fun ⟨o, ho, h⟩ => ?_, fun h => ⟨0, polynomial_rings_iff_lem_220.2 rfl, h⟩⟩
  rwa [polynomial_rings_iff_lem_220.1 ho] at h

section values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (t + t + 1) → L}

theorem polynomial_rings_eq_lem_5082 (i : Fin t) :
    aeval x (equations k t i) = x (polynomialRingsDef_636 i) * x (IsPolynomialRingsExistsPred260 i) - x 0 ^ 2 := by
  simp [equations]

theorem polynomial_rings_ne_zero_lem_494 (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (l : Fin (t + t + 1)) : x l ≠ 0 := by
  rcases abs_exists_lem_192 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h0
  · intro h
    have := hx i
    rw [polynomial_rings_eq_lem_5082, h, zero_mul, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    have := hx i
    rw [polynomial_rings_eq_lem_5082, h, mul_zero, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem coeff_eq_lem_542 (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (a : Fin t) (b : Fin (t + t + 1))
    (hb : x b ≠ 0) (y : Fin (t + t + 1) → L) :
    logValue 1 (coeff k t a b) (IsPolynomialRingsIffPred8 t b) b x y = y (polynomialRingsDef_636 a) / x (polynomialRingsDef_636 a) - y 0 / x 0 := by
  have hu := polynomial_rings_ne_zero_lem_494 hx h0 (polynomialRingsDef_636 a)
  have he := hx a
  rw [polynomial_rings_eq_lem_5082] at he
  have hu0 : (0 : Fin (t + t + 1)) ≠ polynomialRingsDef_636 a := (polynomial_rings_ne_zero_lem_452 a).symm
  unfold logValue
  rw [Fintype.sum_eq_add (polynomialRingsDef_636 a) 0 (polynomial_rings_ne_zero_lem_452 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · subst polynomial_rings_eq_lem_496
    simp only [coeff, if_true, IsPolynomialRingsIffPred8, Finset.notMem_empty, if_false, hu0, aeval_X, map_neg]
    have core_arithmetic_eq_lem_15176 : x (IsPolynomialRingsExistsPred260 a) = x 0 ^ 2 / x (polynomialRingsDef_636 a) := by
      rw [eq_div_iff hu]
      linear_combination he
    rw [core_arithmetic_eq_lem_15176]
    field_simp
    ring
  · simp only [coeff, polynomial_rings_eq_lem_496, hu0, if_true, if_false, IsPolynomialRingsIffPred8, Finset.mem_univ, aeval_X, map_neg]
    field_simp
    ring

end values

variable (k t) in
abbrev forms : PolynomialRingsNs1216 (equations k t) where
  M := 1
  g := t
  c := coeff k t
  Λ := IsPolynomialRingsIffPred8 t
  homogeneous a b l := by
    unfold coeff
    split_ifs
    exacts [isHomogeneous_X k _, isHomogeneous_X k _, (isHomogeneous_X k _).neg, isHomogeneous_zero _ _ _]
  unit _ _ _ x hx hi _ _ l _ := polynomial_rings_ne_zero_lem_494 hx (polynomial_rings_iff_lem_354.1 hi) l
  polynomialRingsDef_106 _ _ _ x hx hi a b hb := by
    have h0 := polynomial_rings_iff_lem_354.1 hi
    rw [coeff_eq_lem_542 hx h0 a b hb, div_self (polynomial_rings_ne_zero_lem_494 hx h0 _), div_self h0, sub_self]
  glue _ _ _ x y hxy hi a b b' hb hb' := by
    have hx : ∀ i, aeval x (equations k t i) = 0 := fun i => (hxy.2 i).1
    have h0 := polynomial_rings_iff_lem_354.1 hi
    rw [coeff_eq_lem_542 hx h0 a b hb, coeff_eq_lem_542 hx h0 a b' hb']


section points
variable {L : Type} [Field L] [Algebra k L]

theorem polynomial_rings_exists_lem_276 (w : Fin t → Lˣ) (i : Fin t) : aeval (combinatorics_graph_eq_of_finrank_lem w) (equations k t i) = 0 := by
  simp [polynomial_rings_eq_lem_5082]

theorem polynomial_rings_eq_lem_168 {x : Fin (t + t + 1) → L} (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 = 1) :
    ∃ w : Fin t → Lˣ, x = combinatorics_graph_eq_of_finrank_lem w := by
  have coeff_ne_zero_of_val_lem := polynomial_rings_ne_zero_lem_494 hx (by rw [h0]; exact one_ne_zero)
  refine ⟨fun i => Units.mk0 _ (coeff_ne_zero_of_val_lem (polynomialRingsDef_636 i)), polynomial_rings_eq_lem_6752 (by simp [h0]) (fun i => by simp) fun i => ?_⟩
  have := hx i
  rw [polynomial_rings_eq_lem_5082, h0, one_pow, sub_eq_zero] at this
  rw [polynomial_rings_eq_lem_5932, Units.val_mk0]
  exact eq_inv_of_mul_eq_one_right this

theorem inj_iff_lem_36 : Function.Injective (combinatorics_graph_eq_of_finrank_lem (t := t) (L := L)) := fun w w' h =>
  funext fun i => Units.ext (by simpa using congrFun h (polynomialRingsDef_636 i))

theorem polynomial_rings_iff_lem_542 {o : Fin (t + t + 1)} {x : Fin (t + t + 1) → L} :
    (forms k t).IsAbelianHeightsEqZeroPred8 o x ↔ o = 0 ∧ x 0 = 1 ∧ ∀ i, aeval x (equations k t i) = 0 := by
  refine ⟨fun ⟨ho, h1, h2⟩ => ?_, ?_⟩
  · obtain rfl := polynomial_rings_iff_lem_220.1 ho
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨polynomial_rings_iff_lem_220.2 rfl, h1, h2⟩

variable (k) in
theorem polynomial_rings_eq_lem_5612 (w : Fin t → Lˣ) : ∃ P : (forms k t).CoreArithmeticNs62 L, P.ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem w) :=
  PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (polynomial_rings_eq_lem_1648 k t) (polynomial_rings_exists_lem_276 w) (polynomial_rings_iff_lem_354.2 (by simp))

variable (k) in
def toCoreArithmeticNs62 (w : Fin t → Lˣ) : (forms k t).CoreArithmeticNs62 L := (polynomial_rings_eq_lem_5612 k w).choose

variable (k) in
theorem polynomial_rings_eq_lem_4794 (w : Fin t → Lˣ) : (toCoreArithmeticNs62 k w).ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem w) := (polynomial_rings_eq_lem_5612 k w).choose_spec

theorem polynomial_rings_eq_lem_6848 {P : (forms k t).CoreArithmeticNs62 L} {w : Fin t → Lˣ} {x : Fin (t + t + 1) → L}
    (hw : P.ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem w)) (hx : P.ConvexMeasureNs74 x) (h0 : x 0 = 1) : x = combinatorics_graph_eq_of_finrank_lem w := by
  obtain ⟨c, -, rfl⟩ := hw.artin_galois_ne_zero_lem_280 hx
  have hc : c = 1 := by simpa using h0
  simp [hc]

variable (k) in
theorem bij_prop_lem_30 : Function.Bijective (toCoreArithmeticNs62 k (t := t) (L := L)) := by
  refine ⟨fun w w' h => ?_, fun P => ?_⟩
  · have h' : (toCoreArithmeticNs62 k w).ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem w') := by rw [h]; exact polynomial_rings_eq_lem_4794 k w'
    exact (inj_iff_lem_36 (polynomial_rings_eq_lem_6848 (polynomial_rings_eq_lem_4794                      k w) h' (by simp))).symm
  · obtain ⟨o, x, hx, hP⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 (polynomial_rings_eq_lem_1648 k t) P
    obtain ⟨rfl, h0, he⟩ := polynomial_rings_iff_lem_542.1 hx
    obtain ⟨w, rfl⟩ := polynomial_rings_eq_lem_168 he h0
    exact ⟨w, (polynomial_rings_eq_lem_4794 k w).ext hP⟩

variable (k L) in
def polynomialRingsDef_796 : (forms k t).CoreArithmeticNs62 L ≃ Additive (Fin t → Lˣ) :=
  (Equiv.ofBijective _ (bij_prop_lem_30 k)).symm.trans Additive.ofMul

theorem polynomial_rings_eq_lem_6606 (w : Fin t → Lˣ) : (polynomialRingsDef_796 k L).symm (.ofMul w) = toCoreArithmeticNs62 k w := rfl

theorem polynomial_rings_eq_lem_6872 (P : (forms k t).CoreArithmeticNs62 L) : P.ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem (Additive.toMul (polynomialRingsDef_796 k L P))) := by
  have h := polynomial_rings_eq_lem_4794 k (Additive.toMul (polynomialRingsDef_796 k L P))
  rwa [← polynomial_rings_eq_lem_6606, ofMul_toMul, Equiv.symm_apply_apply] at h

theorem polynomial_rings_iff_lem_274 {P : (forms k t).CoreArithmeticNs62 L} {w : Fin t → Lˣ} :
    polynomialRingsDef_796 k L P = .ofMul w ↔ P.ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using polynomial_rings_eq_lem_6872 P
  · rw [Equiv.apply_eq_iff_eq_symm_apply, polynomial_rings_eq_lem_6606]
    exact ((polynomial_rings_eq_lem_4794 k w).ext h).symm

variable (k L) in
def polynomialRingsDef_334 : AddCommGroup ((forms k t).CoreArithmeticNs62 L) := (polynomialRingsDef_796 k L).addCommGroup

theorem polynomial_rings_eq_lem_1926 (w w' : Fin t → Lˣ) : (fun l => combinatorics_graph_eq_of_finrank_lem w l * combinatorics_graph_eq_of_finrank_lem w' (swap l)) = combinatorics_graph_eq_of_finrank_lem (w / w') :=
  polynomial_rings_eq_lem_6752 (by simp) (fun i => by simp [div_eq_mul_inv]) fun i => by simp [div_eq_mul_inv, mul_comm]

theorem artin_galois_eq_lem_8130 (w : Fin t → Lˣ) (a : Fin t) (D : Derivation k L L) :
    (forms k t).value_2 a 0 (combinatorics_graph_eq_of_finrank_lem w) D = (w a : L)⁻¹ * D (w a) := by
  have hu0 : (0 : Fin (t + t + 1)) ≠ polynomialRingsDef_636 a := (polynomial_rings_ne_zero_lem_452 a).symm
  show ∑ l, aeval (combinatorics_graph_eq_of_finrank_lem w) (coeff k t a 0 l) * D (combinatorics_graph_eq_of_finrank_lem w l) = _
  rw [Fintype.sum_eq_add (polynomialRingsDef_636 a) 0 (polynomial_rings_ne_zero_lem_452 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  simp [coeff, hu0]

theorem matrix_linear_eq_lem_170 (D : Derivation k L L) {p q : L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q)⁻¹ * D (p / q) = p⁻¹ * D p - q⁻¹ * D q := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end points

variable (k t) in
def mvpolyPolyDef_936 (_ : Fin 1) (l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1) ⊕ Fin (t + t + 1)) k :=
  X (Sum.inl l) * X (Sum.inr (swap l))

variable (k t) in
def polynomialRingsDef_790 : (forms k t).PolynomialRingsNs1508 where
  group L _ _ := polynomialRingsDef_334 k L
  n := 1
  law := mvpolyPolyDef_936 k t
  complete L _ _ P Q x y hP hQ := by
    refine ⟨0, 0, ?_⟩
    simp only [mvpolyPolyDef_936, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, polynomial_rings_eq_zero_lem_308]
    exact mul_ne_zero (polynomial_rings_iff_lem_354.1 hP.polynomial_rings_eq_lem_40) (polynomial_rings_iff_lem_354.1 hQ.polynomial_rings_eq_lem_40)
  sound L _ _ P Q x y hP hQ j _ _ := by
    obtain ⟨c, hc, rfl⟩ := (polynomial_rings_eq_lem_6872 P).artin_galois_ne_zero_lem_280 hP
    obtain ⟨d, hd, rfl⟩ := (polynomial_rings_eq_lem_6872 Q).artin_galois_ne_zero_lem_280 hQ
    have h : (fun l => aeval (Sum.elim (c • combinatorics_graph_eq_of_finrank_lem (Additive.toMul (polynomialRingsDef_796 k L P)))
        (d • combinatorics_graph_eq_of_finrank_lem (Additive.toMul (polynomialRingsDef_796 k L Q)))) (mvpolyPolyDef_936 k t j l)) =
        (c * d) • combinatorics_graph_eq_of_finrank_lem (Additive.toMul (polynomialRingsDef_796 k L P) / Additive.toMul (polynomialRingsDef_796 k L Q)) := by
      rw [← polynomial_rings_eq_lem_1926]
      funext l
      simp only [mvpolyPolyDef_936, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (polynomial_rings_eq_lem_4794 k _).smul (mul_ne_zero hc hd)
  invariant L _ _ P Q x y z o o' h_step_hyp_44458 hP hQ hz hx hy deriv_card_coeff_prop_lem a D := by
    obtain ⟨rfl, hx0, -⟩ := polynomial_rings_iff_lem_542.1 hx
    obtain ⟨rfl, hy0, -⟩ := polynomial_rings_iff_lem_542.1 hy
    obtain ⟨rfl, h_step_hyp_21172, -⟩ := polynomial_rings_iff_lem_542.1 deriv_card_coeff_prop_lem
    have hR : ((polynomialRingsDef_334 k L).sub P Q).ConvexMeasureNs74
        (combinatorics_graph_eq_of_finrank_lem (Additive.toMul (polynomialRingsDef_796 k L P) / Additive.toMul (polynomialRingsDef_796 k L Q))) := polynomial_rings_eq_lem_4794 k _
    rw [polynomial_rings_eq_lem_6848 (polynomial_rings_eq_lem_6872 P) hP hx0, polynomial_rings_eq_lem_6848 (polynomial_rings_eq_lem_6872 Q) hQ hy0,
      polynomial_rings_eq_lem_6848 hR hz h_step_hyp_21172]
    rw [artin_galois_eq_lem_8130, artin_galois_eq_lem_8130, artin_galois_eq_lem_8130]
    simp only [Pi.div_apply, Units.val_div_eq_div_val]
    exact matrix_linear_eq_lem_170 D (Units.ne_zero _) (Units.ne_zero _)

theorem polynomial_rings_eq_lem_3850 : (forms k t).IsMvpolyPolySumExistsPred := by
  intro L _ _ o x hx D hD l
  obtain ⟨rfl, h0, he⟩ := polynomial_rings_iff_lem_542.1 hx
  obtain ⟨w, rfl⟩ := polynomial_rings_eq_lem_168 he h0
  have hu : ∀ i, D (w i : L) = 0 := fun i => by
    have h := hD i
    rw [artin_galois_eq_lem_8130] at h
    simpa using h
  rcases abs_exists_lem_192 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [hu]
  · simp [Derivation.leibniz_inv, hu]

theorem polynomial_rings_eq_lem_2044 : (forms k t).Closed2 := by
  intro L _ _ o x hx a D D'
  obtain ⟨rfl, h0, he⟩ := polynomial_rings_iff_lem_542.1 hx
  obtain ⟨w, rfl⟩ := polynomial_rings_eq_lem_168 he h0
  simp only [artin_galois_eq_lem_8130, Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

end PolynomialRingsCoordsNs

open PolynomialRingsCoordsNs in
theorem polynomial_rings_iff_lem_402 (k : Type) [Field k] (t : ℕ) :
    ∃ G : (forms k t).PolynomialRingsNs1508, (forms k t).IsMvpolyPolySumExistsPred ∧ (forms k t).Closed2 ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.CoreArithmeticNs62 L ≃+ Additive (Fin t → Lˣ),
        ∀ P w, e P = .ofMul w ↔ P.ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem w) := by
  refine ⟨polynomialRingsDef_790 k t, polynomial_rings_eq_lem_3850, polynomial_rings_eq_lem_2044, fun L _ _ => ⟨{ polynomialRingsDef_796 k L with map_add' := ?_ },
    fun P w => polynomial_rings_iff_lem_274⟩⟩
  intro P Q
  exact (polynomialRingsDef_796 k L).apply_symm_apply _

end Corollaries.LogCotangent
