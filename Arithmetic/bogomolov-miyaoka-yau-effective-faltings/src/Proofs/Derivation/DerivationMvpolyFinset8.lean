module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace DerivationMvpolyNs26
variable {k : Type} [Field k] {t : ℕ}

def auxDef_7169 (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).succ

def auxDef_7666 (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).succ

theorem aux_sym_3886 (l : Fin (t + t + 1)) : l = 0 ∨ (∃ i, l = auxDef_7169 i) ∨ ∃ i, l = auxDef_7666 i := by
  induction l using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.addCases with
    | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem aux_ne_zero_lem_1049 (i : Fin t) : auxDef_7169 i ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem aux_ne_zero_lem_86 (i : Fin t) : auxDef_7666 i ≠ 0 := Fin.succ_ne_zero _

theorem aux_eq_lem_15120 {α : Type} {f g : Fin (t + t + 1) → α} (h0 : f 0 = g 0) (hu : ∀ i, f (auxDef_7169 i) = g (auxDef_7169 i))
    (aux_sym_6589 : ∀ i, f (auxDef_7666 i) = g (auxDef_7666 i)) : f = g := by
  funext l
  rcases aux_sym_3886 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h0, hu i, aux_sym_6589 i]

def aux_sym_313 {L : Type} [Field L] (w : Fin t → Lˣ) : Fin (t + t + 1) → L :=
  Fin.cons 1 (Fin.append (fun i => (w i : L)) fun i => ((w i)⁻¹ : Lˣ))

section coords
variable {L : Type} [Field L] (w : Fin t → Lˣ)
@[simp] theorem aux_eq_lem_9670 : aux_sym_313 w 0 = 1 := rfl
@[simp] theorem aux_eq_lem_3031 (i : Fin t) : aux_sym_313 w (auxDef_7169 i) = w i := by
  simp [aux_sym_313, auxDef_7169]
@[simp] theorem aux_eq_lem_13162 (i : Fin t) : aux_sym_313 w (auxDef_7666 i) = ((w i : L))⁻¹ := by
  simp only [aux_sym_313, auxDef_7666, Fin.cons_succ, Fin.append_right, Units.val_inv_eq_inv_val]
end coords

def swap : Fin (t + t + 1) → Fin (t + t + 1) :=
  Fin.cons (0 : Fin (t + t + 1)) (Fin.append (fun i => auxDef_7666 i) fun i => auxDef_7169 i : Fin (t + t) → Fin (t + t + 1))

@[simp] theorem aux_eq_zero_lem_1240 : swap (0 : Fin (t + t + 1)) = 0 := rfl
@[simp] theorem aux_eq_lem_1941 (i : Fin t) : swap (auxDef_7169 i) = auxDef_7666 i := by simp [swap, auxDef_7169]
@[simp] theorem aux_eq_lem_7171 (i : Fin t) : swap (auxDef_7666 i) = auxDef_7169 i := by
  simp only [swap, auxDef_7666, Fin.cons_succ, Fin.append_right]

variable (k t)

def equations : Fin t → MvPolynomial (Fin (t + t + 1)) k :=
  fun i => X (auxDef_7169 i) * X (auxDef_7666 i) - X 0 ^ 2

theorem aux_lem_7697 : AuxNs70 (equations k t) := fun _ =>
  ⟨2, ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)⟩

def finsetDef_50 (b : Fin (t + t + 1)) : Finset (Fin (t + t + 1)) := if b = 0 then ∅ else Finset.univ

def coeff (a : Fin t) (b l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1)) k :=
  if l = auxDef_7169 a then (if b = 0 then X (auxDef_7666 a) else X b) else if l = 0 then -X b else 0

variable {k t}

theorem aux_iff_lem_831 {b : Fin (t + t + 1)} : finsetDef_50 t b = ∅ ↔ b = 0 := by
  unfold finsetDef_50
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => absurd h' Finset.univ_nonempty.ne_empty, fun h' => absurd h' h⟩

theorem aux_iff_lem_1385 {L : Type} [Field L] {x : Fin (t + t + 1) → L} : InteriorInternal (finsetDef_50 t) x ↔ x 0 ≠ 0 := by
  refine ⟨fun ⟨o, ho, h⟩ => ?_, fun h => ⟨0, aux_iff_lem_831.2 rfl, h⟩⟩
  rwa [aux_iff_lem_831.1 ho] at h

section values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (t + t + 1) → L}

theorem aeval_eq_lem_111 (i : Fin t) :
    aeval x (equations k t i) = x (auxDef_7169 i) * x (auxDef_7666 i) - x 0 ^ 2 := by
  simp [equations]

theorem aux_ne_zero_lem_1135 (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (l : Fin (t + t + 1)) : x l ≠ 0 := by
  rcases aux_sym_3886 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h0
  · intro h
    have := hx i
    rw [aeval_eq_lem_111, h, zero_mul, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    have := hx i
    rw [aeval_eq_lem_111, h, mul_zero, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem coeff_eq_of_aeval_lem (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (a : Fin t) (b : Fin (t + t + 1))
    (hb : x b ≠ 0) (y : Fin (t + t + 1) → L) :
    auxDef_5937 1 (coeff k t a b) (finsetDef_50 t b) b x y = y (auxDef_7169 a) / x (auxDef_7169 a) - y 0 / x 0 := by
  have hu := aux_ne_zero_lem_1135 hx h0 (auxDef_7169 a)
  have he := hx a
  rw [aeval_eq_lem_111] at he
  have hu0 : (0 : Fin (t + t + 1)) ≠ auxDef_7169 a := (aux_ne_zero_lem_1049 a).symm
  unfold auxDef_5937
  rw [Fintype.sum_eq_add (auxDef_7169 a) 0 (aux_ne_zero_lem_1049 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  by_cases aux_sym_989 : b = 0
  · subst aux_sym_989
    simp only [coeff, if_true, finsetDef_50, Finset.notMem_empty, if_false, hu0, aeval_X, map_neg]
    have aux_sym_6589 : x (auxDef_7666 a) = x 0 ^ 2 / x (auxDef_7169 a) := by
      rw [eq_div_iff hu]
      linear_combination he
    rw [aux_sym_6589]
    field_simp
    ring
  · simp only [coeff, aux_sym_989, hu0, if_true, if_false, finsetDef_50, Finset.mem_univ, aeval_X, map_neg]
    field_simp
    ring

end values

variable (k t) in
abbrev aux_sym_4531 : AuxNs3590 (equations k t) where
  M := 1
  g := t
  c := coeff k t
  Λ := finsetDef_50 t
  homogeneous a b l := by
    unfold coeff
    split_ifs
    exacts [isHomogeneous_X k _, isHomogeneous_X k _, (isHomogeneous_X k _).neg, isHomogeneous_zero _ _ _]
  unit _ _ _ x hx hi _ _ l _ := aux_ne_zero_lem_1135 hx (aux_iff_lem_1385.1 hi) l
  aux_sym_931 _ _ _ x hx hi a b hb := by
    have h0 := aux_iff_lem_1385.1 hi
    rw [coeff_eq_of_aeval_lem hx h0 a b hb, div_self (aux_ne_zero_lem_1135 hx h0 _), div_self h0, sub_self]
  glue _ _ _ x y hxy hi a b b' hb hb' := by
    have hx : ∀ i, aeval x (equations k t i) = 0 := fun i => (hxy.2 i).1
    have h0 := aux_iff_lem_1385.1 hi
    rw [coeff_eq_of_aeval_lem hx h0 a b hb, coeff_eq_of_aeval_lem hx h0 a b' hb']


section points
variable {L : Type} [Field L] [Algebra k L]

theorem aeval_eq_zero_lem_9 (w : Fin t → Lˣ) (i : Fin t) : aeval (aux_sym_313 w) (equations k t i) = 0 := by
  simp [aeval_eq_lem_111]

theorem eq_of_aeval_lem {x : Fin (t + t + 1) → L} (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 = 1) :
    ∃ w : Fin t → Lˣ, x = aux_sym_313 w := by
  have aux_sym_8036 := aux_ne_zero_lem_1135 hx (by rw [h0]; exact one_ne_zero)
  refine ⟨fun i => Units.mk0 _ (aux_sym_8036 (auxDef_7169 i)), aux_eq_lem_15120 (by simp [h0]) (fun i => by simp) fun i => ?_⟩
  have := hx i
  rw [aeval_eq_lem_111, h0, one_pow, sub_eq_zero] at this
  rw [aux_eq_lem_13162, Units.val_mk0]
  exact eq_inv_of_mul_eq_one_right this

theorem aux_injective_lem_359 : Function.Injective (aux_sym_313 (t := t) (L := L)) := fun w w' h =>
  funext fun i => Units.ext (by simpa using congrFun h (auxDef_7169 i))

theorem aeval_iff_lem_11 {o : Fin (t + t + 1)} {x : Fin (t + t + 1) → L} :
    (aux_sym_4531 k t).auxDef_5983 o x ↔ o = 0 ∧ x 0 = 1 ∧ ∀ i, aeval x (equations k t i) = 0 := by
  refine ⟨fun ⟨ho, h1, h2⟩ => ?_, ?_⟩
  · obtain rfl := aux_iff_lem_831.1 ho
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨aux_iff_lem_831.2 rfl, h1, h2⟩

variable (k) in
theorem aux_exists_lem_435 (w : Fin t → Lˣ) : ∃ P : (aux_sym_4531 k t).AuxStruct13 L, P.AuxNs346 (aux_sym_313 w) :=
  AuxNs3590.AuxStruct13.aux_sym_4080 (aux_lem_7697 k t) (aeval_eq_zero_lem_9 w) (aux_iff_lem_1385.2 (by simp))

variable (k) in
def toAuxStruct13 (w : Fin t → Lˣ) : (aux_sym_4531 k t).AuxStruct13 L := (aux_exists_lem_435 k w).choose

variable (k) in
theorem aux_lem_21678 (w : Fin t → Lˣ) : (toAuxStruct13 k w).AuxNs346 (aux_sym_313 w) := (aux_exists_lem_435 k w).choose_spec

theorem aux_eq_lem_15363 {P : (aux_sym_4531 k t).AuxStruct13 L} {w : Fin t → Lˣ} {x : Fin (t + t + 1) → L}
    (hw : P.AuxNs346 (aux_sym_313 w)) (hx : P.AuxNs346 x) (h0 : x 0 = 1) : x = aux_sym_313 w := by
  obtain ⟨c, -, rfl⟩ := hw.aux_lem_11091 hx
  have hc : c = 1 := by simpa using h0
  simp [hc]

variable (k) in
theorem aux_bijective_lem_23 : Function.Bijective (toAuxStruct13 k (t := t) (L := L)) := by
  refine ⟨fun w w' h => ?_, fun P => ?_⟩
  · have h' : (toAuxStruct13 k w).AuxNs346 (aux_sym_313 w') := by rw [h]; exact aux_lem_21678 k w'
    exact (aux_injective_lem_359 (aux_eq_lem_15363 (aux_lem_21678                      k w) h' (by simp))).symm
  · obtain ⟨o, x, hx, hP⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 (aux_lem_7697 k t) P
    obtain ⟨rfl, h0, he⟩ := aeval_iff_lem_11.1 hx
    obtain ⟨w, rfl⟩ := eq_of_aeval_lem he h0
    exact ⟨w, (aux_lem_21678 k w).ext hP⟩

variable (k L) in
def auxDef_8654 : (aux_sym_4531 k t).AuxStruct13 L ≃ Additive (Fin t → Lˣ) :=
  (Equiv.ofBijective _ (aux_bijective_lem_23 k)).symm.trans Additive.ofMul

theorem aux_eq_lem_14749 (w : Fin t → Lˣ) : (auxDef_8654 k L).symm (.ofMul w) = toAuxStruct13 k w := rfl

theorem aux_lem_30888 (P : (aux_sym_4531 k t).AuxStruct13 L) : P.AuxNs346 (aux_sym_313 (Additive.toMul (auxDef_8654 k L P))) := by
  have h := aux_lem_21678 k (Additive.toMul (auxDef_8654 k L P))
  rwa [← aux_eq_lem_14749, ofMul_toMul, Equiv.symm_apply_apply] at h

theorem aux_iff_lem_1058 {P : (aux_sym_4531 k t).AuxStruct13 L} {w : Fin t → Lˣ} :
    auxDef_8654 k L P = .ofMul w ↔ P.AuxNs346 (aux_sym_313 w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using aux_lem_30888 P
  · rw [Equiv.apply_eq_iff_eq_symm_apply, aux_eq_lem_14749]
    exact ((aux_lem_21678 k w).ext h).symm

variable (k L) in
def auxDef_3565 : AddCommGroup ((aux_sym_4531 k t).AuxStruct13 L) := (auxDef_8654 k L).addCommGroup

theorem aux_eq_lem_4529 (w w' : Fin t → Lˣ) : (fun l => aux_sym_313 w l * aux_sym_313 w' (swap l)) = aux_sym_313 (w / w') :=
  aux_eq_lem_15120 (by simp) (fun i => by simp [div_eq_mul_inv]) fun i => by simp [div_eq_mul_inv, mul_comm]

theorem eq_of_derivation_lem_607 (w : Fin t → Lˣ) (a : Fin t) (D : Derivation k L L) :
    (aux_sym_4531 k t).aux_sym_42 a 0 (aux_sym_313 w) D = (w a : L)⁻¹ * D (w a) := by
  have hu0 : (0 : Fin (t + t + 1)) ≠ auxDef_7169 a := (aux_ne_zero_lem_1049 a).symm
  show ∑ l, aeval (aux_sym_313 w) (coeff k t a 0 l) * D (aux_sym_313 w l) = _
  rw [Fintype.sum_eq_add (auxDef_7169 a) 0 (aux_ne_zero_lem_1049 a) fun l hl => by simp [coeff, hl.1, hl.2]]
  simp [coeff, hu0]

theorem aux_eq_lem_188 (D : Derivation k L L) {p q : L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q)⁻¹ * D (p / q) = p⁻¹ * D p - q⁻¹ * D q := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end points

variable (k t) in
def mvpolyDef_223 (_ : Fin 1) (l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1) ⊕ Fin (t + t + 1)) k :=
  X (Sum.inl l) * X (Sum.inr (swap l))

variable (k t) in
def aevalDef_22 : (aux_sym_4531 k t).AuxNs4382 where
  group L _ _ := auxDef_3565 k L
  n := 1
  law := mvpolyDef_223 k t
  complete L _ _ P Q x y hP hQ := by
    refine ⟨0, 0, ?_⟩
    simp only [mvpolyDef_223, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aux_eq_zero_lem_1240]
    exact mul_ne_zero (aux_iff_lem_1385.1 hP.aux_lem_175) (aux_iff_lem_1385.1 hQ.aux_lem_175)
  sound L _ _ P Q x y hP hQ j _ _ := by
    obtain ⟨c, hc, rfl⟩ := (aux_lem_30888 P).aux_lem_11091 hP
    obtain ⟨d, hd, rfl⟩ := (aux_lem_30888 Q).aux_lem_11091 hQ
    have h : (fun l => aeval (Sum.elim (c • aux_sym_313 (Additive.toMul (auxDef_8654 k L P)))
        (d • aux_sym_313 (Additive.toMul (auxDef_8654 k L Q)))) (mvpolyDef_223 k t j l)) =
        (c * d) • aux_sym_313 (Additive.toMul (auxDef_8654 k L P) / Additive.toMul (auxDef_8654 k L Q)) := by
      rw [← aux_eq_lem_4529]
      funext l
      simp only [mvpolyDef_223, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (aux_lem_21678 k _).smul (mul_ne_zero hc hd)
  invariant L _ _ P Q x y z o o' h_step_39265 hP hQ hz hx hy aux_sym_1439 a D := by
    obtain ⟨rfl, hx0, -⟩ := aeval_iff_lem_11.1 hx
    obtain ⟨rfl, hy0, -⟩ := aeval_iff_lem_11.1 hy
    obtain ⟨rfl, h_step_18726, -⟩ := aeval_iff_lem_11.1 aux_sym_1439
    have hR : ((auxDef_3565 k L).sub P Q).AuxNs346
        (aux_sym_313 (Additive.toMul (auxDef_8654 k L P) / Additive.toMul (auxDef_8654 k L Q))) := aux_lem_21678 k _
    rw [aux_eq_lem_15363 (aux_lem_30888 P) hP hx0, aux_eq_lem_15363 (aux_lem_30888 Q) hQ hy0,
      aux_eq_lem_15363 hR hz h_step_18726]
    rw [eq_of_derivation_lem_607, eq_of_derivation_lem_607, eq_of_derivation_lem_607]
    simp only [Pi.div_apply, Units.val_div_eq_div_val]
    exact aux_eq_lem_188 D (Units.ne_zero _) (Units.ne_zero _)

theorem aux_lem_17364 : (aux_sym_4531 k t).aux_decl_392 := by
  intro L _ _ o x hx D hD l
  obtain ⟨rfl, h0, he⟩ := aeval_iff_lem_11.1 hx
  obtain ⟨w, rfl⟩ := eq_of_aeval_lem he h0
  have hu : ∀ i, D (w i : L) = 0 := fun i => by
    have h := hD i
    rw [eq_of_derivation_lem_607] at h
    simpa using h
  rcases aux_sym_3886 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [hu]
  · simp [Derivation.leibniz_inv, hu]

theorem aux_lem_9362 : (aux_sym_4531 k t).aux_sym_223 := by
  intro L _ _ o x hx a D D'
  obtain ⟨rfl, h0, he⟩ := aeval_iff_lem_11.1 hx
  obtain ⟨w, rfl⟩ := eq_of_aeval_lem he h0
  simp only [eq_of_derivation_lem_607, Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

end DerivationMvpolyNs26

open DerivationMvpolyNs26 in
theorem aux_iff_lem_1547 (k : Type) [Field k] (t : ℕ) :
    ∃ G : (aux_sym_4531 k t).AuxNs4382, (aux_sym_4531 k t).aux_decl_392 ∧ (aux_sym_4531 k t).aux_sym_223 ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.AuxStruct13 L ≃+ Additive (Fin t → Lˣ),
        ∀ P w, e P = .ofMul w ↔ P.AuxNs346 (aux_sym_313 w) := by
  refine ⟨aevalDef_22 k t, aux_lem_17364, aux_lem_9362, fun L _ _ => ⟨{ auxDef_8654 k L with map_add' := ?_ },
    fun P w => aux_iff_lem_1058⟩⟩
  intro P Q
  exact (auxDef_8654 k L).apply_symm_apply _

end AuxNs3019.AuxNs3294
