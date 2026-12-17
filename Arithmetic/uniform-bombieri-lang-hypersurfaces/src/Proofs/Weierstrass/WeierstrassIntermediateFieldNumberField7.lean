import Mathlib
import Proofs.Weierstrass.WeierstrassPolyLinIndep
import Proofs.Weierstrass.WeierstrassPolyAlgHom4
import Proofs.Weierstrass.WeierstrassMod2
import Proofs.Weierstrass.WeierstrassPolyAlgHomNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.V.WeierstrassPolyNs4

noncomputable section

section aux_sym_9507

variable {K : Type} [Field K] [NumberField K]

theorem aux_lem_10796 (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem of_ring_hom_complex_lem_23 (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := aux_lem_10796 w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem eq_of_ring_hom_complex_lem_68 (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end aux_sym_9507

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def aux_sym_2718 : (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 (ι l)).toAffine.Point :=
  (aux_sym_8266.C.aux_lem_3361 (AlgebraicClosure K) ℂ ι l).choose

theorem aux_sym_7716 : Function.Injective (aux_sym_2718 ι l) :=
  (aux_sym_8266.C.aux_lem_3361 (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem aux_eq_lem_9208 (x y : AlgebraicClosure K) (h : (aux_sym_7379 l).toAffine.Nonsingular x y) :
    ∃ h' : (aux_sym_7379 (ι l)).toAffine.Nonsingular (ι x) (ι y), aux_sym_2718 ι l (.some x y h) = .some _ _ h' :=
  (aux_sym_8266.C.aux_lem_3361 (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem aux_iff_lem_194 (x y : AlgebraicClosure K) :
    (aux_sym_7379 (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (aux_sym_7379 l).toAffine.Nonsingular x y := by
  have hW : (aux_sym_7379 l).toAffine.map ι = (aux_sym_7379 (ι l)).toAffine := by
    ext <;> simp [aux_sym_7379, aux_decl_67]
  rw [← hW]
  exact (aux_sym_7379 l).toAffine.map_nonsingular ι.injective x y

theorem mem_of_complex_lem_121 (x y : ℂ) (h : (aux_sym_7379 (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (aux_sym_2718 ι l).range := by
  obtain ⟨a, rfl⟩ := eq_of_ring_hom_complex_lem_68 ι x hx
  obtain ⟨b, rfl⟩ := eq_of_ring_hom_complex_lem_68 ι y hy
  have hab := (aux_iff_lem_194 ι l a b).mp h
  obtain ⟨h', e⟩ := aux_eq_lem_9208 ι l a b hab
  exact ⟨_, e⟩

theorem aux_lem_17638 (R : (aux_sym_7379 (ι l)).toAffine.Point) (hR : R ∈ (aux_sym_2718 ι l).range) :
    IsAlgebraic ℚ (aux_sym_10735 R) ∧ IsAlgebraic ℚ (aux_sym_8266.V.aux_sym_3429 R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (aux_sym_10735 (aux_sym_2718 ι l 0)) ∧ IsAlgebraic ℚ (aux_sym_8266.V.aux_sym_3429 (aux_sym_2718 ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := aux_eq_lem_9208 ι l x y h
    rw [e]; exact ⟨of_ring_hom_complex_lem_23 ι x, of_ring_hom_complex_lem_23 ι y⟩

theorem aux_mem_lem_1111 (T : (aux_sym_7379 (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (aux_sym_2718 ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := aux_sym_8266.aux_sym_6392.aux_lem_25525 (ι l) (of_ring_hom_complex_lem_23 ι l) x y h hT
    exact mem_of_complex_lem_121 ι l x y h hx hy

theorem complex_iff_lem_3 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section linearMapEvalIUnionDef

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : aux_sym_1134 L (aux_decl_67 (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem aux_mem_lem_1499 (hβ : β ≠ 0) (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (aux_sym_7379 (ι l)).toAffine.Point) (hT : T ∈ weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l))) :
    T ∈ (aux_sym_2718 ι l).range := by
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_27 (ι l) L hf
  have := of_complex_lem_334 (ι l) L (linIndepComplexDef_4 L β hβ) aux_sym_1264 aux_sym_5181 (aux_le_lem_3310 L β hβ h_step_48468)
  apply aux_mem_lem_1111 ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l))))
  have hk := h1.addOrderOf_pos
  have aux_sym_6142 := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)))) • T = 0 := by
    have := congrArg Subtype.val aux_sym_6142; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem complex_mem_lem_69 (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← complex_iff_lem_3]
  exact ((of_complex_lem_41 L β h_step_48468).tower_top (A := ℚ)).isAlgebraic

theorem aux_mem_lem_216 (hβ : β ≠ 0) (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (aux_sym_7379 l).toAffine.Point) :
    aux_decl_26 (ι l) L hf β h_step_48468 (aux_sym_2718 ι l Q) ∈ (aux_sym_2718 ι l).range := by
  obtain ⟨aux_sym_1264, aux_sym_5181, hsurj⟩ := complex_iff_lem_27 (ι l) L hf
  set L' := linIndepComplexDef_4 L β hβ with hL'
  have h_step_14446 := aux_le_lem_3310 L β hβ h_step_48468
  have := of_complex_lem_334 (ι l) L L' aux_sym_1264 aux_sym_5181 h_step_14446
  have hA : ∀ R ∈ (aux_sym_2718 ι l).range, aux_sym_10735 R ∈ algebraicClosure ℚ ℂ ∧
      aux_sym_8266.V.aux_sym_3429 R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := aux_lem_17638 ι l R hR
    exact ⟨(complex_iff_lem_3 _).mp a, (complex_iff_lem_3 _).mp b⟩
  have h_step_2826 := aux_mem_lem_1499 ι l L hf β hβ h_step_48468
  have h_step_22145 := complex_mem_lem_69 L β h_step_48468
  have h_step_54585 : aux_decl_67 (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [aux_decl_67]; exact neg_mem (add_mem (one_mem _) ((complex_iff_lem_3 _).mp (of_ring_hom_complex_lem_23 ι l)))
  have hP : aux_sym_2718 ι l Q ∈ (aux_sym_2718 ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (aux_sym_2718 ι l Q)
  rw [← hz, eq_of_complex_lem_367]
  by_cases h_step_45087 : z ∈ L'.lattice
  · rw [(aux_sym_5181 _).mpr ((iff_of_complex_lem_7 L β hβ z).mp h_step_45087)]; exact ⟨0, map_zero _⟩
  have h_step_45742 : z ∉ L.lattice := fun h => h_step_45087 (h_step_14446 h)
  have h_step_23628 : β * z ∉ L.lattice := fun h => h_step_45087 ((iff_of_complex_lem_7 L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := eq_of_complex_lem_50 (ι l) L aux_sym_5181 (β * z) h_step_23628
  rw [e2]
  rw [← hz] at hP
  have h_step_44540 : ∀ T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)),
      weierstrassComplexDef_20 L (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)) z + T ∈ (aux_sym_2718 ι l).range :=
    fun T hT => add_mem hP (h_step_2826 T hT)
  apply mem_of_complex_lem_121
  · rw [complex_iff_lem_3]
    have e := weierstrass_sum_mem_of_complex_lem_2 (ι l) L L' aux_sym_1264 aux_sym_5181 h_step_14446 z h_step_45087
    have ex : aux_sym_2846 L (aux_decl_67 (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - aux_decl_67 (ι l) / 3) +
        β⁻¹ ^ 2 * (aux_decl_67 (ι l) / 3) - aux_decl_67 (ι l) / 3 := by
      simp only [aux_sym_2846]; rw [weierstrass_eq_of_complex_lem_21 L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem h_step_22145) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (h_step_44540 T ?_)).1 (hA _ (h_step_2826 T ?_)).1)))
      (mul_mem (pow_mem (inv_mem h_step_22145) 2) (div_mem h_step_54585 h3))) (div_mem h_step_54585 h3)
    · rw [aux_iff_lem_1988] at hT; exact hT.1
    · rw [aux_iff_lem_1988] at hT; exact hT.1
  · rw [complex_iff_lem_3]
    have e := sum_eq_of_complex_lem_25 (ι l) L L' aux_sym_1264 aux_sym_5181 h_step_14446 z h_step_45087
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have aux_sym_5223 : aux_sym_10031 L (β * z) = β⁻¹ ^ 3 * aux_sym_10031 L' z := by
      simp only [aux_sym_10031]; rw [of_complex_lem_300 L β hβ z, ← hL']; ring
    rw [aux_sym_5223, e]
    refine mul_mem (pow_mem (inv_mem h_step_22145) 3) (sum_mem fun T hT => (hA _ (h_step_44540 T ?_)).2)
    simpa using hT

def auxDef_9150 (hβ : β ≠ 0) (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (aux_mem_lem_216 ι l L hf β hβ h_step_48468 Q).choose) (by
    intro P Q
    apply aux_sym_7716 ι l
    have h1 := (aux_mem_lem_216 ι l L hf β hβ h_step_48468 (P + Q)).choose_spec
    have h2 := (aux_mem_lem_216 ι l L hf β hβ h_step_48468 P).choose_spec
    have h3 := (aux_mem_lem_216 ι l L hf β hβ h_step_48468 Q).choose_spec
    calc _ = aux_decl_26 (ι l) L hf β h_step_48468 (aux_sym_2718 ι l (P + Q)) := h1
      _ = aux_decl_26 (ι l) L hf β h_step_48468 (aux_sym_2718 ι l P) + aux_decl_26 (ι l) L hf β h_step_48468 (aux_sym_2718 ι l Q) := by
          rw [map_add, map_add]
      _ = aux_sym_2718 ι l (aux_mem_lem_216 ι l L hf β hβ h_step_48468 P).choose +
          aux_sym_2718 ι l (aux_mem_lem_216 ι l L hf β hβ h_step_48468 Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem aux_eq_lem_3252 (hβ : β ≠ 0) (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (aux_sym_7379 l).toAffine.Point) :
    aux_sym_2718 ι l (auxDef_9150 ι l L hf β hβ h_step_48468 Q) = aux_decl_26 (ι l) L hf β h_step_48468 (aux_sym_2718 ι l Q) :=
  (aux_mem_lem_216 ι l L hf β hβ h_step_48468 Q).choose_spec

end linearMapEvalIUnionDef

section h_step_50348

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem aux_eq_lem_3500 (T : (aux_sym_7379 l).toAffine.Point) : aux_sym_10735 (aux_sym_2718 ι l T) = ι (aux_sym_10735 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show aux_sym_10735 (aux_sym_2718 ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := aux_eq_lem_9208 ι l x y h
    rw [e]; rfl

theorem eval_eq_lem_107 (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [eval_eq_lem_71, eval_eq_lem_71]; simp

theorem aux_lem_10762 (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [eval_eq_lem_97, eval_eq_lem_97]; simp [map_ofNat]

end h_step_50348

section h_step_54990

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : aux_sym_1134 L (aux_decl_67 (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def comapDef : AddSubgroup (aux_sym_7379 l).toAffine.Point :=
  (weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l))).comap (aux_sym_2718 ι l)

include hf h_step_48468 in
theorem aux_lem_29571 : Finite (comapDef ι l L β hβ) := by
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_27 (ι l) L hf
  have := of_complex_lem_334 (ι l) L (linIndepComplexDef_4 L β hβ) aux_sym_1264 aux_sym_5181 (aux_le_lem_3310 L β hβ h_step_48468)
  exact Finite.of_injective (fun T : comapDef ι l L β hβ =>
    (⟨aux_sym_2718 ι l T, T.2⟩ : weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l))))
    (fun a b h => Subtype.ext (aux_sym_7716 ι l (congrArg Subtype.val h)))

def auxDef_4926 : AlgebraicClosure K := (eq_of_ring_hom_complex_lem_68 ι β ((complex_iff_lem_3 β).mpr (complex_mem_lem_69 L β h_step_48468))).choose

theorem aux_eq_lem_6218 : ι (auxDef_4926 ι L β h_step_48468) = β :=
  (eq_of_ring_hom_complex_lem_68 ι β ((complex_iff_lem_3 β).mpr (complex_mem_lem_69 L β h_step_48468))).choose_spec

def aux_sym_8642 [Finite (comapDef ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((auxDef_4926 ι L β h_step_48468)⁻¹ ^ 2) *
    (aux_sym_8266.V.aux_sym_3073 l (comapDef ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (aux_decl_67 l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (aux_decl_67 l / 3)

def aux_sym_5977 [Finite (comapDef ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (aux_lem_24202 l (comapDef ι l L β hβ)).toFinset, (X - C (aux_sym_10735 T))

theorem sum_lem_220 [Finite (comapDef ι l L β hβ)]
    [Finite (weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)))]
    (h_step_2826 : ∀ T ∈ weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)), T ∈ (aux_sym_2718 ι l).range)
    (g : (aux_sym_7379 (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (aux_lem_24202 (ι l) (weierstrassComplexDef_26 L (linIndepComplexDef_4 L β hβ) (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)))).toFinset, g T =
      ∑ T ∈ (aux_lem_24202 l (comapDef ι l L β hβ)).toFinset, g (aux_sym_2718 ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => aux_sym_2718 ι l T)
  · intro T hT
    rw [aux_iff_lem_1988] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (aux_sym_7716 ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact aux_sym_7716 ι l h
  · intro T hT
    rw [aux_iff_lem_1988] at hT
    obtain ⟨T', rfl⟩ := h_step_2826 T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [aux_iff_lem_1988]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem eval_eq_lem_127 [Finite (comapDef ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (aux_sym_7379 l).toAffine.Nonsingular x y)
    (hb : ((aux_sym_8642 ι l L β hβ h_step_48468).denom * aux_sym_5977 ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (aux_sym_7379 l).toAffine.Nonsingular
      (((aux_sym_8642 ι l L β hβ h_step_48468).num * aux_sym_5977 ι l L β hβ).eval x /
        ((aux_sym_8642 ι l L β hβ h_step_48468).denom * aux_sym_5977 ι l L β hβ).eval x) y'),
      auxDef_9150 ι l L hf β hβ h_step_48468 (.some x y h) = .some _ _ h' := by
  obtain ⟨aux_sym_1264, aux_sym_5181, hsurj⟩ := complex_iff_lem_27 (ι l) L hf
  set L' := linIndepComplexDef_4 L β hβ with hL'
  have h_step_14446 := aux_le_lem_3310 L β hβ h_step_48468
  have := of_complex_lem_334 (ι l) L L' aux_sym_1264 aux_sym_5181 h_step_14446
  set aux_sym_2711 := weierstrassComplexDef_26 L L' (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)) with h_step_21196
  have h_step_2826 := aux_mem_lem_1499 ι l L hf β hβ h_step_48468
  rw [eval_mul] at hb
  obtain ⟨hdx, h_step_14152⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := aux_eq_lem_9208 ι l x y h
  obtain ⟨z, hz⟩ := hsurj (aux_sym_2718 ι l (.some x y h))
  have h_step_45742 : z ∉ L.lattice := by
    intro hm
    rw [(aux_sym_5181 z).mpr hm, e1] at hz
    cases hz
  obtain ⟨h_step_48525, h_step_44587⟩ := eq_of_complex_lem_50 (ι l) L aux_sym_5181 z h_step_45742
  have hxz : aux_sym_2846 L (aux_decl_67 (ι l)) z = ι x := by
    have := hz; rw [e1, h_step_44587] at this; simp only [Point.some.injEq] at this; exact this.1
  have h_step_45087 : z ∉ L'.lattice := by
    intro hm
    apply h_step_14152
    rw [aux_sym_5977, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [aux_iff_lem_1988]
      refine ⟨?_, fun h0 => by cases h0⟩
      show aux_sym_2718 ι l (.some x y h) ∈ aux_sym_2711
      rw [← hz]; exact (iff_of_complex_lem_27 (ι l) L L' aux_sym_1264 _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_step_23628 : β * z ∉ L.lattice := fun hm => h_step_45087 ((iff_of_complex_lem_7 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := eq_of_complex_lem_50 (ι l) L aux_sym_5181 (β * z) h_step_23628
  have hspec := aux_eq_lem_3252 ι l L hf β hβ h_step_48468 (.some x y h)
  rw [← hz, eq_of_complex_lem_367, e2] at hspec
  have h_step_2030 : ∀ T ∈ (aux_lem_24202 l (comapDef ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (aux_sym_10735 T) ≠ 0 := by
    rw [aux_sym_5977, eval_prod, Finset.prod_ne_zero_iff] at h_step_14152
    intro T hT
    have := h_step_14152 T hT
    simpa using this
  have h_step_31581 := alg_hom_eval_mem_lem l (comapDef ι l L β hβ) x h_step_2030
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_step_31581
  have h_step_21951 := h_step_31581.eval_lem_2.1
  obtain ⟨p, q, hq, h_step_12402, aux_sym_6589, -⟩ := h_step_31581
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq
  set h_step_17024 := auxDef_4926 ι L β h_step_48468 with h_step_23312
  have h_step_32443 : aux_sym_8642 ι l L β hβ h_step_48468 = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (h_step_17024⁻¹ ^ 2) * (p + C (aux_decl_67 l / 3) * q) - C (aux_decl_67 l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [aux_sym_8642, h_step_12402]
    have := poly_alg_hom_ne_zero_lem_21 aux_sym_2439
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have h_step_36172 := poly_alg_hom_of_ring_hom_lem_2 (RingHom.id (AlgebraicClosure K)) x
    (C (h_step_17024⁻¹ ^ 2) * (p + C (aux_decl_67 l / 3) * q) - C (aux_decl_67 l / 3) * q) q hq
  rw [← h_step_32443] at h_step_36172
  have hab : ((aux_sym_8642 ι l L β hβ h_step_48468).num * aux_sym_5977 ι l L β hβ).eval x /
      ((aux_sym_8642 ι l L β hβ h_step_48468).denom * aux_sym_5977 ι l L β hβ).eval x = h_step_17024⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (aux_sym_8266.V.aux_sym_3073 l (comapDef ι l L β hβ)) + aux_decl_67 l / 3) - aux_decl_67 l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ h_step_14152]
    have aux_sym_7858 : RatFunc.eval (RingHom.id _) x (aux_sym_8642 ι l L β hβ h_step_48468) =
        (aux_sym_8642 ι l L β hβ h_step_48468).num.eval x / (aux_sym_8642 ι l L β hβ h_step_48468).denom.eval x := rfl
    rw [← aux_sym_7858, h_step_36172, h_step_21951, aux_sym_6589]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ aux_sym_2711, weierstrassComplexDef_20 L (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)) z ≠ aux_sym_8266.V.aux_sym_10091 (ι l) ℂ T := by
    intro T hT he
    rw [complex_eq_lem_751] at he
    obtain ⟨w, hw, rfl⟩ := (iff_of_complex_lem_27 (ι l) L L' aux_sym_1264 T).mp hT
    have := (iff_of_complex_lem_23 (ι l) L aux_sym_1264 aux_sym_5181 z w).mp he
    exact h_step_45087 (by have h3 := L'.lattice.add_mem (h_step_14446 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, h_step_15977⟩ := aux_sym_4228 (ι l) aux_sym_2711 (weierstrassComplexDef_20 L (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)) z) hSC
  have h_step_48385 := alg_hom_eval_mem_lem (ι l) aux_sym_2711 (aux_sym_10735 (weierstrassComplexDef_20 L (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)) z)) (fun T hT => (h_step_15977 T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_step_48385
  have h_step_50026 := h_step_48385.eval_lem_2.1
  have ha := (aux_lem_31213 (ι l) L L' hf h_step_14446).2 z h_step_45087
  rw [← (eq_of_complex_lem_232 (ι l) L aux_sym_5181 z h_step_45742).1, h_step_50026] at ha
  rw [(eq_of_complex_lem_232 (ι l) L aux_sym_5181 z h_step_45742).1, hxz] at ha
  rw [sum_lem_220 ι l L β hβ h_step_2826] at ha
  simp only [aux_eq_lem_3500, aux_lem_10762, eval_eq_lem_107] at ha
  have h_step_18680 : aux_sym_2846 L (aux_decl_67 (ι l)) (β * z) = ι (h_step_17024⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (aux_sym_8266.V.aux_sym_3073 l (comapDef ι l L β hβ)) + aux_decl_67 l / 3) - aux_decl_67 l / 3) := by
    rw [h_step_21951]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [h_step_23312, aux_eq_lem_6218 ι L β h_step_48468]
    have aux_sym_755 : ι (aux_decl_67 l) = aux_decl_67 (ι l) := by simp [aux_decl_67]
    rw [aux_sym_755]
    simp only [aux_sym_2846]
    rw [weierstrass_eq_of_complex_lem_21 L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - aux_decl_67 (ι l) / 3) + aux_decl_67 (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : auxDef_9150 ι l L hf β hβ h_step_48468 (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change aux_sym_2718 ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := aux_eq_lem_9208 ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((aux_sym_8642 ι l L β hβ h_step_48468).num * aux_sym_5977 ι l L β hβ).eval x /
        ((aux_sym_8642 ι l L β hβ h_step_48468).denom * aux_sym_5977 ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, h_step_18680, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem aux_ne_lem_174 (h_step_29713 : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, auxDef_9150 ι l L hf β hβ h_step_48468 P ≠ n • P := by
  obtain ⟨aux_sym_1264, aux_sym_5181, hsurj⟩ := complex_iff_lem_27 (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (h_step_48468 _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have h_step_6154 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact h_step_29713 n (by linear_combination h)
    · exact aux_ne_zero_lem_61 L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have h_step_10583 : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨aux_sym_10896, aux_sym_8738⟩ := eq_zero_of_complex_lem_61 L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply h_step_6154
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have h_step_44887 : p • weierstrassComplexDef_20 L (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)) w = 0 := by
    have := map_nsmul (auxDef_6574 (ι l) L aux_sym_1264) p w
    simp only [auxDef_6574, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (aux_sym_5181 _).mpr L.ω₁_mem_lattice
  have h_step_26621 : addOrderOf (weierstrassComplexDef_20 L (aux_decl_67 (ι l)) (aux_sym_7379 (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, h_step_44887⟩).addOrderOf_pos.ne'
  obtain ⟨aux_sym_7290, hPK⟩ := aux_mem_lem_1111 ι l _ h_step_26621
  refine ⟨aux_sym_7290, fun heq => h_step_10583 ?_⟩
  have h2 := congrArg (aux_sym_2718 ι l) heq
  rw [aux_eq_lem_3252, hPK, map_zsmul, hPK, eq_of_complex_lem_367] at h2
  have h3 := map_zsmul (auxDef_6574 (ι l) L aux_sym_1264) n w
  simp only [auxDef_6574, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, iff_of_complex_lem_23 (ι l) L aux_sym_1264 aux_sym_5181] at h2
  rw [sub_mul]; exact h2

end h_step_54990

section h_step_25198

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem eq_of_weierstrass_lem_71 (l : AlgebraicClosure K)
    (aux_sym_8690 : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (h_step_31245 : aux_sym_8690 • W.baseChange (AlgebraicClosure K) = aux_sym_7379 l) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (aux_sym_8690.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := aux_sym_8690.u.ne_zero
  set r := aux_sym_8690.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ h_step_31245
  have aux_sym_6929 := congrArg WeierstrassCurve.b₄ h_step_31245
  have E6 := congrArg WeierstrassCurve.b₆ h_step_31245
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at aux_sym_6929
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have aux_sym_3259 : (aux_sym_7379 l).b₂ = 4 * aux_decl_67 l := by simp [WeierstrassCurve.b₂, aux_sym_7379]
  have h_step_29930 : (aux_sym_7379 l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, aux_sym_7379]
  have h_step_50220 : (aux_sym_7379 l).b₆ = 0 := by simp [WeierstrassCurve.b₆, aux_sym_7379]
  rw [aux_sym_3259] at E2
  rw [h_step_29930] at aux_sym_6929
  rw [h_step_50220] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 aux_sym_6929 E6
  rw [← hu, ← hr, ← hφ] at E2 aux_sym_6929 E6
  have aux_sym_4104 : φ W.b₂ = 4 * aux_decl_67 l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have aux_sym_5852 : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at aux_sym_6929; linear_combination aux_sym_6929
  have h_step_29065 : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [h_step_29065, aux_sym_5852, aux_sym_4104]
    simp only [aux_decl_67]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have aux_sym_5102 : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 h_step_17229)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 h_step_17229)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr aux_sym_2961))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr aux_sym_2961))
  refine ⟨⟨e, u, aux_sym_5102, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem of_eval_lem_2 (fr : F.Frame W)
    (ψ : (aux_sym_7379 fr.lam).toAffine.Point →+ (aux_sym_7379 fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (aux_sym_989 : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (aux_sym_7379 fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (aux_sym_7379 fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : weierstrassEvalDef W := by
  obtain ⟨hns, aux_sym_1264, hbij⟩ := aux_sym_8266.C.aux_lem_33484 K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.aux_sym_283 aux_sym_1264) hbij with he
  have aux_sym_2202 : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.aux_sym_283 (.some x y h) = _
    classical
    show (if h' : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (aux_sym_7379 fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.aux_sym_165 ≠ 0 := by
    rw [F.Frame.aux_sym_165]; exact aux_sym_8266.C.AuxNs3161.aux_ne_zero_lem_496 fr
  set σ : (AlgebraicClosure K)[X] := C fr.aux_sym_165⁻¹ * (X - C (fr.e 0)) with hσ
  have h_step_28580 : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.aux_sym_165 * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact aux_sym_989 h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, h_step_28580] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have h_step_284 : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, aux_sym_2202, hψ, hQ]
      rw [hφ]
      rcases h_step_2166 : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [h_step_2166] at h_step_284
        change e 0 = _ at h_step_284
        rw [map_zero] at h_step_284
        cases h_step_284
      · rw [h_step_2166, aux_sym_2202] at h_step_284
        simp only [Point.some.injEq] at h_step_284
        have hx0 : x₀ = (C fr.aux_sym_165 * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, h_step_28580]
          have h_step_54353 : x₀ = fr.aux_sym_165 * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [h_step_54353, h_step_284.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end h_step_25198

end

end aux_sym_8266.aux_sym_6392.AuxNs5462

namespace aux_sym_8266.aux_sym_6392

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.aux_sym_6392.AuxNs5462

theorem aux_lem_26425 : aux_sym_8266.aux_sym_6392.U.aux_sym_3476 := by
  intro K _ _ W _ l h_step_3829 ι L hf β h_step_48468 h_step_29713
  obtain ⟨aux_sym_8690, h_step_31245⟩ := h_step_3829
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_27 (ι l) L hf
  obtain ⟨h_step_17229, aux_sym_2961⟩ := aux_ne_zero_lem_863 (ι l) L aux_sym_1264 aux_sym_5181
  have h_step_51346 : l ≠ 0 := fun h => h_step_17229 (by rw [h, map_zero])
  have h_step_33329 : l ≠ 1 := fun h => aux_sym_2961 (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := eq_of_weierstrass_lem_71 W l aux_sym_8690 h_step_31245 h_step_51346 h_step_33329
  subst hfr
  have hβ : β ≠ 0 := by have := h_step_29713 0; simpa using this
  have := aux_lem_29571 ι fr.lam L hf β hβ h_step_48468
  refine of_eval_lem_2 W fr (auxDef_9150 ι fr.lam L hf β hβ h_step_48468)
    (aux_ne_lem_174 ι fr.lam L hf β hβ h_step_48468 h_step_29713)
    ((aux_sym_8642 ι fr.lam L β hβ h_step_48468).num * aux_sym_5977 ι fr.lam L β hβ)
    ((aux_sym_8642 ι fr.lam L β hβ h_step_48468).denom * aux_sym_5977 ι fr.lam L β hβ) ?_
    (eval_eq_lem_127 ι fr.lam L hf β hβ h_step_48468)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end aux_sym_8266.aux_sym_6392
