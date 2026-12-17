import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
import Proofs.NumberField.NumberFieldPlaceFinrank19
import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs3255

open aux_sym_8266 aux_sym_8266.F aux_sym_8266.G Polynomial WeierstrassCurve.Affine

theorem aux_lem_22460 : ringHomDef_98 := by
  intro aux_sym_1797 h_step_41886 _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, aux_sym_10735 (m P) = φ (aux_sym_10735 P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have h_step_10179 : auxDef_8330 (φ l) (C.map m) = m '' auxDef_8330 l C := by
    have h0 : auxDef_8330 (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (auxDef_8330 l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : aux_sym_1797 → aux_sym_1797) (g' : h_step_41886 → h_step_41886), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ auxDef_8330 (φ l) (C.map m), g' (aux_sym_10735 T) = φ (∑ᶠ T ∈ auxDef_8330 l C, g (aux_sym_10735 T)) := by
    intro g g' hg
    rw [h_step_10179, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (aux_sym_10735 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have h_step_26621 : aux_sym_61 (φ l) (C.map m) = aux_sym_61 l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have h_step_51762 : ((aux_sym_61 (φ l) (C.map m) : ℕ) : h_step_41886) = φ (aux_sym_61 l C : aux_sym_1797) := by rw [h_step_26621, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have aux_sym_2090 : aux_decl_67 (φ l) = φ (aux_decl_67 l) := by simp [aux_decl_67]
  have hsx : aux_sym_10903 (φ l) (C.map m) = φ (aux_sym_10903 l C) := by
    unfold aux_sym_10903; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have aux_sym_799 : aux_decl_162 (φ l) (C.map m) = φ (aux_decl_162 l C) := by
    unfold aux_decl_162
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have aux_sym_4050 : aux_decl_177 (φ l) (C.map m) = φ (aux_decl_177 l C) := by
    unfold aux_decl_177
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨h_step_26621, ?_, ?_, ?_⟩, hsx, aux_sym_799, aux_sym_4050, by simp [g, aux_sym_799, aux_sym_4050, aux_sym_2090, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [aux_sym_2737]
    · simp [aux_sym_2737, a, map_ofNat]
    · simp [aux_sym_2737, P, p, hsx, h_step_51762, aux_sym_2090, map_ofNat]
    · simp [aux_sym_2737, Q, aux_sym_799, h_step_51762, aux_sym_2090, map_ofNat]
    · simp [aux_sym_2737, R, aux_sym_799, aux_sym_4050, h_step_51762, aux_sym_2090, map_ofNat]
  · unfold aux_sym_10647
    rw [h_step_10179, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (aux_sym_10735 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.aux_sym_9676
    rw [h_step_10179, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / aux_sym_10735 T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem aux_lem_30502 : weierstrassNumberFieldFinrankDef_18 := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (aux_sym_7328 W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (aux_sym_7328 W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (aux_sym_7328 W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have aux_sym_10106 : Module.finrank K (aux_sym_7328 W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (aux_sym_7328 W) = Module.finrank ℚ (aux_sym_7328 W) :=
    Module.finrank_mul_finrank ℚ K (aux_sym_7328 W)
  rw [← h7]
  nlinarith



end aux_sym_8266.F.AuxNs3255

namespace aux_sym_8266.F

theorem aux_lem_32996 : ringHomDef_98 := AuxNs3255.aux_lem_22460

theorem aux_lem_2381 : ringHomDef_29 := fun aux_sym_1797 h_step_41886 _ _ _ _ _ _ φ l m hm C _ =>
  (aux_lem_32996 aux_sym_1797 h_step_41886 φ l m hm C).1

theorem aux_lem_11698 : weierstrassNumberFieldFinrankDef_18 := AuxNs3255.aux_lem_30502

end aux_sym_8266.F
