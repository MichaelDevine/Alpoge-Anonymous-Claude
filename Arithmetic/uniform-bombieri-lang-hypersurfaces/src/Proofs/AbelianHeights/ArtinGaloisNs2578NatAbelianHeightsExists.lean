import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.VAbs186

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.ArtinGaloisNs2578

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {towerBound h_step_hyp_47390 : Type} [Field towerBound] [Field h_step_hyp_47390] [DecidableEq towerBound] [DecidableEq h_step_hyp_47390]
  (φ : towerBound →+* h_step_hyp_47390) (l : towerBound)
  (m : (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 (φ l)).toAffine.Point)

def IsAbelianHeightsExistsPred202 : Prop :=
  ∀ (x y : towerBound) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y),
    ∃ h' : (CoreArithmeticNs2748 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem abs_eq_lem_1200 (hm : IsAbelianHeightsExistsPred202 φ l m) (P : (CoreArithmeticNs2748 l).toAffine.Point) : wittSubspaceDef_1026 (m P) = φ (wittSubspaceDef_1026 P) := by
  cases P with
  | zero =>
    show wittSubspaceDef_1026 (m 0) = φ (wittSubspaceDef_1026 (0 : (CoreArithmeticNs2748 l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem abelian_heights_eq_of_inj_lem_20 (hinj : Function.Injective m) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) :
    abelianHeightsDef_522 (φ l) (C.map m) = m '' abelianHeightsDef_522 l C := by
  simp only [abelianHeightsDef_522, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem abelian_heights_eq_lem_1686 (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] : (abelianHeightsDef_522 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (CoreArithmeticNs2748 l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem abelian_heights_eq_lem_2502 (x : towerBound) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem deriv_eq_lem_866 (x : towerBound) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem sum_eq_zero_lem (hm : IsAbelianHeightsExistsPred202 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (g : towerBound → towerBound) (g' : h_step_hyp_47390 → h_step_hyp_47390)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ abelianHeightsDef_522 (φ l) (C.map m), g' (wittSubspaceDef_1026 T) = φ (∑ᶠ T ∈ abelianHeightsDef_522 l C, g (wittSubspaceDef_1026 T)) := by
  rw [abelian_heights_eq_of_inj_lem_20 φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ abelianHeightsDef_522 l C, g (wittSubspaceDef_1026 T)) = (φ : towerBound →+ h_step_hyp_47390) (∑ᶠ T ∈ abelianHeightsDef_522 l C, g (wittSubspaceDef_1026 T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (abelian_heights_eq_lem_1686 l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [abs_eq_lem_1200 φ l m hm, hg]
  rfl

theorem artin_galois_iff_lem_626 (hinj : Function.Injective m) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) :
    nat_deg_exists_lem (φ l) (C.map m) = nat_deg_exists_lem l C :=
  AddSubgroup.card_map_of_injective hinj

theorem abelian_heights_eq_of_inj_lem_12 (hm : IsAbelianHeightsExistsPred202 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (i : Fin 5) :
    derivCoeffSumDef (φ l) (C.map m) i = φ (derivCoeffSumDef l C i) := by
  have hsx : matrixLinearDef_1608 (φ l) (C.map m) = φ (matrixLinearDef_1608 l C) :=
    sum_eq_zero_lem φ l m hm hinj C id id (fun _ => rfl)
  have core_arithmetic_eq_lem_1284 : lin_indep_iff_of_mvpoly_poly_lem (φ l) (C.map m) = φ (lin_indep_iff_of_mvpoly_poly_lem l C) := by
    unfold lin_indep_iff_of_mvpoly_poly_lem
    exact sum_eq_zero_lem φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (deriv_eq_lem_866 φ l)
  have polynomial_rings_eq_lem_2624 : matrix_linear_iff_of_mvpoly_poly_lem_2 (φ l) (C.map m) = φ (matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := by
    unfold matrix_linear_iff_of_mvpoly_poly_lem_2
    exact sum_eq_zero_lem φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, abelian_heights_eq_lem_2502 φ l, deriv_eq_lem_866 φ l])
  have ho : ((nat_deg_exists_lem (φ l) (C.map m) : ℕ) : h_step_hyp_47390) = φ (nat_deg_exists_lem l C : towerBound) := by
    rw [artin_galois_iff_lem_626 φ l m hinj C, map_natCast]
  have matrix_linear_eq_lem_2406 : polynomial_rings_le_lem_2 (φ l) = φ (polynomial_rings_le_lem_2 l) := by simp [polynomial_rings_le_lem_2]
  fin_cases i
  · rfl
  · simp [derivCoeffSumDef, a, map_div₀, map_ofNat]
  · simp only [derivCoeffSumDef, P, p]
    rw [hsx, ho, matrix_linear_eq_lem_2406]; simp [map_div₀, map_ofNat]
  · simp only [derivCoeffSumDef, Q]
    rw [core_arithmetic_eq_lem_1284, ho, matrix_linear_eq_lem_2406]; simp [map_div₀, map_ofNat]
  · simp only [derivCoeffSumDef, R]
    rw [core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624, ho, matrix_linear_eq_lem_2406]; simp [map_div₀, map_ofNat]

theorem abelian_heights_eq_of_inj_lem_14 (hm : IsAbelianHeightsExistsPred202 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    CoreArithmeticNs3878 (φ l) (C.map m) = (CoreArithmeticNs3878 l C).map φ := by
  unfold CoreArithmeticNs3878
  rw [abelian_heights_eq_of_inj_lem_20 φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (wittSubspaceDef_1026 T)))
    (Polynomial.mapRingHom φ).toMonoidHom (abelian_heights_eq_lem_1686 l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [abs_eq_lem_1200 φ l m hm]
  simp

end Nat

theorem abelian_heights_eq_of_card_lem_2 {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end AbelianHeightsNs446.L.ArtinGaloisNs2578
