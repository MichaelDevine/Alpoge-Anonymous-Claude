import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.L.AuxNs5636

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {aux_sym_1797 h_step_41886 : Type} [Field aux_sym_1797] [Field h_step_41886] [DecidableEq aux_sym_1797] [DecidableEq h_step_41886]
  (φ : aux_sym_1797 →+* h_step_41886) (l : aux_sym_1797)
  (m : (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 (φ l)).toAffine.Point)

def auxDef_9571 : Prop :=
  ∀ (x y : aux_sym_1797) (h : (aux_sym_7379 l).toAffine.Nonsingular x y),
    ∃ h' : (aux_sym_7379 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem aux_eq_lem_13002 (hm : auxDef_9571 φ l m) (P : (aux_sym_7379 l).toAffine.Point) : aux_sym_10735 (m P) = φ (aux_sym_10735 P) := by
  cases P with
  | zero =>
    show aux_sym_10735 (m 0) = φ (aux_sym_10735 (0 : (aux_sym_7379 l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem aux_eq_lem_14187 (hinj : Function.Injective m) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) :
    auxDef_8330 (φ l) (C.map m) = m '' auxDef_8330 l C := by
  simp only [auxDef_8330, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem aux_lem_17197 (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] : (auxDef_8330 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (aux_sym_7379 l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem eval_eq_lem_107 (x : aux_sym_1797) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem eval_eq_lem_133 (x : aux_sym_1797) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem sum_lem (hm : auxDef_9571 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (g : aux_sym_1797 → aux_sym_1797) (g' : h_step_41886 → h_step_41886)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ auxDef_8330 (φ l) (C.map m), g' (aux_sym_10735 T) = φ (∑ᶠ T ∈ auxDef_8330 l C, g (aux_sym_10735 T)) := by
  rw [aux_eq_lem_14187 φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ auxDef_8330 l C, g (aux_sym_10735 T)) = (φ : aux_sym_1797 →+ h_step_41886) (∑ᶠ T ∈ auxDef_8330 l C, g (aux_sym_10735 T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (aux_lem_17197 l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [aux_eq_lem_13002 φ l m hm, hg]
  rfl

theorem aux_eq_lem_12350 (hinj : Function.Injective m) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) :
    aux_sym_61 (φ l) (C.map m) = aux_sym_61 l C :=
  AddSubgroup.card_map_of_injective hinj

theorem aux_eq_lem_9992 (hm : auxDef_9571 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (i : Fin 5) :
    aux_sym_2737 (φ l) (C.map m) i = φ (aux_sym_2737 l C i) := by
  have hsx : aux_sym_10903 (φ l) (C.map m) = φ (aux_sym_10903 l C) :=
    sum_lem φ l m hm hinj C id id (fun _ => rfl)
  have aux_sym_799 : aux_decl_162 (φ l) (C.map m) = φ (aux_decl_162 l C) := by
    unfold aux_decl_162
    exact sum_lem φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (eval_eq_lem_133 φ l)
  have aux_sym_4050 : aux_decl_177 (φ l) (C.map m) = φ (aux_decl_177 l C) := by
    unfold aux_decl_177
    exact sum_lem φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, eval_eq_lem_107 φ l, eval_eq_lem_133 φ l])
  have ho : ((aux_sym_61 (φ l) (C.map m) : ℕ) : h_step_41886) = φ (aux_sym_61 l C : aux_sym_1797) := by
    rw [aux_eq_lem_12350 φ l m hinj C, map_natCast]
  have aux_sym_2090 : aux_decl_67 (φ l) = φ (aux_decl_67 l) := by simp [aux_decl_67]
  fin_cases i
  · rfl
  · simp [aux_sym_2737, a, map_div₀, map_ofNat]
  · simp only [aux_sym_2737, P, p]
    rw [hsx, ho, aux_sym_2090]; simp [map_div₀, map_ofNat]
  · simp only [aux_sym_2737, Q]
    rw [aux_sym_799, ho, aux_sym_2090]; simp [map_div₀, map_ofNat]
  · simp only [aux_sym_2737, R]
    rw [aux_sym_799, aux_sym_4050, ho, aux_sym_2090]; simp [map_div₀, map_ofNat]

theorem aux_eq_lem_11903 (hm : auxDef_9571 φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    aux_sym_10647 (φ l) (C.map m) = (aux_sym_10647 l C).map φ := by
  unfold aux_sym_10647
  rw [aux_eq_lem_14187 φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (aux_sym_10735 T)))
    (Polynomial.mapRingHom φ).toMonoidHom (aux_lem_17197 l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [aux_eq_lem_13002 φ l m hm]
  simp

end Nat

theorem eq_of_card_lem_4 {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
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

end aux_sym_8266.L.AuxNs5636
