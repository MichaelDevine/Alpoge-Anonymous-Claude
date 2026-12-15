import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

private def zmodZmodDef_72 (ι : Type*) (v : ι → ZMod 2) : ι → ℤˣ := fun i => if v i = 0 then 1 else -1

private def polynomial_rings_prop_of_mvpoly_poly_lem_412 (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private noncomputable def zmodDef_48 (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

private theorem zmod_eq_zero_lem_58 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem complex_analytic_eq_lem_464 (a b : ZMod 2) : polynomial_rings_prop_of_mvpoly_poly_lem_412 (a + b) = polynomial_rings_prop_of_mvpoly_poly_lem_412 a * polynomial_rings_prop_of_mvpoly_poly_lem_412 b := by
  rcases zmod_eq_zero_lem_58 a with rfl | rfl <;> rcases zmod_eq_zero_lem_58 b with rfl | rfl <;>
    simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]
  all_goals decide

private theorem sum_prod_mem_of_zmod_lem (ι : Type*) (s : Finset ι) (t : ι → ZMod 2) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 (∑ i ∈ s, t i) = ∏ i ∈ s, polynomial_rings_prop_of_mvpoly_poly_lem_412 (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, complex_analytic_eq_lem_464, ih]

private theorem witt_subspace_eq_of_zmod_lem_12 (ι : Type*) (v w : ι → ZMod 2) :
    zmodZmodDef_72 ι (v + w) = zmodZmodDef_72 ι v * zmodZmodDef_72 ι w := by
  funext i
  simp only [zmodZmodDef_72, Pi.add_apply, Pi.mul_apply]
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  exact key _ _

private theorem witt_subspace_eq_lem_230 (ι : Type*) : zmodZmodDef_72 ι 0 = 1 := by
  funext i
  simp [zmodZmodDef_72]

private theorem abs_ne_lem_54 (z : ℂ) (hz : z = 1 ∨ z = -1) : polynomial_rings_prop_of_mvpoly_poly_lem_412 (zmodDef_48 z) = z := by
  rcases hz with rfl | rfl
  · simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, zmodDef_48]
  · have : (-1 : ℂ) ≠ 1 := by norm_num
    simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, zmodDef_48, this]

private theorem witt_subspace_eq_lem_938 (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    zmodDef_48 (a * b) = zmodDef_48 a + zmodDef_48 b := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [zmodDef_48, h1]
  all_goals decide

private theorem witt_subspace_eq_lem_2952 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) :
    (f x : ℂ) = 1 ∨ (f x : ℂ) = -1 := by
  have hx : x * x = 1 := Subtype.ext (funext fun i => Int.units_mul_self _)
  have h2 : (f x : ℂ) * (f x : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hx, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp h2

private def W (ι : Type*) (S : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | zmodZmodDef_72 ι v ∈ S}
  add_mem' := by
    intro v w core_arithmetic_eq_lem_15176 hw
    simp only [Set.mem_ofPred_eq] at *
    rw [witt_subspace_eq_of_zmod_lem_12]
    exact S.mul_mem core_arithmetic_eq_lem_15176 hw
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, witt_subspace_eq_lem_230]
    exact S.one_mem
  smul_mem' := by
    intro c v core_arithmetic_eq_lem_15176
    rcases zmod_eq_zero_lem_58 c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq, witt_subspace_eq_lem_230]
      exact S.one_mem
    · simpa using core_arithmetic_eq_lem_15176

private noncomputable def MatrixLinearNs1182 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) : ZMod 2 :=
  zmodDef_48 (f x : ℂ)

private theorem witt_subspace_mem_lem_348 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x y : S) :
    MatrixLinearNs1182 ι S f (x * y) = MatrixLinearNs1182 ι S f x + MatrixLinearNs1182 ι S f y := by
  simp only [MatrixLinearNs1182, map_mul, Units.val_mul]
  exact witt_subspace_eq_lem_938 _ _ (witt_subspace_eq_lem_2952 ι S f x) (witt_subspace_eq_lem_2952 ι S f y)

private theorem witt_subspace_eq_zero_lem_156 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    MatrixLinearNs1182 ι S f 1 = 0 := by
  simp [MatrixLinearNs1182, zmodDef_48]

private noncomputable def L (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) : W ι S →ₗ[ZMod 2] ZMod 2 where
  toFun w := MatrixLinearNs1182 ι S f ⟨zmodZmodDef_72 ι w, w.2⟩
  map_add' v w := by
    have e : (⟨zmodZmodDef_72 ι ((v + w : W ι S) : ι → ZMod 2), (v + w).2⟩ : S) =
        ⟨zmodZmodDef_72 ι v, v.2⟩ * ⟨zmodZmodDef_72 ι w, w.2⟩ := Subtype.ext (by
          simp only [Submodule.coe_add, witt_subspace_eq_of_zmod_lem_12, Subgroup.coe_mul])
    rw [e, witt_subspace_mem_lem_348]
  map_smul' c w := by
    rcases zmod_eq_zero_lem_58 c with rfl | rfl
    · have e : (⟨zmodZmodDef_72 ι (((0 : ZMod 2) • w : W ι S) : ι → ZMod 2), ((0 : ZMod 2) • w).2⟩ : S)
          = 1 := Subtype.ext (by simp [witt_subspace_eq_lem_230])
      rw [e, witt_subspace_eq_zero_lem_156, RingHom.id_apply, zero_smul]
    · simp only [one_smul, RingHom.id_apply]

theorem prod_mem_lem_358 {ι : Type*} [Fintype ι] (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    ∃ A : Finset ι, ∀ x : S, (f x : ℂ) = ∏ i ∈ A, ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ι S f)
  refine ⟨Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), ?_⟩
  intro x
  set v : ι → ZMod 2 := fun i => if (x : ι → ℤˣ) i = 1 then 0 else 1 with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : zmodZmodDef_72 ι v = (x : ι → ℤˣ) := by
    funext i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [zmodZmodDef_72, v, h]
    · simp [zmodZmodDef_72, v, h]
  have h_mem_hyp_2832 : v ∈ W ι S := by
    show zmodZmodDef_72 ι v ∈ S
    rw [core_arithmetic_eq_lem_15176]
    exact x.2
  have h_step_hyp_61310 : (⟨zmodZmodDef_72 ι v, h_mem_hyp_2832⟩ : S) = x := Subtype.ext core_arithmetic_eq_lem_15176
  have key : g v = MatrixLinearNs1182 ι S f x := by
    have h := congrArg (fun F => F ⟨v, h_mem_hyp_2832⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    show MatrixLinearNs1182 ι S f ⟨zmodZmodDef_72 ι v, h_mem_hyp_2832⟩ = MatrixLinearNs1182 ι S f x
    rw [h_step_hyp_61310]
  have h_norm_hyp_100 : ∀ i, polynomial_rings_prop_of_mvpoly_poly_lem_412 (v i) = ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
    intro i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, v, h]
    · simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, v, h]
  calc (f x : ℂ) = polynomial_rings_prop_of_mvpoly_poly_lem_412 (MatrixLinearNs1182 ι S f x) := (abs_ne_lem_54 _ (witt_subspace_eq_lem_2952 ι S f x)).symm
    _ = polynomial_rings_prop_of_mvpoly_poly_lem_412 (g v) := by rw [key]
    _ = polynomial_rings_prop_of_mvpoly_poly_lem_412 (∑ i, v i * g (fun j => if i = j then 1 else 0)) := by
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        simp only [smul_eq_mul]
    _ = ∏ i, polynomial_rings_prop_of_mvpoly_poly_lem_412 (v i * g (fun j => if i = j then 1 else 0)) := sum_prod_mem_of_zmod_lem ι _ _
    _ = ∏ i ∈ Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), polynomial_rings_prop_of_mvpoly_poly_lem_412 (v i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rcases zmod_eq_zero_lem_58 (g (fun j => if i = j then 1 else 0)) with h | h
        · rw [h]
          simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]
        · rw [h]
          simp
    _ = _ := Finset.prod_congr rfl (fun i _ => h_norm_hyp_100 i)

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
