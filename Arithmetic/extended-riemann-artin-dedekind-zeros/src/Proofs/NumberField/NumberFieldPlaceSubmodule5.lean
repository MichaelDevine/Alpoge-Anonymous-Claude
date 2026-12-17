import Mathlib
import Proofs.ZetaAndIdealCharacterConditions

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

private def zmodDef_56 (ι : Type*) (v : ι → ZMod 2) : ι → ℤˣ := fun i => if v i = 0 then 1 else -1

private def aux_sym_4076 (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private noncomputable def aux_sym_1515 (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

private theorem aux_sym_6356 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem aux_eq_lem_7460 (a b : ZMod 2) : aux_sym_4076 (a + b) = aux_sym_4076 a * aux_sym_4076 b := by
  rcases aux_sym_6356 a with rfl | rfl <;> rcases aux_sym_6356 b with rfl | rfl <;>
    simp [aux_sym_4076]
  all_goals decide

private theorem sum_prod_eq_of_zmod_lem (ι : Type*) (s : Finset ι) (t : ι → ZMod 2) :
    aux_sym_4076 (∑ i ∈ s, t i) = ∏ i ∈ s, aux_sym_4076 (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_4076]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, aux_eq_lem_7460, ih]

private theorem eq_of_zmod_lem_157 (ι : Type*) (v w : ι → ZMod 2) :
    zmodDef_56 ι (v + w) = zmodDef_56 ι v * zmodDef_56 ι w := by
  funext i
  simp only [zmodDef_56, Pi.add_apply, Pi.mul_apply]
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  exact key _ _

private theorem aux_eq_lem_1230 (ι : Type*) : zmodDef_56 ι 0 = 1 := by
  funext i
  simp [zmodDef_56]

private theorem eq_of_complex_lem_877 (z : ℂ) (hz : z = 1 ∨ z = -1) : aux_sym_4076 (aux_sym_1515 z) = z := by
  rcases hz with rfl | rfl
  · simp [aux_sym_4076, aux_sym_1515]
  · have : (-1 : ℂ) ≠ 1 := by norm_num
    simp [aux_sym_4076, aux_sym_1515, this]

private theorem eq_of_complex_lem_276 (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    aux_sym_1515 (a * b) = aux_sym_1515 a + aux_sym_1515 b := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [aux_sym_1515, h1]
  all_goals decide

private theorem complex_eq_of_subgroup_lem_4 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) :
    (f x : ℂ) = 1 ∨ (f x : ℂ) = -1 := by
  have hx : x * x = 1 := Subtype.ext (funext fun i => Int.units_mul_self _)
  have h2 : (f x : ℂ) * (f x : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hx, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp h2

private def W (ι : Type*) (S : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | zmodDef_56 ι v ∈ S}
  add_mem' := by
    intro v w aux_sym_6589 hw
    simp only [Set.mem_ofPred_eq] at *
    rw [eq_of_zmod_lem_157]
    exact S.mul_mem aux_sym_6589 hw
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, aux_eq_lem_1230]
    exact S.one_mem
  smul_mem' := by
    intro c v aux_sym_6589
    rcases aux_sym_6356 c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq, aux_eq_lem_1230]
      exact S.one_mem
    · simpa using aux_sym_6589

private noncomputable def AuxNs3026 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) : ZMod 2 :=
  aux_sym_1515 (f x : ℂ)

private theorem aux_lem_18197 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x y : S) :
    AuxNs3026 ι S f (x * y) = AuxNs3026 ι S f x + AuxNs3026 ι S f y := by
  simp only [AuxNs3026, map_mul, Units.val_mul]
  exact eq_of_complex_lem_276 _ _ (complex_eq_of_subgroup_lem_4 ι S f x) (complex_eq_of_subgroup_lem_4 ι S f y)

private theorem eq_zero_of_subgroup_complex_lem_2 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    AuxNs3026 ι S f 1 = 0 := by
  simp [AuxNs3026, aux_sym_1515]

private noncomputable def L (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) : W ι S →ₗ[ZMod 2] ZMod 2 where
  toFun w := AuxNs3026 ι S f ⟨zmodDef_56 ι w, w.2⟩
  map_add' v w := by
    have e : (⟨zmodDef_56 ι ((v + w : W ι S) : ι → ZMod 2), (v + w).2⟩ : S) =
        ⟨zmodDef_56 ι v, v.2⟩ * ⟨zmodDef_56 ι w, w.2⟩ := Subtype.ext (by
          simp only [Submodule.coe_add, eq_of_zmod_lem_157, Subgroup.coe_mul])
    rw [e, aux_lem_18197]
  map_smul' c w := by
    rcases aux_sym_6356 c with rfl | rfl
    · have e : (⟨zmodDef_56 ι (((0 : ZMod 2) • w : W ι S) : ι → ZMod 2), ((0 : ZMod 2) • w).2⟩ : S)
          = 1 := Subtype.ext (by simp [aux_eq_lem_1230])
      rw [e, eq_zero_of_subgroup_complex_lem_2, RingHom.id_apply, zero_smul]
    · simp only [one_smul, RingHom.id_apply]

theorem complex_finset_eq_of_subgroup_lem_2 {ι : Type*} [Fintype ι] (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    ∃ A : Finset ι, ∀ x : S, (f x : ℂ) = ∏ i ∈ A, ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ι S f)
  refine ⟨Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), ?_⟩
  intro x
  set v : ι → ZMod 2 := fun i => if (x : ι → ℤˣ) i = 1 then 0 else 1 with h_step_46596
  have aux_sym_6589 : zmodDef_56 ι v = (x : ι → ℤˣ) := by
    funext i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [zmodDef_56, v, h]
    · simp [zmodDef_56, v, h]
  have h_step_36671 : v ∈ W ι S := by
    show zmodDef_56 ι v ∈ S
    rw [aux_sym_6589]
    exact x.2
  have h_step_54247 : (⟨zmodDef_56 ι v, h_step_36671⟩ : S) = x := Subtype.ext aux_sym_6589
  have key : g v = AuxNs3026 ι S f x := by
    have h := congrArg (fun F => F ⟨v, h_step_36671⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    show AuxNs3026 ι S f ⟨zmodDef_56 ι v, h_step_36671⟩ = AuxNs3026 ι S f x
    rw [h_step_54247]
  have h_step_34581 : ∀ i, aux_sym_4076 (v i) = ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
    intro i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [aux_sym_4076, v, h]
    · simp [aux_sym_4076, v, h]
  calc (f x : ℂ) = aux_sym_4076 (AuxNs3026 ι S f x) := (eq_of_complex_lem_877 _ (complex_eq_of_subgroup_lem_4 ι S f x)).symm
    _ = aux_sym_4076 (g v) := by rw [key]
    _ = aux_sym_4076 (∑ i, v i * g (fun j => if i = j then 1 else 0)) := by
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        simp only [smul_eq_mul]
    _ = ∏ i, aux_sym_4076 (v i * g (fun j => if i = j then 1 else 0)) := sum_prod_eq_of_zmod_lem ι _ _
    _ = ∏ i ∈ Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), aux_sym_4076 (v i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rcases aux_sym_6356 (g (fun j => if i = j then 1 else 0)) with h | h
        · rw [h]
          simp [aux_sym_4076]
        · rw [h]
          simp
    _ = _ := Finset.prod_congr rfl (fun i _ => h_step_34581 i)

end aux_sym_28

end AuxNs3766

end AuxNs288
