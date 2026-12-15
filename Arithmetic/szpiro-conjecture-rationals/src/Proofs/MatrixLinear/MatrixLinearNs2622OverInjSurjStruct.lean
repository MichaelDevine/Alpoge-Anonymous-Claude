module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCalculusArithmeticAction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs2622
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def InjSurjStruct (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem inj_iff_lem_4 (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    InjSurjStruct j q S ≤ InjSurjStruct j q T ↔ S ≤ T := by
  rw [InjSurjStruct, InjSurjStruct, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem core_arithmetic_eq_lem_19672 (hj : Function.Injective j) (S T : Submodule R Q) :
    InjSurjStruct j q (S ⊓ T) = InjSurjStruct j q S ⊓ InjSurjStruct j q T := by
  rw [InjSurjStruct, Submodule.comap_inf, Submodule.map_inf _ hj, InjSurjStruct, InjSurjStruct]

theorem submodule_surj_eq_lem_2 (Z : Submodule R X) : InjSurjStruct j q (Z.map q) = Z.map j ⊔ InjSurjStruct j q ⊥ := by
  rw [InjSurjStruct, Submodule.comap_map_eq, Submodule.map_sup, InjSurjStruct, Submodule.comap_bot]

theorem matrix_eq_lem_2522 (hq : Function.Surjective q) (S T : Submodule R Q) :
    InjSurjStruct j q (S ⊔ T) = InjSurjStruct j q S ⊔ InjSurjStruct j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, submodule_surj_eq_lem_2, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem submodule_surj_eq_lem_6 (Z : Submodule R Y) : InjSurjStruct j q ((Z.comap j).map q) = Z ⊓ InjSurjStruct j q ⊤ ⊔ InjSurjStruct j q ⊥ := by
  rw [submodule_surj_eq_lem_2, Submodule.map_comap_eq, inf_comm, InjSurjStruct, InjSurjStruct, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem core_arithmetic_eq_of_matrix_lem_280 (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : InjSurjStruct j' q' (S.map a) = (InjSurjStruct j q S).map c ⊔ InjSurjStruct j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, submodule_surj_eq_lem_2, ← Submodule.map_comp, ← hcb, Submodule.map_comp, InjSurjStruct, InjSurjStruct]

theorem matrix_linear_eq_of_submodule_inj_lem (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : InjSurjStruct j q (S.comap a) = (InjSurjStruct j' q' S).comap c ⊓ InjSurjStruct j q ⊤ := by
  have preimage : (S.comap a).comap q = ((InjSurjStruct j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, InjSurjStruct,
      Submodule.comap_map_eq_of_injective hj']
  rw [InjSurjStruct, preimage, Submodule.map_comap_eq, inf_comm, InjSurjStruct, InjSurjStruct, Submodule.comap_top, Submodule.map_top]
end Over

section ConvexMeasureNs1754
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def submoduleDef_202 (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inj_surj_eq_of_submodule_lem (A : Submodule R (κ → W)) : Function.Injective (submoduleDef_202 A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem surj_prop_lem_86 {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem matrix_linear_eq_of_matrix_lem_1426 [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : arithmeticAction Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ arithmeticAction X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_sum_iff_lem_12]

open Classical in
theorem matrix_eq_of_submodule_lem_6 [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    arithmeticAction W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ submoduleDef_202 A ι = submoduleDef_202 A ι' ∘ₗ arithmeticAction A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [matrix_sum_iff_lem_12, submoduleDef_202, Fintype.sum_prod_type, Matrix.one_apply]

theorem matrix_eq_lem_434 [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => arithmeticAction (∀ i, V i) t x k i) = arithmeticAction (V i) t fun k => x k i := by
  funext k
  simp [matrix_sum_iff_lem_12]
end ConvexMeasureNs1754

end PlacedTensorLiouville.MatrixLinearNs2622
