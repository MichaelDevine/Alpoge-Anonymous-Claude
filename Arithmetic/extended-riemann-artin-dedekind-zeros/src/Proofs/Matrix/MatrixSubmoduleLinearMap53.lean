module

public import Proofs.Measure.MeasureMatrixSubmodule12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6161
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y']
  [Module R Y'] [AddCommGroup Q'] [Module R Q']

def aux_sym_325 (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem aux_lem_1127 (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    aux_sym_325 j q S ≤ aux_sym_325 j q T ↔ S ≤ T :=
  (Submodule.map_le_map_iff_of_injective hj _ _).trans
    (Submodule.comap_le_comap_iff_of_surjective hq)

theorem aux_eq_lem_12681 (hj : Function.Injective j) (S T : Submodule R Q) :
    aux_sym_325 j q (S ⊓ T) = aux_sym_325 j q S ⊓ aux_sym_325 j q T := by
  simp only [aux_sym_325, Submodule.comap_inf]
  exact Submodule.map_inf _ hj

theorem eq_of_submodule_lem_26 (Z : Submodule R X) : aux_sym_325 j q (Z.map q) = Z.map j ⊔ aux_sym_325 j q ⊥ := by
  simp only [aux_sym_325, Submodule.comap_map_eq, Submodule.map_sup, Submodule.comap_bot]

theorem aux_eq_lem_13751 (hq : Function.Surjective q) (S T : Submodule R Q) :
    aux_sym_325 j q (S ⊔ T) = aux_sym_325 j q S ⊔ aux_sym_325 j q T := by
  rw [← Submodule.map_sup_comap_of_surjective hq S T, eq_of_submodule_lem_26, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem comap_eq_of_submodule_lem (Z : Submodule R Y) :
    aux_sym_325 j q ((Z.comap j).map q) = Z ⊓ aux_sym_325 j q ⊤ ⊔ aux_sym_325 j q ⊥ := by
  rw [eq_of_submodule_lem_26, Submodule.map_comap_eq, inf_comm]
  simp only [aux_sym_325, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem aux_lem_9703 (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : aux_sym_325 j' q' (S.map a) = (aux_sym_325 j q S).map c ⊔ aux_sym_325 j' q' ⊥ := by
  have hS : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp,
      Submodule.map_comap_eq_of_surjective hq]
  rw [hS, eq_of_submodule_lem_26, ← Submodule.map_comp, ← hcb, Submodule.map_comp]
  rfl

theorem aux_eq_lem_4905 (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b)
    (hcb : c ∘ₗ j = j' ∘ₗ b) (S : Submodule R Q') :
    aux_sym_325 j q (S.comap a) = (aux_sym_325 j' q' S).comap c ⊓ aux_sym_325 j q ⊤ := by
  ext y
  simp only [aux_sym_325, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top,
    true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    exact ⟨⟨b x, by rw [← h1]; exact hx, h2.symm⟩, x, rfl⟩
  · rintro ⟨⟨z, hz, aux_sym_1439⟩, x, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    obtain rfl : z = b x := hj' (aux_sym_1439.trans h2)
    exact ⟨x, by rw [h1]; exact hz, rfl⟩
end Over

section AuxNs5479
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def submoduleLinearMapDef_9 (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_of_submodule_lem_2 (A : Submodule R (κ → W)) : Function.Injective (submoduleLinearMapDef_9 A ι) :=
  fun _ _ h => funext fun i => Subtype.ext (funext fun k => congrFun h (i, k))

theorem surjective_of_linear_map_lem {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] {q : X →ₗ[R] Q} (hq : Function.Surjective q) :
    Function.Surjective (q.compLeft ι) :=
  fun g => ⟨fun i => (hq (g i)).choose, funext fun i => (hq (g i)).choose_spec⟩

theorem eq_of_matrix_linear_map_lem_20 [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] (q : X →ₗ[R] Q) (t : Matrix ι' ι R) :
    aux_sym_47 Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ aux_sym_47 X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  show ∑ i, t k i • q (x i) = q (∑ i, t k i • x i)
  simp [map_sum]

open Classical in
theorem matrix_of_submodule_lem [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    aux_sym_47 W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ submoduleLinearMapDef_9 A ι =
      submoduleLinearMapDef_9 A ι' ∘ₗ aux_sym_47 A t := by
  refine LinearMap.ext fun y => funext fun p => ?_
  obtain ⟨i', k⟩ := p
  simp [aux_sym_9294, submoduleLinearMapDef_9, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_apply]

theorem aux_eq_lem_2388 [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => aux_sym_47 (∀ i, V i) t x k i) = aux_sym_47 (V i) t fun k => x k i := by
  funext k
  simp [aux_sym_9294, Finset.sum_apply]
end AuxNs5479

end aux_sym_4249.AuxNs6161
