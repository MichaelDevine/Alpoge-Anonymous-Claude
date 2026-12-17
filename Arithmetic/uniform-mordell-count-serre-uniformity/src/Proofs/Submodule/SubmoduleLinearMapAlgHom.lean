module

public import Proofs.Measure.MeasurePolyMatrixDefs4
public import Proofs.Finset.SubalgebraFinsetIndicatorLe

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (O : M.Sub Unit)

def aux_sym_205 : M.W →ₗ[K] (aux_sym_10033.aux_sym_273 ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aux_surjective_lem_46 : Function.Surjective (aux_sym_205 O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem aux_iff_lem_1485 {w : M.W} : aux_sym_205 O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem aux_eq_zero_lem_695 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Stab f O) {w : M.W} (hw : aux_sym_205 O w = 0) : aux_sym_205 O (f.1 w) = 0 :=
  aux_iff_lem_1485.2 (hf ⟨_, aux_iff_lem_1485.1 hw, rfl⟩)

theorem aux_iff_lem_574 {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (aux_sym_81 ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => aux_sym_205 O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => aux_sym_205 O (x i)) ∈ (aux_sym_81 ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ aux_sym_3244 fun _ => O).1 := by
    have h := (aux_lem_8555 ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [aux_eq_lem_13467, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => aux_surjective_lem_46 O (y i)
    obtain rfl : (fun i => aux_sym_205 O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.aux_iff_lem_4.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, aux_iff_lem_1485.2 ((aux_iff_lem_857 _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem aux_eq_lem_12557 : aux_sym_81 ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := aux_surjective_lem_46 O (y ())
  exact aux_iff_lem_574.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem aux_iff_lem_1004 {S T : M.Sub Unit} : aux_sym_81 ⊤ O le_top Unit S ≤ aux_sym_81 ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := aux_iff_lem_574.1 (h (aux_iff_lem_574.2 ⟨x, hx, rfl⟩))
    refine Sub.aux_iff_lem_4.2 ⟨a, ha, x - a, (aux_iff_lem_1485 (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := aux_iff_lem_574.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.aux_iff_lem_4.1 (h hx)
    refine aux_iff_lem_574.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (aux_iff_lem_1485 (w := b i)).2 hb, add_zero]

theorem i_sup_eq_lem_12 {J : Sort*} (A : J → M.Sub Unit) :
    aux_sym_81 ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, aux_sym_81 ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (aux_sym_81 ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := aux_surjective_lem_26 ⊤ O le_top Unit (⨆ j, aux_sym_81 ⊤ O le_top Unit (A j))
  rw [← hT, aux_iff_lem_1004]
  exact iSup_le fun j => aux_iff_lem_1004.1 (hT ▸ le_iSup (fun j => aux_sym_81 ⊤ O le_top Unit (A j)) j)

theorem aux_le_lem_2337 (S : M.Sub Unit) : aux_sym_3844.aux_sym_6360 (aux_sym_81 ⊤ O le_top Unit S) ≤ aux_sym_3844.aux_sym_6360 S := by
  rw [aux_lem_26527, aux_eq_lem_13467, inf_top_eq]
  exact sub_le_self _ (aux_sym_3844.aux_le_lem_9167 _)

theorem aux_eq_lem_10353 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Stab f O) :
    ∃ g : (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25, ∀ w, g.1 (aux_sym_205 O w) = aux_sym_205 O (f.1 w) := by
  obtain ⟨s, hs⟩ := (aux_sym_205 O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (aux_surjective_lem_46 O))
  have key : ∀ w, (aux_sym_205 O ∘ₗ f.1 ∘ₗ s) (aux_sym_205 O w) = aux_sym_205 O (f.1 w) := fun w => by
    have h : aux_sym_205 O (s (aux_sym_205 O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using aux_eq_zero_lem_695 hf h
  refine ⟨⟨aux_sym_205 O ∘ₗ f.1 ∘ₗ s, (aux_sym_81 ⊤ O le_top _ (aux_sym_38 f)).1, (aux_sym_81 ⊤ O le_top _ (aux_sym_38 f)).2, fun y => ?_⟩, key⟩
  rw [aux_iff_lem_574]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← aux_iff_lem_50.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := aux_surjective_lem_46 O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, aux_iff_lem_50.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem aux_eq_lem_6442 {g g' : (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25} (h : ∀ w, g.1 (aux_sym_205 O w) = g'.1 (aux_sym_205 O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((aux_surjective_lem_46 O).forall.2 h))

variable (O) in
theorem alg_hom_eq_lem_149 : ∃ Φ : subalgebraDef_32 O →ₐ[K] (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25,
    ∀ f w, (Φ f).1 (aux_sym_205 O w) = aux_sym_205 O (f.1.1 w) := by
  choose φ h using fun f : subalgebraDef_32 O => aux_eq_lem_10353 f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, aux_eq_lem_6442 fun w => h 1 w⟩, fun f g => aux_eq_lem_6442 fun w => ?_⟩, aux_eq_lem_6442 fun w => ?_,
    fun f g => aux_eq_lem_6442 fun w => ?_⟩ fun c f => aux_eq_lem_6442 fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def algHomDef_176 : subalgebraDef_32 O →ₐ[K] (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25 := (alg_hom_eq_lem_149 O).choose

theorem aux_eq_lem_15056 (f : subalgebraDef_32 O) (w : M.W) : (algHomDef_176 O f).1 (aux_sym_205 O w) = aux_sym_205 O (f.1.1 w) :=
  (alg_hom_eq_lem_149 O).choose_spec f w

theorem aux_eq_lem_9868 (f : subalgebraDef_32 O) (S : M.Sub Unit) :
    (aux_sym_81 ⊤ O le_top Unit S).linearMapDef_4 (algHomDef_176 O f) = aux_sym_81 ⊤ O le_top Unit (S.linearMapDef_4 f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := aux_iff_lem_574.1 hz
    exact aux_iff_lem_574.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (aux_eq_lem_15056 f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := aux_iff_lem_574.1 hy
    exact ⟨_, aux_iff_lem_574.2 ⟨x, hx, rfl⟩, funext fun i => aux_eq_lem_15056 f _⟩

theorem aux_eq_lem_3774 (f : subalgebraDef_32 O) : aux_decl_375 (algHomDef_176 O f) = aux_sym_81 ⊤ O le_top Unit (aux_decl_375 f.1) := by
  rw [aux_decl_375, ← aux_eq_lem_12557, aux_eq_lem_9868, aux_decl_375]

theorem aux_eq_zero_lem_970 {f : subalgebraDef_32 O} (h : aux_decl_375 f.1 ≤ O) : algHomDef_176 O f = 0 :=
  aux_eq_lem_6442 fun w => (aux_eq_lem_15056 f w).trans (aux_iff_lem_1485.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.aux_sym_2528 {f : subalgebraDef_32 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (algHomDef_176 O f) (aux_sym_81 ⊤ O le_top Unit T) :=
  (aux_eq_lem_9868 f T).trans_le ((aux_sym_81 ⊤ O le_top Unit).mono h)
end aux_sym_4249.aux_sym_1256
