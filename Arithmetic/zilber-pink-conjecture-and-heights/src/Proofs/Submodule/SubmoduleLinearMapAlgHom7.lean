module
public import Proofs.Measure.MeasurePolyMatrixDefs9
public import Proofs.Topology.SubalgebraFilterFinsetLe

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (O : M.Sub Unit)

def aux_sym_205 : M.W →ₗ[K] (aux_sym_10033.aux_sym_273 ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aux_surjective_lem_46 : Function.Surjective (aux_sym_205 O) := fun q => by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (O.1.comap (⊤ : M.Sub Unit).1.subtype) (q : (⊤ : M.Sub Unit).1 ⧸ O.1.comap (⊤ : M.Sub Unit).1.subtype)
  exact ⟨v (), rfl⟩

variable {O}

theorem aux_iff_lem_1485 {w : M.W} : aux_sym_205 O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem aux_eq_zero_lem_695 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Stab f O) {w : M.W} (hw : aux_sym_205 O w = 0) : aux_sym_205 O (f.1 w) = 0 :=
  aux_iff_lem_1485.2 (AuxStruct26.Sub.aux_iff_lem_16.1 hf (AuxStruct26.Sub.aux_iff_lem_152.2 ⟨_, aux_iff_lem_1485.1 hw, rfl⟩))

theorem aux_iff_lem_574 {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (aux_sym_81 ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => aux_sym_205 O (x i)) = y := by
  have spec := (aux_lem_8555 ⊤ O le_top).choose_spec ι S
  simp only [aux_eq_lem_13467, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i => aux_surjective_lem_46 O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p => x p.1).1
      ⟨fun _ => trivial, show (fun i => aux_sym_205 O (x i)) ∈ _ from funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      aux_iff_lem_1485.2 ((aux_iff_lem_857 _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p => x p.1).2 (Submodule.mem_sup_left hx)).2

theorem aux_eq_lem_12557 : aux_sym_81 ⊤ O le_top Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := aux_surjective_lem_26 ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((aux_sym_81 ⊤ O le_top Unit).monotone le_top))

theorem aux_iff_lem_1004 {S T : M.Sub Unit} : aux_sym_81 ⊤ O le_top Unit S ≤ aux_sym_81 ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h => AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_, fun h => AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := aux_iff_lem_574.1 (AuxStruct26.Sub.aux_iff_lem_16.1 h (aux_iff_lem_574.2 ⟨x, hx, rfl⟩))
    have hxt : aux_sym_205 O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, aux_iff_lem_1485.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := aux_iff_lem_574.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (AuxStruct26.Sub.aux_iff_lem_16.1 h hx)
    refine aux_iff_lem_574.2 ⟨t, ht, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (aux_iff_lem_1485 (w := o i)).2 ho, add_zero]

theorem i_sup_eq_lem_12 {J : Sort*} (A : J → M.Sub Unit) :
    aux_sym_81 ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, aux_sym_81 ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (aux_sym_81 ⊤ O le_top Unit)
      (fun X => (aux_surjective_lem_26 ⊤ O le_top Unit X).choose ⊔ O) := fun S X => by
    have h := aux_iff_lem_1004 (O := O) (S := S) (T := (aux_surjective_lem_26 ⊤ O le_top Unit X).choose)
    rwa [(aux_surjective_lem_26 ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

theorem aux_le_lem_2337 (S : M.Sub Unit) : aux_sym_3844.aux_sym_6360 (aux_sym_81 ⊤ O le_top Unit S) ≤ aux_sym_3844.aux_sym_6360 S := by
  have h₁ := aux_sym_3844.aux_le_lem_9167 (S ⊓ aux_sym_3244 fun _ : Unit => O)
  have h₂ := aux_sym_3844.aux_sym_4351.monotone (inf_le_left : (S ⊓ aux_sym_3244 fun _ : Unit => (⊤ : M.Sub Unit)) ≤ S)
  rw [aux_lem_26527]
  linarith

theorem aux_eq_lem_10353 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Stab f O) :
    ∃ g : (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25, ∀ w, g.1 (aux_sym_205 O w) = aux_sym_205 O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ => trivial
  let φ : Module.End K (aux_sym_10033.aux_sym_273 ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx => AuxStruct26.Sub.aux_iff_lem_16.1 hf (AuxStruct26.Sub.aux_iff_lem_152.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (aux_sym_205 O w) = aux_sym_205 O (f.1 w) := fun _ => rfl
  refine ⟨⟨φ, (aux_sym_81 ⊤ O le_top (Unit ⊕ Unit) (AuxStruct26.aux_sym_38 f)).1, (aux_sym_81 ⊤ O le_top (Unit ⊕ Unit) (AuxStruct26.aux_sym_38 f)).2,
    fun y => aux_iff_lem_574.trans ⟨?_, fun hy => ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    show aux_sym_205 O (x (.inr ())) = φ (aux_sym_205 O (x (.inl ())))
    rw [hφ, AuxStruct26.aux_iff_lem_50.1 hx]
  · obtain ⟨a, ha⟩ := aux_surjective_lem_46 O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => a) (fun _ => f.1 a), AuxStruct26.aux_iff_lem_50.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact ha
    · exact (hφ a).symm.trans (ha ▸ hy).symm

private theorem aux_eq_lem_6442 {g g' : (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25} (h : ∀ w, g.1 (aux_sym_205 O w) = g'.1 (aux_sym_205 O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q => by obtain ⟨w, rfl⟩ := aux_surjective_lem_46 O q; exact h w)

variable (O) in
theorem alg_hom_eq_lem_149 : ∃ Φ : subalgebraDef_32 O →ₐ[K] (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25,
    ∀ f w, (Φ f).1 (aux_sym_205 O w) = aux_sym_205 O (f.1.1 w) := by
  choose g hg using fun f : subalgebraDef_32 O => aux_eq_lem_10353 (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := aux_eq_lem_6442 fun w => by rw [hg]; rfl
            map_mul' := fun a b => aux_eq_lem_6442 fun w => by
              rw [hg]
              show _ = (g a).1 ((g b).1 (aux_sym_205 O w))
              rw [hg, hg]
              rfl
            map_zero' := aux_eq_lem_6442 fun w => by rw [hg]; exact map_zero (aux_sym_205 O)
            map_add' := fun a b => aux_eq_lem_6442 fun w => by
              rw [hg]
              show aux_sym_205 O (a.1.1 w + b.1.1 w) = (g a).1 (aux_sym_205 O w) + (g b).1 (aux_sym_205 O w)
              rw [map_add, hg, hg]
            commutes' := fun c => aux_eq_lem_6442 fun w => by
              rw [hg]; exact map_smul (aux_sym_205 O) c w }, hg⟩

variable (O) in
def algHomDef_176 : subalgebraDef_32 O →ₐ[K] (aux_sym_10033.aux_sym_273 ⊤ O le_top).toAuxStruct26.subalgebraDef_25 := (alg_hom_eq_lem_149 O).choose

theorem aux_eq_lem_15056 (f : subalgebraDef_32 O) (w : M.W) : (algHomDef_176 O f).1 (aux_sym_205 O w) = aux_sym_205 O (f.1.1 w) :=
  (alg_hom_eq_lem_149 O).choose_spec f w

theorem aux_eq_lem_9868 (f : subalgebraDef_32 O) (S : M.Sub Unit) :
    (aux_sym_81 ⊤ O le_top Unit S).linearMapDef_4 (algHomDef_176 O f) = aux_sym_81 ⊤ O le_top Unit (S.linearMapDef_4 f.1) := by
  refine AuxStruct26.Sub.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hy
    obtain ⟨x, hx, rfl⟩ := aux_iff_lem_574.1 hz
    exact aux_iff_lem_574.2 ⟨_, AuxStruct26.Sub.aux_iff_lem_152.2 ⟨x, hx, rfl⟩, funext fun i => (aux_eq_lem_15056 f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := aux_iff_lem_574.1 hy
    obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hx'
    exact AuxStruct26.Sub.aux_iff_lem_152.2 ⟨_, aux_iff_lem_574.2 ⟨x, hx, rfl⟩, funext fun i => aux_eq_lem_15056 f (x i)⟩

theorem aux_eq_lem_3774 (f : subalgebraDef_32 O) : aux_decl_375 (algHomDef_176 O f) = aux_sym_81 ⊤ O le_top Unit (aux_decl_375 f.1) := by
  unfold aux_decl_375
  rw [← aux_eq_lem_9868, aux_eq_lem_12557]

theorem aux_eq_zero_lem_970 {f : subalgebraDef_32 O} (h : aux_decl_375 f.1 ≤ O) : algHomDef_176 O f = 0 := aux_eq_lem_6442 fun w => by
  rw [aux_eq_lem_15056]
  exact aux_iff_lem_1485.2 (AuxStruct26.Sub.aux_iff_lem_16.1 h (AuxStruct26.Sub.aux_iff_lem_152.2 ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.aux_sym_2528 {f : subalgebraDef_32 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (algHomDef_176 O f) (aux_sym_81 ⊤ O le_top Unit T) := by
  show (aux_sym_81 ⊤ O le_top Unit T).linearMapDef_4 (algHomDef_176 O f) ≤ _
  rw [aux_eq_lem_9868]
  exact (aux_sym_81 ⊤ O le_top Unit).monotone h
end aux_sym_4249.aux_sym_1256
