module

public import Proofs.Submodule.SubmoduleFinset
public import Proofs.Matrix.MatrixSubmoduleLinearMapDefs

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs467
open AuxStruct26 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {c : M.aux_decl_141} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_15762 {n : ℕ} (x : Fin n → aux_sym_384 M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : AuxNs45 M) (y : ι → aux_sym_384 M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.aux_sym_7314 ∧ g.aux_sym_198 = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (aux_sym_10991 R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : AuxNs45 M := ⟨n, Fintype.card ι, T.aux_sym_254 (aux_sym_10991 R (Sum.map id e)), x⟩
  refine ⟨g, g.aux_sym_7314 ∘ e, rfl, g.aux_injective_lem_288.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [AuxNs45.aux_sym_198, ← aux_eq_lem_8272, Sum.elim_comp_map]
    rfl
  · have h := aux_eq_lem_2319 (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (aux_sym_10991 R Sum.inl)) h, Sub.aux_eq_lem_195, aux_eq_lem_16193]
    rfl

def aux_decl_760 (c : M.aux_decl_141) {α : Type} (S : M.Sub α) : Submodule R (α → aux_sym_384 M →₀ R) where
  carrier := {v | AuxNs1608 c (aux_sym_60 v S)}
  zero_mem' := aux_lem_15111.mono fun ω _ => aux_lem_378.2 (by rw [aux_lem_19101]; exact zero_mem _)
  add_mem' h h' := (AuxNs1608.aux_decl_208 h h').mono fun ω hω => aux_lem_378.2 (by rw [aux_sym_3258]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := AuxNs1608.mono h fun ω hω => aux_lem_378.2 (by rw [aux_eq_lem_10476]; exact S.1.smul_mem r hω)

theorem aux_iff_lem_987 {α : Type} {S : M.Sub α} {v : α → aux_sym_384 M →₀ R} : v ∈ aux_decl_760 c S ↔ AuxNs1608 c (aux_sym_60 v S) := Iff.rfl

theorem aux_eq_lem_14392 (A B : M.Sub ι) : aux_decl_760 c (A ⊓ B) = aux_decl_760 c A ⊓ aux_decl_760 c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨AuxNs1608.mono h fun _ hω => hω.1, AuxNs1608.mono h fun _ hω => hω.2⟩, fun h => AuxNs1608.aux_decl_208 h.1 h.2⟩

theorem comap_eq_of_matrix_lem_2 (t : Matrix κ ι R) (B : M.Sub κ) :
    aux_decl_760 c (B.aux_sym_254 t) = (aux_decl_760 c B).comap (aux_sym_47 (aux_sym_384 M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, aux_iff_lem_987, aux_iff_lem_987, eq_of_matrix_lem_343]

theorem le_of_matrix_lem_117 (t : Matrix κ ι R) (A : M.Sub ι) :
    aux_decl_760 c (A.map t) ≤ (aux_decl_760 c A).map (aux_sym_47 (aux_sym_384 M →₀ R) t) ⊔ aux_decl_760 c (⊥ : M.Sub κ) := by
  intro v aux_sym_6589
  obtain ⟨n, x, V, rfl⟩ := matrix_lem_41 v
  let T : M.Sub (Fin n ⊕ ι) := A.aux_sym_254 (aux_sym_10991 R Sum.inr) ⊓ (⊥ : M.Sub κ).aux_sym_254 (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ aux_sym_47 M.W V (a ∘ Sum.inl) - aux_sym_47 M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.aux_iff_lem_777 ?_
    rw [SetLike.mem_coe, Sub.iff_of_matrix_lem, aux_sym_573, aux_sym_7709, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, aux_sym_4336, hpre⟩ := aux_eq_lem_15762 x T
  have hg : AuxNs1608 c g.pre := AuxNs1608.mono aux_sym_6589 fun ω hω => by
    rw [aux_lem_378, eq_of_matrix_lem_230, aux_eq_lem_6340] at hω
    obtain ⟨b, hb, e⟩ := Sub.aux_sym_206.1 hω
    rw [hpre, aux_iff_lem_685]
    exact Sub.aux_iff_lem_1537.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := aux_sym_4336 ▸ hg.aux_sym_198
  refine Submodule.mem_sup.2 ⟨_, ⟨aux_decl_459 R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [aux_eq_lem_1462]
    exact ((hT _).1 hω).1
  · rw [aux_lem_378, aux_lem_20678, eq_of_matrix_lem_230, eq_of_matrix_lem_230, aux_eq_lem_6340, aux_eq_lem_6340]
    exact ((hT _).1 hω).2

def auxDef_14115 (c : M.aux_decl_141) : AuxNs2811 M (aux_sym_384 M →₀ R) where
  ψ := aux_decl_760 c
  fld_1785 := aux_eq_lem_14392
  matrix_fld_18 := comap_eq_of_matrix_lem_2
  matrix_fld_11 := le_of_matrix_lem_117

theorem aux_iff_lem_363 {A B : M.Sub ι} : aux_decl_760 c A ≤ aux_decl_760 c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v aux_sym_6589 => AuxNs1608.aux_lem_18768 aux_sym_6589 (aux_lem_350 v h)⟩
  obtain ⟨g, y, hn, hy, hyg, aux_sym_4336, hpre⟩ := aux_eq_lem_15762 (M := M) Fin.elim0 (A.aux_sym_254 (aux_sym_10991 R Sum.inr))
  have h_step_13940 : g.aux_sym_198 = pull y A := by rw [aux_sym_4336, ← aux_eq_lem_8272, Sum.elim_comp_inr]
  have hg : AuxNs1608 c g.pre := aux_lem_15111.mono fun ω _ => by
    rw [hpre, aux_iff_lem_685, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : aux_decl_459 R y ∈ aux_decl_760 c A := by rw [aux_iff_lem_987, aux_eq_lem_1462, ← h_step_13940]; exact hg.aux_sym_198
  have hB : AuxNs1608 c (pull y B) := aux_eq_lem_1462 y B ▸ aux_iff_lem_987.1 (h hA)
  exact (h_step_13940 ▸ hB.aux_lem_567 hn (aux_lem_2805 hyg B)).congr hy

theorem aux_iff_lem_1156 (M : AuxStruct26.{u} R) (c : M.aux_decl_141) : ∃ (N : AuxStruct26.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(auxDef_14115 c).aux_decl_200, (auxDef_14115 c).hom, fun _ _ => (auxDef_14115 c).aux_surjective_lem_3,
    fun _ _ _ _ => (auxDef_14115 c).aux_iff_lem_1811.trans aux_iff_lem_363⟩

end aux_sym_4249.AuxNs467
