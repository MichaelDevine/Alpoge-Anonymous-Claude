module

public import Proofs.Submodule.SubmoduleFinsetCard3
public import Proofs.Matrix.MatrixSubmoduleLinearMapDefs4

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs467
open AuxStruct26 Function Set
universe u

variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {c : M.aux_decl_141} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_15762 {n : ℕ} (x : Fin n → aux_sym_384 M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : AuxNs45 M) (y : ι → aux_sym_384 M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.aux_sym_7314 ∧ g.aux_sym_198 = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (aux_sym_10991 R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : AuxNs45 M := ⟨n, _, T.aux_sym_254 (aux_sym_10991 R (Sum.map id e)), x⟩
  refine ⟨g, g.aux_sym_7314 ∘ e, rfl, g.aux_injective_lem_288.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← aux_eq_lem_8272, Sum.elim_comp_map]
    rfl
  · show pull x ((T.aux_sym_254 (aux_sym_10991 R (Sum.map id e))).map (aux_sym_10991 R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.aux_iff_lem_1537, Sub.aux_iff_lem_777]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

def aux_decl_760 (c : M.aux_decl_141) {α : Type} (S : M.Sub α) : Submodule R (α → aux_sym_384 M →₀ R) where
  carrier := {v | AuxNs1608 c (aux_sym_60 v S)}
  zero_mem' := aux_lem_15111.mono fun ω _ => by simp [aux_lem_378, aux_lem_19101]
  add_mem' h h' := (h.aux_decl_208 h').mono fun ω ⟨h1, h2⟩ => by
    rw [aux_lem_378, aux_sym_3258]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [aux_lem_378, aux_eq_lem_10476]
    exact S.1.smul_mem r h1

theorem aux_iff_lem_987 {α : Type} {S : M.Sub α} {v : α → aux_sym_384 M →₀ R} :
    v ∈ aux_decl_760 c S ↔ AuxNs1608 c (aux_sym_60 v S) := Iff.rfl

theorem aux_eq_lem_14392 (A B : M.Sub ι) : aux_decl_760 c (A ⊓ B) = aux_decl_760 c A ⊓ aux_decl_760 c B := by
  ext v
  simp only [Submodule.mem_inf, aux_iff_lem_987, aux_sym_60, Sub.aux_eq_lem_33, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.aux_decl_208 h.2⟩

theorem comap_eq_of_matrix_lem_2 (t : Matrix κ ι R) (B : M.Sub κ) :
    aux_decl_760 c (B.aux_sym_254 t) = (aux_decl_760 c B).comap (aux_sym_47 (aux_sym_384 M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, aux_iff_lem_987, eq_of_matrix_lem_343]

private theorem aux_iff_lem_50 {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.aux_sym_254 (aux_sym_10991 R Sum.inr) ⊓ (⊥ : M.Sub κ).aux_sym_254 (t * aux_sym_10991 R Sum.inr - V * aux_sym_10991 R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ aux_sym_47 M.W t (z ∘ Sum.inr) = aux_sym_47 M.W V (z ∘ Sum.inl) := by
  simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.iff_of_matrix_lem, Sub.aux_eq_lem_65, Submodule.mem_bot, eq_of_matrix_lem_242,
    aux_eq_lem_8387, sub_eq_zero]
  rw [← aux_eq_lem_8387 (R := R) Sum.inr z, ← aux_eq_lem_8387 (R := R) Sum.inl z, aux_sym_2966, aux_sym_2966]
  rfl

theorem le_of_matrix_lem_117 (t : Matrix κ ι R) (A : M.Sub ι) :
    aux_decl_760 c (A.map t) ≤ (aux_decl_760 c A).map (aux_sym_47 (aux_sym_384 M →₀ R) t) ⊔ aux_decl_760 c (⊥ : M.Sub κ) := by
  intro v aux_sym_6589
  obtain ⟨n, x, V, rfl⟩ := matrix_lem_41 v
  obtain ⟨g, y, -, -, -, aux_sym_4336, hpre⟩ := aux_eq_lem_15762 x
    (A.aux_sym_254 (aux_sym_10991 R Sum.inr) ⊓ (⊥ : M.Sub κ).aux_sym_254 (t * aux_sym_10991 R Sum.inr - V * aux_sym_10991 R Sum.inl))
  have hg : AuxNs1608 c g.aux_sym_198 := AuxNs1608.aux_sym_198 <| hpre ▸ aux_sym_6589.mono fun ω hω => by
    rw [aux_lem_378, eq_of_matrix_lem_230, aux_eq_lem_6340, Sub.aux_sym_206] at hω
    obtain ⟨a, ha, aux_sym_7163⟩ := hω
    exact Sub.aux_iff_lem_1537.2 ⟨Sum.elim (ω ∘ x) a, (aux_iff_lem_50 t V A _).2 ⟨ha, aux_sym_7163⟩, rfl⟩
  rw [aux_sym_4336] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨aux_decl_459 R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, aux_iff_lem_987, aux_eq_lem_1462]
    exact hg.mono fun ω hω => ((aux_iff_lem_50 t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [aux_lem_378, aux_lem_20678, eq_of_matrix_lem_230, aux_eq_lem_6340, sub_eq_zero, comp_assoc] using
      ((aux_iff_lem_50 t V A _).1 (aux_iff_lem_685.1 hω)).2.symm

def auxDef_14115 (c : M.aux_decl_141) : AuxNs2811 M (aux_sym_384 M →₀ R) where
  ψ := aux_decl_760 c
  fld_1785 := aux_eq_lem_14392
  matrix_fld_18 := comap_eq_of_matrix_lem_2
  matrix_fld_11 := le_of_matrix_lem_117

theorem aux_iff_lem_363 {A B : M.Sub ι} : aux_decl_760 c A ≤ aux_decl_760 c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, aux_sym_4336, hpre⟩ := aux_eq_lem_15762 Fin.elim0 (A.aux_sym_254 (aux_sym_10991 R Sum.inr))
  have hA : pull y A = g.aux_sym_198 := by rw [aux_sym_4336, ← aux_eq_lem_8272, Sum.elim_comp_inr]
  have hg : AuxNs1608 c g.aux_sym_198 := AuxNs1608.aux_sym_198 <| hpre ▸ aux_lem_15111.mono fun ω _ =>
    aux_iff_lem_685.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v aux_sym_6589 => AuxNs1608.aux_lem_18768 aux_sym_6589 (aux_lem_350 v h)⟩
  rw [hA]
  exact AuxNs1608.aux_lem_567 hn (aux_lem_2805 hyg B) (aux_eq_lem_1462 y B ▸ h (aux_iff_lem_987.2 (by rwa [aux_eq_lem_1462, hA])))

theorem aux_iff_lem_1156 (M : AuxStruct26.{u} R) (c : M.aux_decl_141) : ∃ (N : AuxStruct26.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(auxDef_14115 c).aux_decl_200, (auxDef_14115 c).hom, fun _ _ => (auxDef_14115 c).aux_surjective_lem_3,
    fun _ _ _ _ => (auxDef_14115 c).aux_iff_lem_1811.trans aux_iff_lem_363⟩

end aux_sym_4249.AuxNs467
