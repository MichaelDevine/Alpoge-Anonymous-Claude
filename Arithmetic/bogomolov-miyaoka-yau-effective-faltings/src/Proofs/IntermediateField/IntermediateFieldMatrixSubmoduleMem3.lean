import Proofs.IntermediateField.IntermediateFieldFinrankLinearMapExists

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace AuxNs404

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {x : K}

theorem trans (hx : AuxNs311 Ω x) (C : Sub Ω x) : Transcendental Ω C.y :=
  (transcendental_algebraMap_iff (algebraMap C.F K).injective).1 (by rw [C.hy]; exact hx.trans)

theorem fin (k : AuxStruct41) (hx : AuxNs311 Ω x) (C : Sub Ω x) : FiniteDimensional Ω⟮C.y⟯ C.F :=
  (k.aux_sym_5632.aux_sym_5160 Ω C.F C.y fun c hc => trans hx C (hc ▸ isAlgebraic_algebraMap c)).1

theorem aux_sym_217 (k : AuxStruct41) (hx : AuxNs311 Ω x) (T : Finset K) : ∃ N : AuxNs345 Ω x, AuxNs699 Ω N.1 ∧ ∀ a ∈ T, a ∈ N.1 := by
  obtain ⟨N, -, h, -⟩ := (k.aux_sym_5298 hx).level AuxNs345.aux_decl_417 T
  exact ⟨N, ((k.aux_sym_5298 hx).aux_sym_7738 N).1, h⟩

theorem aux_sym_1281 (k : AuxStruct41) (hx : AuxNs311 Ω x) (C : Sub Ω x) : ∃ T : Finset K, ∀ N : AuxNs345 Ω x, (∀ a ∈ T, a ∈ N.1) →
    ∀ a, algebraMap C.F K a ∈ N.1 := by
  obtain ⟨T, hT⟩ := (fin k hx C).fg_top
  refine ⟨T.image (algebraMap C.F K), fun N h a => ?_⟩
  have ha : a ∈ Submodule.span Ω⟮C.y⟯ (T : Set C.F) := hT ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h _ (Finset.mem_image_of_mem _ ha)
  | zero => simp
  | add a a' _ _ h1 h2 => exact map_add (algebraMap C.F K) a a' ▸ add_mem h1 h2
  | smul c a _ h1 =>
    have h2 : algebraMap C.F K c ∈ Ω⟮x⟯ := by
      have := IntermediateField.adjoin_map Ω {C.y} (IsScalarTower.toAlgHom Ω C.F K)
      rw [Set.image_singleton, IsScalarTower.coe_toAlgHom', C.hy] at this
      exact this.le ⟨c, c.2, rfl⟩
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.1.algebraMap_mem ⟨_, h2⟩) h1

def aux_sym_60 (N : AuxNs345 Ω x) (h : AuxNs699 Ω N.1) : Sub Ω x :=
  @Sub.mk Ω K _ _ _ x N.1 _ _ _ (.of_algebraMap_eq fun _ => rfl) h ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl

def aux_sym_362 (N : AuxNs345 Ω x) (h : AuxNs699 Ω N.1) (C : Sub Ω x) (hC : ∀ a, algebraMap C.F K a ∈ N.1) :
    C.F →ₐ[Ω] (aux_sym_60 N h).F :=
  { (algebraMap C.F K).codRestrict N.1 hC with
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply Ω C.F K c).symm }

end AuxNs404

theorem aux_sym_3126 : auxDef_2368 := by
  intro k Ω K _ _ _ x hx
  refine ⟨?_, fun C => ⟨AuxNs404.trans hx C, ?_⟩, fun C₁ C₂ T => ?_⟩
  · obtain ⟨N, h, -⟩ := AuxNs404.aux_sym_217 k hx ∅
    exact ⟨AuxNs404.aux_sym_60 N h⟩
  · have := AuxNs404.fin k hx C
    exact finrank_pos
  obtain ⟨T₁, h₁⟩ := AuxNs404.aux_sym_1281 k hx C₁
  obtain ⟨T₂, h₂⟩ := AuxNs404.aux_sym_1281 k hx C₂
  obtain ⟨N, h, hN⟩ := AuxNs404.aux_sym_217 k hx (T ∪ (T₁ ∪ T₂))
  exact ⟨AuxNs404.aux_sym_60 N h, AuxNs404.aux_sym_362 N h C₁ (h₁ N fun a ha => hN a (by simp [ha])),
    AuxNs404.aux_sym_362 N h C₂ (h₂ N fun a ha => hN a (by simp [ha])), fun a ha => ⟨⟨a, hN a (by simp [ha])⟩, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

end aux_sym_5167.AuxNs6225.Inter
