import Proofs.General.AuxLemmas610
import Proofs.Scheme.SchemeSheafAlgHomIff2

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376

namespace SchemeNs2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem of_scheme_lem_29 {Y : AuxNs400 k K} {X X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X} (g : X' ⟶ X) [IsIso g]
    (h : schemeAlgHomDef_14 Y f η) : schemeAlgHomDef_14 Y (g ≫ f) (η ≫ inv g) := by
  obtain ⟨ι, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

theorem of_scheme_lem_72 {X : Scheme.{0}} (t : AuxNs6572.AuxStruct71 X) :
    IsIso (t.aux_sym_535 0) := by
  have hd : t.aux_decl_44 (Nat.zero_le 0) = 𝟙 _ := by
    rw [AuxNs6572.AuxStruct71.aux_decl_44, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rw [AuxNs6572.AuxStruct71.aux_sym_535, hd]
  infer_instance

theorem aux_lem_8729 (h_step_41943 : idealDef_52) {Y : AuxNs400 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    (t : AuxNs6572.AuxStruct71 X) (hY : schemeAlgHomDef_14 Y f η) (htop : Nonempty t.top) :
    ∀ i, i ≤ t.length → ∃ (Y' : AuxNs400 k K) (η' : Spec (CommRingCat.of K) ⟶ t.auxDef_136 i),
      schemeAlgHomDef_14 Y' (t.aux_sym_535 i ≫ f) η' ∧ η' ≫ t.aux_sym_535 i = η ∧
        ∀ b', ∃ b, Y.aux_sym_7565 b ≤ Y'.aux_sym_7565 b' := by
  intro i
  induction i with
  | zero =>
    intro _
    have := of_scheme_lem_72 t
    exact ⟨Y, η ≫ inv (t.aux_sym_535 0), of_scheme_lem_29 _ hY, by simp,
      fun b' => ⟨b', le_rfl⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨h_step_24135, h_step_35128, h_step_23325, h_step_50157, hle⟩ := ih (Nat.le_of_succ_le hi)
    have aux_sym_8036 : Nonempty (t.auxDef_136 (i + 1)) := ⟨(t.aux_decl_44 hi).base htop.some⟩
    obtain ⟨Y', η', hY', aux_sym_600, hle'⟩ := scheme_alg_hom_iff_of_sheaf_lem h_step_41943 h_step_24135 (t.aux_sym_535 i ≫ f) h_step_35128
      (t.aux_sym_1013 i) (t.center i) h_step_23325 (t.fld_1324 i hi) aux_sym_8036
    have hs : t.aux_sym_1013 i ≫ t.aux_sym_535 i = t.aux_sym_535 (i + 1) :=
      t.aux_eq_lem_4611 (Nat.le_succ i)
    refine ⟨Y', η', ?_, ?_, fun b' => ?_⟩
    · rw [← hs, Category.assoc]
      exact hY'
    · rw [← hs, ← Category.assoc, aux_sym_600, h_step_50157]
    · obtain ⟨b, hb⟩ := hle' b'
      obtain ⟨b₀, hb₀⟩ := hle b
      exact ⟨b₀, hb₀.trans hb⟩

end SchemeNs2

theorem aux_lem_1282 : auxDef_8439 := by
  intro h_step_41943 k K _ _ _ Y X f η t hY htop
  exact SchemeNs2.aux_lem_8729 h_step_41943 t hY htop t.length le_rfl

end aux_sym_5167.AuxNs5459.AuxNs376
