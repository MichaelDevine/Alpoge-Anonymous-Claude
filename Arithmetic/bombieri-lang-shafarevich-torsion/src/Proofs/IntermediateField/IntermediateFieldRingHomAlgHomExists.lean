import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomMem
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly70
import Proofs.Galois.GaloisIntermediateFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs5970
open IntermediateField GT Set
open AuxNs5946 (aux_sym_7787)

theorem aux_decl_200 (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : AuxNs15 Ω R) (aux_sym_3431 : AuxNs360 Ω R) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), aux_sym_311 Ω R₀.val ∧ AuxNs15 q Ω₀ ∧ AuxNs15 Ω₀ R₀ ∧ AuxNs360 Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, aux_sym_6904, -, top, tr⟩ := aux_sym_7871.aux_decl_209 f finite_empty
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union aux_sym_6904), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)), tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩,
    ?_, aux_sym_7871.aux_lem_24612 aux_sym_6904, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (aux_sym_3431 a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := aux_lem_16176 (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem gen (aux_sym_7649 : auxDef_12162) (sub : auxDef_6731) (down : AuxNs5791) (aux_sym_4751 : auxDef_5391) (pow : auxDef_12860) (cmp : auxDef_10406) (aux_sym_7594 : AuxNs6879) (aux_sym_6313 : intermediateFieldDef_72) (q : Type) {k Ω R : Type} [Field q] [Field k] [Field Ω] [Field R] [CharZero q]
    [Algebra q aux_sym_7787] [Algebra.IsAlgebraic q aux_sym_7787] [Algebra q k] [Algebra k Ω] [Algebra Ω R] (aux_sym_3431 : AuxNs360 Ω R) (g : auxDef_13048 Ω R) :
    ∃ n₀, ∀ n ≥ n₀, auxDef_3532 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, auxDef_13048 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  obtain ⟨Ω₀, R₀, fr, f, f₀, h_step_40872⟩ := aux_decl_200 q g.1 aux_sym_3431
  have e (x : q) : algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x) := (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm
  exact fin (q := q) (k := k) (Ω₀ := Ω₀) (R₀ := R₀) aux_sym_7649 sub down aux_sym_4751 pow aux_sym_7594 aux_sym_6313 cmp e R₀.val fr f f₀ h_step_40872 aux_sym_3431 g

theorem aux_lem_8056 : aux_sym_9017.auxDef_8082 := by
  intro aux_sym_7649 sub down aux_sym_4751 pow cmp aux_sym_7594 aux_sym_6313 k Ω R _ _ _ _ _ _ _ _ aux_sym_3431 g
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  exact gen (k := k) aux_sym_7649 sub down aux_sym_4751 pow cmp aux_sym_7594 aux_sym_6313 ℚ aux_sym_3431 g
end aux_sym_9017.AuxNs5970
