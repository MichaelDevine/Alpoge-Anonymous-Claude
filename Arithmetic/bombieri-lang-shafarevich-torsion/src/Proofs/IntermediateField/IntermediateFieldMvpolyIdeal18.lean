import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepEqZero

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial IntermediateFieldMvpolyNs45
theorem aux_lem_29429 : AuxStruct3 → AuxStruct32 → ringHomDef_36 := by
  intro _ u N n d E R J _ _ _ _ _ G l S x D hd p Ω R' _ _ _ φ j aux_sym_3431 ⟨h1, h2, h3⟩
  let _ := φ.toAlgebra
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  let j' : R →ₐ[E] R' := ⟨j, h1⟩
  have ld := (u.aux_sym_4751.1 E Ω R' R j' p.frame.fg aux_sym_3431 ⟨h2, h3⟩).2.1
  have t := top j' p.top h2
  have x1 : (j ∘ x) l = 1 := (congrArg j p.one).trans (map_one j)
  obtain ⟨D', aux_sym_4243, -⟩ := (u.aux_sym_7649 Ω R' (t ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _) :) (Fin n) _ (aux_decl_210 j' ld p.frame.tb h3)).1
  refine ⟨D', ⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, fun f k hf => ⟨fun s => ?_, fun z => aux_decl_44 j' ld x f z (aux_decl_279 (gen (aux_sym_10091 φ G))) fun g sub q l' => ?_⟩⟩, x1, t, aux_sym_4243⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : aux_sym_123 N Ω →ₐ[Ω] R'))).2 (Set.range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' ((p.aux_sym_7162.2 _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)).trans (map_zero _))) he
    rwa [map_mul, map_pow, aeval_X, x1, one_pow, one_mul] at z
  · obtain ⟨e, he⟩ := (p.aux_sym_7162.2 g k fun α m => hf (mem_support_iff.1 (sub (mem_support_iff.2 m)))).2 q l'
    have m : map φ (X l' ^ e * g) ∈ gen (aux_sym_10091 φ G) := (Ideal.span_le (I := (gen (aux_sym_10091 φ G)).comap (map φ))).2
      (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end aux_sym_7646
