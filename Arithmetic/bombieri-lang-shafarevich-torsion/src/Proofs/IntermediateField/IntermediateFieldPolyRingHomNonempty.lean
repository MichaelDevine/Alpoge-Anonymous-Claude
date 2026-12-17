import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2027
open IntermediateField Set GT
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem alg_hom_nonempty_of_finset_lem [Algebra k Ω] [Algebra k R] (h : aux_sym_7939 k Ω) {S : Finset R} (ψ : Algebra.adjoin k (S : Set R) →ₐ[k] Ω) : Nonempty (Algebra.adjoin k (S : Set R) →ₐ[k] k) := by
  obtain ⟨T, e⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset (R := k) S)).map ψ
  exact (h T).map fun χ => χ.comp (ψ.codRestrict _ fun x => e.ge ⟨x, trivial, rfl⟩)
theorem of_alg_hom_lem_140 [Algebra k Ω] [Algebra k R] (j : R →ₐ[k] Ω) (h : aux_sym_7939 k Ω) : aux_sym_7939 k R := fun _ => alg_hom_nonempty_of_finset_lem h (j.comp (Subalgebra.val _))
theorem aux_lem_23512 [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (a : aux_sym_7939 k Ω) (b : aux_sym_7939 Ω R) : aux_sym_7939 k R := fun S => by
  obtain ⟨φ⟩ := b S
  have m : ∀ x : Algebra.adjoin k (S : Set R), algebraMap _ R x ∈ Algebra.adjoin Ω (S : Set R) := fun x =>
    (Algebra.adjoin_le Algebra.subset_adjoin : Algebra.adjoin k (S : Set R) ≤ (Algebra.adjoin Ω (S : Set R)).restrictScalars k) x.2
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set R) →+* Algebra.adjoin Ω (S : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(algebraMap _ R).codRestrict _ m, fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)⟩
  exact alg_hom_nonempty_of_finset_lem a ⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩
theorem aux_lem_5641 [Algebra Ω R] (h : aux_sym_7939 Ω R) : AuxNs360 Ω R := fun a al => by
  obtain ⟨φ⟩ := h {a}
  obtain ⟨b, e⟩ : ∃ b : Algebra.adjoin Ω (({a} : Finset R) : Set R), (Subalgebra.val _) b = a := ⟨⟨a, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_singleton_self a))⟩, rfl⟩
  have z : Polynomial.aeval b (minpoly Ω a) = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply (Subalgebra.val _) b _).symm.trans ((congrArg (Polynomial.aeval · (minpoly Ω a)) e).trans (minpoly.aeval Ω a)))
  have r : (minpoly Ω a).IsRoot (φ b) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, z, map_zero]
  exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible al.isIntegral) r))

theorem aux_sym_299 (pow : auxDef_12860) (aux_sym_6313 : intermediateFieldAlgHomDef_16) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (aux_sym_3452 : ∀ (W : Type) [Field W] [Algebra k W], auxDef_13048 k W → aux_sym_7939 k W → Algebra.IsAlgebraic k W) (a : aux_sym_7939 k Ω) (b : aux_sym_7939 Ω R) (g : auxDef_13048 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := aux_sym_6313 k Ω R (aux_lem_5641 b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, aux_sym_3884, al⟩ := h (n + 1) n.le_succ L ι p
  have w := aux_sym_3452 W aux_sym_3884 (of_alg_hom_lem_140 W.val (aux_lem_23512 a ((pow.2 Ω R g.1 (aux_lem_5641 b) L _ ι p).2.2.1 b)))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem aux_sym_660 (pow : aux_sym_9017.auxDef_12860) (aux_sym_6313 : aux_sym_9017.intermediateFieldAlgHomDef_16) (aux_sym_3452 : aux_sym_9017.aux_sym_4553) : aux_sym_9017.intermediateFieldDef_29 := by
  intro Ω R _ _ _ _ _ a b
  refine ⟨aux_lem_5641 b, fun C g => eq_bot_iff.2 fun x m => aux_lem_5641 b x (((aux_sym_299 pow aux_sym_6313 (fun W _ i => ?_) a (of_alg_hom_lem_140 C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact aux_sym_3452 W
end aux_sym_9017.AuxNs2027
