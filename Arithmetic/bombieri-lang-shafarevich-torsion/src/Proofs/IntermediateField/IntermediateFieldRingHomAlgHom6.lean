import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldPolyRingHomNonempty
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq2
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleIff

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2027.AuxNs4955
open IntermediateField Set GT aux_sym_9017
open aux_sym_9017.AuxNs2027 (of_alg_hom_lem_140 aux_lem_5641)
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem hom {W : Type} [Field W] [Algebra k W] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (j : W →ₐ[k] R) (b : aux_sym_7939 Ω R) (S : Finset W) :
    Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω) := by
  classical
  obtain ⟨T, t⟩ : ∃ T : Finset R, ∀ s ∈ S, j s ∈ T := ⟨S.image j, fun _ => Finset.mem_image_of_mem j⟩
  obtain ⟨φ⟩ := b T
  have l : Algebra.adjoin k (S : Set W) ≤ ((Algebra.adjoin Ω (T : Set R)).restrictScalars k).comap j := Algebra.adjoin_le fun s h => Algebra.subset_adjoin (R := Ω) (s := (T : Set R)) (t s h)
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set W) →+* Algebra.adjoin Ω (T : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(j.toRingHom.comp (algebraMap _ W)).codRestrict _ fun x => l x.2, fun c => Subtype.ext ((j.commutes c).trans (IsScalarTower.algebraMap_apply k Ω R c))⟩
  exact ⟨⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩⟩

theorem aux_sym_299 (pow : auxDef_12860) (aux_sym_6313 : intermediateFieldAlgHomDef_16) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (aux_sym_3452 : ∀ (W : Type) [Field W] [Algebra k W], auxDef_13048 k W → (∀ S : Finset W, Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω)) → Algebra.IsAlgebraic k W)
    (b : aux_sym_7939 Ω R) (g : auxDef_13048 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := aux_sym_6313 k Ω R (aux_lem_5641 b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, aux_sym_3884, al⟩ := h (n + 1) n.le_succ L ι p
  have w := aux_sym_3452 W aux_sym_3884 (hom W.val ((pow.2 Ω R g.1 (aux_lem_5641 b) L _ ι p).2.2.1 b))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem aux_sym_660 (aux_sym_6591 : AuxNs2186.auxDef_12418) (lc : AuxNs2186.aux_sym_2594) (pow : auxDef_12860) (aux_sym_6313 : intermediateFieldAlgHomDef_16) [CharZero Ω] [Algebra Ω R] {E : ℕ → ℕ} (a : AuxNs2186.AuxNs5666 Ω E) (b : aux_sym_7939 Ω R) :
    AuxNs360 Ω R ∧ ∀ C : IntermediateField Ω R, auxDef_13048 Ω C → C = ⊥ := by
  refine ⟨aux_lem_5641 b, fun C g => eq_bot_iff.2 fun x m => aux_lem_5641 b x (((aux_sym_299 (k := ℚ) pow aux_sym_6313 (fun W _ i => ?_) (of_alg_hom_lem_140 C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact fun g h => lc E W g (aux_sym_6591 E W Ω h a)

theorem _root_.AuxNs2186.AuxNs2027.aux_sym_8445 (aux_sym_6591 : AuxNs2186.auxDef_12418) (lc : AuxNs2186.aux_sym_2594) (pow : aux_sym_9017.auxDef_12860) (sub : aux_sym_9017.auxDef_6731) (aux_sym_7594 : aux_sym_9017.AuxNs6879) (aux_sym_6313 : aux_sym_9017.intermediateFieldAlgHomDef_16) : AuxNs2186.intermediateFieldSubmoduleDef_3 := by
  intro E Ω F L _ _ _ _ _ _ _ _ ac pt U hU ν _ ξ top h W gt
  obtain ⟨K, M, _, _, _, _, _, _, j, C, φ, fg, pc, hl, hφ⟩ := AuxNs4671.aux_decl_21 U hU ξ top h
  obtain ⟨j', h1, h2⟩ := AuxNs3543.alg_hom_eq_of_intermediate_field_lin_indep_lem j hl C
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨φ'⟩ : Nonempty (L →ₐ[F] adjoin F (j '' C)) := ⟨φ.codRestrict (adjoin F (j '' C)).toSubalgebra hφ⟩
  have s := aux_sym_660 aux_sym_6591 lc pow aux_sym_6313 pt pc
  have t : adjoin F (range (W.equivMap φ' : W →ₐ[F] W.map φ')) = ⊤ :=
    top_le_iff.1 fun a _ => subset_adjoin F _ ((W.equivMap φ').surjective a)
  have g' : auxDef_13048 F (W.map φ') := sub F F (W.map φ') W _ gt (AuxNs3543.aux_lem_3165 _ t gt.1) (AuxNs3543.aux_lem_24894 _ t)
  obtain ⟨C', g, le⟩ := aux_sym_7594 Ω F _ C j' ac (AuxNs3543.intermediate_field_lem_33 C fg) s.1 ⟨h1, h2⟩ _ g'
  rw [s.2 C' g] at le
  have b : adjoin F (j' '' (⊥ : IntermediateField Ω C)) ≤ ⊥ := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := mem_bot.1 ha
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω F]
    exact IntermediateField.algebraMap_mem _ _)
  refine le_bot_iff.1 fun w hw => ?_
  obtain ⟨c, e⟩ := mem_bot.1 (b (le ⟨w, hw, rfl⟩))
  exact mem_bot.2 ⟨c, φ'.injective ((φ'.commutes c).trans e)⟩

end AuxNs2186.AuxNs2027.AuxNs4955
