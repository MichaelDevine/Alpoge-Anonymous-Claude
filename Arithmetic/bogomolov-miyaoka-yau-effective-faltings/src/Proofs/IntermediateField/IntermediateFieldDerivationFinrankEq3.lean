import Proofs.IntermediateField.IntermediateFieldPolyLinIndep5
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5693

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [AuxNs699 k F] [AuxNs699 k' F']

theorem alg_hom_comap_eq_lem_9 (c : AuxNs2638) (P' : aux_sym_9762 k' F') (h : ∀ f, P'.aux_decl_218 0 (algebraMap F F' f)) :
    P'.R.comap (algebraMap F F') = ⊤ := by
  ext f
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact (c.aux_sym_1768 k' F' P' _).mpr (h f)


theorem aux_iff_lem_10 (c : AuxNs2638) (hce : intermediateFieldAlgHomDef_14 k F k' F') (P : aux_sym_9762 k F) (P' : aux_sym_9762 k' F') :
    P'.R.comap (algebraMap F F') = P.R ↔ ∀ f, P'.aux_sym_61 (algebraMap F F' f) = P.aux_sym_61 f := by
  have aux_sym_7039 := c.aux_sym_3803 k F k' F' ‹_› ‹_› hce
  constructor
  · intro h
    rcases aux_sym_7039.1 P' with ⟨P0, h0, h_step_26621⟩ | hreg
    · have : P0 = P := aux_sym_9762.aux_eq_lem_15170 (h0.symm.trans h)
      subst this
      exact h_step_26621
    · exact absurd (h.symm.trans (alg_hom_comap_eq_lem_9 c P' hreg)) P.ne_top
  · intro h
    ext f
    rw [ValuationSubring.mem_comap, c.aux_sym_1768 k' F' P', c.aux_sym_1768 k F P]
    by_cases hf : f = 0
    · subst hf
      simp [aux_sym_9762.aux_decl_218]
    · have hf' : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hf
      rw [aux_sym_9762.aux_iff_lem_967 _ hf', aux_sym_9762.aux_iff_lem_967 _ hf, h f]


theorem alg_hom_eq_lem_278 (c : AuxNs2638) (hce : intermediateFieldAlgHomDef_14 k F k' F') (P' : aux_sym_9762 k' F') :
    (∃ P : aux_sym_9762 k F, ∀ f, P'.aux_sym_61 (algebraMap F F' f) = P.aux_sym_61 f) ∨
      ∀ f, P'.aux_decl_218 0 (algebraMap F F' f) := by
  rcases (c.aux_sym_3803 k F k' F' ‹_› ‹_› hce).1 P' with ⟨P0, -, h_step_26621⟩ | hreg
  · exact Or.inl ⟨P0, h_step_26621⟩
  · exact Or.inr hreg


theorem alg_hom_eq_lem_54 (c : AuxNs2638) (hce : intermediateFieldAlgHomDef_14 k F k' F') (P : aux_sym_9762 k F) :
    ∃! P' : aux_sym_9762 k' F', ∀ f, P'.aux_sym_61 (algebraMap F F' f) = P.aux_sym_61 f := by
  obtain ⟨P', hP', huniq⟩ := (c.aux_sym_3803 k F k' F' ‹_› ‹_› hce).2 P
  exact ⟨P', (aux_iff_lem_10 c hce P P').mp hP', fun Q hQ => huniq Q ((aux_iff_lem_10 c hce P Q).mpr hQ)⟩


theorem alg_hom_eq_of_lin_indep_lem (c : AuxNs2638) (hce : intermediateFieldAlgHomDef_14 k F k' F')
    (aux_sym_8385 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (algebraMap F F' ∘ v))
    (E : AuxNs84 k F) (E' : AuxNs84 k' F')
    (h1 : ∀ P P', (∀ f, P'.aux_sym_61 (algebraMap F F' f) = P.aux_sym_61 f) → E' P' = E P)
    (h2 : ∀ P', (∀ f, P'.aux_decl_218 0 (algebraMap F F' f)) → E' P' = 0) :
    aux_sym_2217 k' E' = .span k' (algebraMap F F' '' aux_sym_2217 k E) := by
  have aux_sym_7039 := c.aux_sym_3803 k F k' F' ‹_› ‹_› hce
  have := c.fld_1753 k F E
  have := c.fld_1753 k' F' E'
  have hrank := c.fld_2782 k F k' F' ‹_› ‹_› hce E E'
    (fun P P' h => h1 P P' ((aux_iff_lem_10 c hce P P').mp h))
    (fun P' h => by
      rcases aux_sym_7039.1 P' with ⟨P0, h0, -⟩ | hreg
      · exact absurd h0 (h P0)
      · exact h2 P' hreg)
  have hle : Submodule.span k' (algebraMap F F' '' aux_sym_2217 k E) ≤ aux_sym_2217 k' E' := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, c.aux_sym_3971 k' F' E']
    rw [SetLike.mem_coe, c.aux_sym_3971 k F E] at hf
    intro P'
    by_cases aux_sym_706 : f = 0
    · subst aux_sym_706
      simp [aux_sym_9762.aux_decl_218]
    have h_step_14599 : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr aux_sym_706
    rcases aux_sym_7039.1 P' with ⟨P0, -, h_step_26621⟩ | hreg
    · rw [h1 P0 P' h_step_26621, aux_sym_9762.aux_iff_lem_967 _ h_step_14599, h_step_26621]
      exact (aux_sym_9762.aux_iff_lem_967 _ aux_sym_706).mp (hf P0)
    · rw [h2 P' hreg, neg_zero]
      exact hreg f
  let b := Module.finBasis k (aux_sym_2217 k E)
  let v : Fin (Module.finrank k (aux_sym_2217 k E)) → F := fun i => (b i : F)
  have aux_sym_6589 : LinearIndependent k v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have aux_sym_2955 : ∀ (r : k) (g : F), algebraMap F F' (r • g) = algebraMap k k' r • algebraMap F F' g := by
    intro r g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have h_step_26873 : Submodule.span k' (algebraMap F F' '' aux_sym_2217 k E) =
      Submodule.span k' (Set.range (algebraMap F F' ∘ v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have h := congrArg (aux_sym_2217 k E).subtype (b.sum_repr ⟨f, hf⟩)
        rw [map_sum] at h
        simp only [map_smul, Submodule.subtype_apply] at h
        exact h.symm
      rw [SetLike.mem_coe, hsum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [aux_sym_2955]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, (b i).2, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hrank, h_step_26873, finrank_span_eq_card (aux_sym_8385 _ v aux_sym_6589), Fintype.card_fin]


theorem derivation_alg_hom_eq_lem (c : AuxNs2638) (hce : intermediateFieldAlgHomDef_14 k F k' F') (d : Derivation ℤ k k)
    (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (hl : AuxNs1031 d a)
    (hd : ∀ x, d' (algebraMap k k' x) = algebraMap k k' (d x)) :
    ∃ a' : Derivation ℤ F' F', AuxNs1031 d' a' ∧ ∀ f, a' (algebraMap F F' f) = algebraMap F F' (a f) := by
  obtain ⟨A, hA1, hA2⟩ := (c.fld_1076 k F k' F' ‹_› ‹_› hce).2 a d' d hl hd
  exact ⟨A, hA2, hA1⟩


end

end AuxNs5693

open AuxNs5693 in
theorem aux_lem_25362 : auxDef_411 := by
  intro c k F k' F' _ _ _ _ _ _ _ _ i j hij
  let : Algebra k k' := i.toAlgebra
  let : Algebra F F' := j.toAlgebra
  let : Algebra k F' := (j.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq hij.comm
  have hinj : Function.Injective (auxDef_21 k F k' F') :=
    injective_of_alg_hom_lem c.fld_1594 hij.free
  have hgen : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := hij.gen
  have hF' : AuxNs699 k' F' := of_alg_hom_lem_158 hinj hgen
  have hce : intermediateFieldAlgHomDef_14 k F k' F' :=
    ⟨hgen, fun a b h => hinj (by rwa [aux_eq_lem_14859, aux_eq_lem_14859])⟩
  have aux_sym_8385 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v →
      LinearIndependent k' (algebraMap F F' ∘ v) := fun ι v aux_sym_6589 => lin_indep_alg_hom_lem_4 hinj v aux_sym_6589
  exact ⟨hF', c.fld_2046 k F k' F' ‹_› hF' hce, fun x hx => aux_lem_4755 hinj x hx, aux_sym_8385,
    alg_hom_eq_lem_278 c hce, alg_hom_eq_lem_54 c hce, fun E E' h1 h2 => alg_hom_eq_of_lin_indep_lem c hce aux_sym_8385 E E' h1 h2,
    fun d a d' hl hd => derivation_alg_hom_eq_lem c hce d a d' hl hd⟩


end aux_sym_5167.AuxNs6291.AuxNs4657
