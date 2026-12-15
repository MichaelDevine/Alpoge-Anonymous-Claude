import Proofs.ArtinGalois.ArtinGaloisNs2612ArtinGalois6
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2612

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [MatrixLinearNs232 k F] [MatrixLinearNs232 k' F']

theorem matrix_linear_eq_lem_12072 (c : LinearRecurrenceNs64) (P' : Place k' F') (h : ∀ f, P'.suppSumProdDef 0 (algebraMap F F' f)) :
    P'.R.comap (algebraMap F F') = ⊤ := by
  ext f
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact (c.val_fld_892 k' F' P' _).mpr (h f)


theorem schemes_curves_iff_lem (c : LinearRecurrenceNs64) (hce : IsArtinGaloisPropPred114 k F k' F') (P : Place k F) (P' : Place k' F') :
    P'.R.comap (algebraMap F F') = P.R ↔ ∀ f, P'.nat_deg_exists_lem (algebraMap F F' f) = P.nat_deg_exists_lem f := by
  have matrix_linear_eq_lem_8968 := c.val_fld_2250 k F k' F' ‹_› ‹_› hce
  constructor
  · intro h
    rcases matrix_linear_eq_lem_8968.1 P' with ⟨P0, h0, h_step_hyp_30152⟩ | hreg
    · have : P0 = P := Place.matrix_linear_eq_lem_12806 (h0.symm.trans h)
      subst this
      exact h_step_hyp_30152
    · exact absurd (h.symm.trans (matrix_linear_eq_lem_12072 c P' hreg)) P.ne_top
  · intro h
    ext f
    rw [ValuationSubring.mem_comap, c.val_fld_892 k' F' P', c.val_fld_892 k F P]
    by_cases hf : f = 0
    · subst hf
      simp [Place.suppSumProdDef]
    · have hf' : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hf
      rw [Place.matrix_linear_iff_lem_570 _ hf', Place.matrix_linear_iff_lem_570 _ hf, h f]


theorem matrix_linear_exists_lem_1070 (c : LinearRecurrenceNs64) (hce : IsArtinGaloisPropPred114 k F k' F') (P' : Place k' F') :
    (∃ P : Place k F, ∀ f, P'.nat_deg_exists_lem (algebraMap F F' f) = P.nat_deg_exists_lem f) ∨
      ∀ f, P'.suppSumProdDef 0 (algebraMap F F' f) := by
  rcases (c.val_fld_2250 k F k' F' ‹_› ‹_› hce).1 P' with ⟨P0, -, h_step_hyp_30152⟩ | hreg
  · exact Or.inl ⟨P0, h_step_hyp_30152⟩
  · exact Or.inr hreg


theorem matrix_linear_eq_lem_1918 (c : LinearRecurrenceNs64) (hce : IsArtinGaloisPropPred114 k F k' F') (P : Place k F) :
    ∃! P' : Place k' F', ∀ f, P'.nat_deg_exists_lem (algebraMap F F' f) = P.nat_deg_exists_lem f := by
  obtain ⟨P', hP', huniq⟩ := (c.val_fld_2250 k F k' F' ‹_› ‹_› hce).2 P
  exact ⟨P', (schemes_curves_iff_lem c hce P P').mp hP', fun Q hQ => huniq Q ((schemes_curves_iff_lem c hce P Q).mpr hQ)⟩


theorem matrix_linear_eq_of_lin_indep_lem_40 (c : LinearRecurrenceNs64) (hce : IsArtinGaloisPropPred114 k F k' F')
    (matrixLinearDef_1242 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (algebraMap F F' ∘ v))
    (E : SchemesCurvesNs8 k F) (E' : SchemesCurvesNs8 k' F')
    (h1 : ∀ P P', (∀ f, P'.nat_deg_exists_lem (algebraMap F F' f) = P.nat_deg_exists_lem f) → E' P' = E P)
    (h2 : ∀ P', (∀ f, P'.suppSumProdDef 0 (algebraMap F F' f)) → E' P' = 0) :
    matrixDef_200 k' E' = .span k' (algebraMap F F' '' matrixDef_200 k E) := by
  have matrix_linear_eq_lem_8968 := c.val_fld_2250 k F k' F' ‹_› ‹_› hce
  have := c.val_fld_3990 k F E
  have := c.val_fld_3990 k' F' E'
  have hrank := c.val_fld_6286 k F k' F' ‹_› ‹_› hce E E'
    (fun P P' h => h1 P P' ((schemes_curves_iff_lem c hce P P').mp h))
    (fun P' h => by
      rcases matrix_linear_eq_lem_8968.1 P' with ⟨P0, h0, -⟩ | hreg
      · exact absurd h0 (h P0)
      · exact h2 P' hreg)
  have hle : Submodule.span k' (algebraMap F F' '' matrixDef_200 k E) ≤ matrixDef_200 k' E' := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, c.val_fld_2362 k' F' E']
    rw [SetLike.mem_coe, c.val_fld_2362 k F E] at hf
    intro P'
    by_cases core_arithmetic_eq_zero_lem_46 : f = 0
    · subst core_arithmetic_eq_zero_lem_46
      simp [Place.suppSumProdDef]
    have h_ne_zero_hyp_494 : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr core_arithmetic_eq_zero_lem_46
    rcases matrix_linear_eq_lem_8968.1 P' with ⟨P0, -, h_step_hyp_30152⟩ | hreg
    · rw [h1 P0 P' h_step_hyp_30152, Place.matrix_linear_iff_lem_570 _ h_ne_zero_hyp_494, h_step_hyp_30152]
      exact (Place.matrix_linear_iff_lem_570 _ core_arithmetic_eq_zero_lem_46).mp (hf P0)
    · rw [h2 P' hreg, neg_zero]
      exact hreg f
  let b := Module.finBasis k (matrixDef_200 k E)
  let v : Fin (Module.finrank k (matrixDef_200 k E)) → F := fun i => (b i : F)
  have core_arithmetic_eq_lem_15176 : LinearIndependent k v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have supp_deg_mem_lem : ∀ (r : k) (g : F), algebraMap F F' (r • g) = algebraMap k k' r • algebraMap F F' g := by
    intro r g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have h_mem_hyp_2074 : Submodule.span k' (algebraMap F F' '' matrixDef_200 k E) =
      Submodule.span k' (Set.range (algebraMap F F' ∘ v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have h := congrArg (matrixDef_200 k E).subtype (b.sum_repr ⟨f, hf⟩)
        rw [map_sum] at h
        simp only [map_smul, Submodule.subtype_apply] at h
        exact h.symm
      rw [SetLike.mem_coe, hsum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [supp_deg_mem_lem]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, (b i).2, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hrank, h_mem_hyp_2074, finrank_span_eq_card (matrixLinearDef_1242 _ v core_arithmetic_eq_lem_15176), Fintype.card_fin]


theorem matrix_linear_eq_lem_1018 (c : LinearRecurrenceNs64) (hce : IsArtinGaloisPropPred114 k F k' F') (d : Derivation ℤ k k)
    (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (hl : ConvexMeasureNs256 d a)
    (hd : ∀ x, d' (algebraMap k k' x) = algebraMap k k' (d x)) :
    ∃ a' : Derivation ℤ F' F', ConvexMeasureNs256 d' a' ∧ ∀ f, a' (algebraMap F F' f) = algebraMap F F' (a f) := by
  obtain ⟨A, hA1, hA2⟩ := (c.val_fld_2410 k F k' F' ‹_› ‹_› hce).2 a d' d hl hd
  exact ⟨A, hA2, hA1⟩


end

end ArtinGaloisNs2612

open ArtinGaloisNs2612 in
theorem matrix_linear_eq_lem_10750 : IsPolynomialRingsEqPred22 := by
  intro c k F k' F' _ _ _ _ _ _ _ _ i j hij
  let : Algebra k k' := i.toAlgebra
  let : Algebra F F' := j.toAlgebra
  let : Algebra k F' := (j.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq hij.comm
  have hinj : Function.Injective (artinGaloisDef_6 k F k' F') :=
    inj_prop_lem_16 c.val_fld_3606 hij.free
  have hgen : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := hij.gen
  have hF' : MatrixLinearNs232 k' F' := artin_galois_prop_of_inj_lem_46 hinj hgen
  have hce : IsArtinGaloisPropPred114 k F k' F' :=
    ⟨hgen, fun a b h => hinj (by rwa [artin_galois_eq_lem_9424, artin_galois_eq_lem_9424])⟩
  have matrixLinearDef_1242 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v →
      LinearIndependent k' (algebraMap F F' ∘ v) := fun ι v core_arithmetic_eq_lem_15176 => lin_indep_prop_of_inj_lem_2 hinj v core_arithmetic_eq_lem_15176
  exact ⟨hF', c.val_fld_4672 k F k' F' ‹_› hF' hce, fun x hx => artin_galois_prop_of_inj_lem_6 hinj x hx, matrixLinearDef_1242,
    matrix_linear_exists_lem_1070 c hce, matrix_linear_eq_lem_1918 c hce, fun E E' h1 h2 => matrix_linear_eq_of_lin_indep_lem_40 c hce matrixLinearDef_1242 E E' h1 h2,
    fun d a d' hl hd => matrix_linear_eq_lem_1018 c hce d a d' hl hd⟩


end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
