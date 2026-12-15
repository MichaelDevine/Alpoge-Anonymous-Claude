import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace MatrixLinearNs1118

variable {F E : Type} [Field F] [Field E] [Algebra F ArtinGaloisStruct462] [Algebra E ArtinGaloisStruct462]

def pull (h : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) : E := Classical.choose (h (up a) ⟨a, rfl⟩)

lemma schemes_curves_eq_of_inj_lem_4 (h : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) :
    algebraMap E ArtinGaloisStruct462 (pull h a) = algebraMap F ArtinGaloisStruct462 a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def IsCoreArithmeticEqPred10 (h : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) : F →+* E where
  toFun := pull h
  map_one' := (algebraMap E ArtinGaloisStruct462).injective (by rw [schemes_curves_eq_of_inj_lem_4, map_one, map_one])
  map_mul' a b := (algebraMap E ArtinGaloisStruct462).injective <| by
    rw [schemes_curves_eq_of_inj_lem_4, map_mul, map_mul, schemes_curves_eq_of_inj_lem_4, schemes_curves_eq_of_inj_lem_4]
  map_zero' := (algebraMap E ArtinGaloisStruct462).injective (by rw [schemes_curves_eq_of_inj_lem_4, map_zero, map_zero])
  map_add' a b := (algebraMap E ArtinGaloisStruct462).injective <| by
    rw [schemes_curves_eq_of_inj_lem_4, map_add, map_add, schemes_curves_eq_of_inj_lem_4, schemes_curves_eq_of_inj_lem_4]

lemma artin_galois_eq_lem_1394 (h : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) : algebraMap E ArtinGaloisStruct462 (IsCoreArithmeticEqPred10 h a) = algebraMap F ArtinGaloisStruct462 a :=
  schemes_curves_eq_of_inj_lem_4 h a

end MatrixLinearNs1118

theorem MatrixLinearNs1118 : IsWittSubspaceEqPred824 := by
  intro val_fld_4704 h_log_le_hyp_870 hPL h_le_hyp_4390 h_step_hyp_51434 hUp h_le_hyp_5486 h_ne_zero_hyp_1314 h_exists_hyp_322 h_step_hyp_15928 F _ _ C m hg hm
  obtain ⟨n, z, G, hG⟩ := h_ne_zero_hyp_1314 F C
  obtain ⟨K, _, _, _, _, j, P, h_step_hyp_54716, -, -, -, log_height_finrank_le_lem_62⟩ := h_exists_hyp_322 F C n z G hG
  obtain ⟨X, s, N₀, b, h_step_hyp_59480⟩ := h_step_hyp_51434 F K n P
  obtain ⟨B, hB⟩ := hUp F K n P X s N₀ m b h_step_hyp_59480 hm
  have key : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E ArtinGaloisStruct462]
      (C' : SmoothCurve E) (p : C'.X ⟶ C.X), (∀ a : F, up (algebraMap F E a) = up a) →
      IsSchemesCurvesEqPred p →
      ∃ j' : C'.field →+* K, (∀ y, P.WittSubspaceNs42 E y ↔ y ∈ Set.range j') ∧
        IsInfPlaceMatrixLePred E (Set.range j') X m (finrank ℚ E * B) ∧
        ∀ h, IsPrimeLePred60 C' m h ↔ IsInfPlaceMatrixLePred E (Set.range j') X m h := by
    intro E _ _ _ _ C' p hcomp hp
    obtain ⟨j', hL', hR'⟩ := h_step_hyp_15928 F K C j h_step_hyp_54716 n P log_height_finrank_le_lem_62 E C' p hcomp hp
    have hFE : ∀ y, P.WittSubspaceNs42 F y → y ∈ Set.range j' := fun y hy =>
      (hR' y).1 (fun γ _ => hy γ (fun a => γ.commutes a))
    exact ⟨j', hR', hB E C' j' hL' hFE, fun h => h_le_hyp_5486 E K C' j' hL' X m h (hFE _ h_step_hyp_59480.rat) hm⟩
  refine ⟨⟨finrank ℚ F * B, fun E _ _ _ C' p hp => ?_⟩, ?_⟩
  · have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let ι : E →ₐ[F] ArtinGaloisStruct462 := IsAlgClosed.lift
    let _ : Algebra E ArtinGaloisStruct462 := ι.toRingHom.toAlgebra
    obtain ⟨j', -, hvol, hiff⟩ := key E C' p (fun a => ι.commutes a) hp
    have hd : (finrank F E : ℝ) * (finrank ℚ F * B) = finrank ℚ E * B := by
      rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
    rw [hd]
    exact (hiff _).2 hvol
  · obtain ⟨r, f, h_lin_indep_hyp_64, h_step_hyp_57056⟩ : ∃ (r : ℕ) (f : Fin r → K), LinearIndependent ArtinGaloisStruct462 f ∧
        Submodule.span ArtinGaloisStruct462 (Set.range f) = X.R m 0 := by
      have : FiniteDimensional ArtinGaloisStruct462 (X.R m 0) := val_fld_4704.val_fld_3990 ArtinGaloisStruct462 K _
      let bs := Module.finBasis ArtinGaloisStruct462 (X.R m 0)
      refine ⟨_, fun i => (bs i : K), bs.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
      have : Set.range (fun i => (bs i : K)) = (X.R m 0).subtype '' Set.range bs := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨A, hA⟩ := h_le_hyp_4390 N₀ (m * N₀ ^ 2 + N₀) m r 1 one_pos le_rfl hm
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := hA F K n P X s b f h_step_hyp_59480 h_lin_indep_hyp_64 h_step_hyp_57056
    obtain ⟨E, _, _, _, hFE, h_step_hyp_29334⟩ := (hPL.plain F).2.1 Z
    obtain ⟨T, -⟩ := hPL.ext E
    obtain ⟨γ, γ', h_step_hyp_39440, -⟩ := IsConvexMeasureExistsPred82 E hFE h_step_hyp_29334 T
    let _ : Algebra F E := (MatrixLinearNs1118.IsCoreArithmeticEqPred10 hFE).toAlgebra
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    obtain ⟨⟨C', p, hp⟩, -⟩ := h_log_le_hyp_870 F E C
    obtain ⟨j', hR', -, hiff⟩ := key E C' p (fun a => MatrixLinearNs1118.artin_galois_eq_lem_1394 hFE a) hp
    have h_closed_hyp_32 : {y | P.WittSubspaceNs42 E y} = Set.range j' := Set.ext hR'
    rw [h_closed_hyp_32] at h_step_hyp_39440
    obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ h ∈ polynomial_rings_prop_of_finrank_lem C m, V ≤ (finrank F E : ℝ) * h :=
      ⟨_, fun h hh => (hiff _).1 (hh E C' p hp) r f γ γ' h_step_hyp_39440⟩
    have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨V / finrank F E, fun h hh => ?_⟩
    rw [div_le_iff₀ hpos, mul_comm]
    exact hV h hh

end Arithmetic2.Parshin.WittSubspaceLawsNs2
