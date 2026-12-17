import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs2884

variable {F E : Type} [Field F] [Field E] [Algebra F aux_sym_7787] [Algebra E aux_sym_7787]

def pull (h : AuxStruct101 F ≤ AuxStruct101 E) (a : F) : E := Classical.choose (h (up a) ⟨a, rfl⟩)

lemma aux_eq_lem_925 (h : AuxStruct101 F ≤ AuxStruct101 E) (a : F) :
    algebraMap E aux_sym_7787 (pull h a) = algebraMap F aux_sym_7787 a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def aux_sym_240 (h : AuxStruct101 F ≤ AuxStruct101 E) : F →+* E where
  toFun := pull h
  map_one' := (algebraMap E aux_sym_7787).injective (by rw [aux_eq_lem_925, map_one, map_one])
  map_mul' a b := (algebraMap E aux_sym_7787).injective <| by
    rw [aux_eq_lem_925, map_mul, map_mul, aux_eq_lem_925, aux_eq_lem_925]
  map_zero' := (algebraMap E aux_sym_7787).injective (by rw [aux_eq_lem_925, map_zero, map_zero])
  map_add' a b := (algebraMap E aux_sym_7787).injective <| by
    rw [aux_eq_lem_925, map_add, map_add, aux_eq_lem_925, aux_eq_lem_925]

lemma aux_eq_lem_2410 (h : AuxStruct101 F ≤ AuxStruct101 E) (a : F) : algebraMap E aux_sym_7787 (aux_sym_240 h a) = algebraMap F aux_sym_7787 a :=
  aux_eq_lem_925 h a

end AuxNs2884

theorem AuxNs2884 : auxDef_7179 := by
  intro aux_sym_7773 h_step_41414 hPL h_step_16022 h_step_45562 hUp h_step_19766 h_step_36498 h_step_39148 h_step_14043 F _ _ C m hg hm
  obtain ⟨n, z, G, hG⟩ := h_step_36498 F C
  obtain ⟨K, _, _, _, _, j, P, h_step_48455, -, -, -, aux_sym_8683⟩ := h_step_39148 F C n z G hG
  obtain ⟨X, s, N₀, b, h_step_52623⟩ := h_step_45562 F K n P
  obtain ⟨B, hB⟩ := hUp F K n P X s N₀ m b h_step_52623 hm
  have key : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E aux_sym_7787]
      (C' : AuxNs2369 E) (p : C'.X ⟶ C.X), (∀ a : F, up (algebraMap F E a) = up a) →
      schemeAlgHomDef p →
      ∃ j' : C'.field →+* K, (∀ y, P.AuxNs243 E y ↔ y ∈ Set.range j') ∧
        placeMatrixDef E (Set.range j') X m (finrank ℚ E * B) ∧
        ∀ h, auxDef_6386 C' m h ↔ placeMatrixDef E (Set.range j') X m h := by
    intro E _ _ _ _ C' p hcomp hp
    obtain ⟨j', hL', hR'⟩ := h_step_14043 F K C j h_step_48455 n P aux_sym_8683 E C' p hcomp hp
    have hFE : ∀ y, P.AuxNs243 F y → y ∈ Set.range j' := fun y hy =>
      (hR' y).1 (fun γ _ => hy γ (fun a => γ.commutes a))
    exact ⟨j', hR', hB E C' j' hL' hFE, fun h => h_step_19766 E K C' j' hL' X m h (hFE _ h_step_52623.rat) hm⟩
  refine ⟨⟨finrank ℚ F * B, fun E _ _ _ C' p hp => ?_⟩, ?_⟩
  · have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let ι : E →ₐ[F] aux_sym_7787 := IsAlgClosed.lift
    let _ : Algebra E aux_sym_7787 := ι.toRingHom.toAlgebra
    obtain ⟨j', -, hvol, hiff⟩ := key E C' p (fun a => ι.commutes a) hp
    have hd : (finrank F E : ℝ) * (finrank ℚ F * B) = finrank ℚ E * B := by
      rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
    rw [hd]
    exact (hiff _).2 hvol
  · obtain ⟨r, f, h_step_23557, h_step_50505⟩ : ∃ (r : ℕ) (f : Fin r → K), LinearIndependent aux_sym_7787 f ∧
        Submodule.span aux_sym_7787 (Set.range f) = X.R m 0 := by
      have : FiniteDimensional aux_sym_7787 (X.R m 0) := aux_sym_7773.fld_1753 aux_sym_7787 K _
      let bs := Module.finBasis aux_sym_7787 (X.R m 0)
      refine ⟨_, fun i => (bs i : K), bs.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
      have : Set.range (fun i => (bs i : K)) = (X.R m 0).subtype '' Set.range bs := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨A, hA⟩ := h_step_16022 N₀ (m * N₀ ^ 2 + N₀) m r 1 one_pos le_rfl hm
    obtain ⟨Z, aux_sym_5944⟩ := hA F K n P X s b f h_step_52623 h_step_23557 h_step_50505
    obtain ⟨E, _, _, _, hFE, h_step_25909⟩ := (hPL.plain F).2.1 Z
    obtain ⟨T, -⟩ := hPL.ext E
    obtain ⟨γ, γ', h_step_34848, -⟩ := aux_sym_5944 E hFE h_step_25909 T
    let _ : Algebra F E := (AuxNs2884.aux_sym_240 hFE).toAlgebra
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    obtain ⟨⟨C', p, hp⟩, -⟩ := h_step_41414 F E C
    obtain ⟨j', hR', -, hiff⟩ := key E C' p (fun a => AuxNs2884.aux_eq_lem_2410 hFE a) hp
    have h_step_10179 : {y | P.AuxNs243 E y} = Set.range j' := Set.ext hR'
    rw [h_step_10179] at h_step_34848
    obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ h ∈ aux_sym_5639 C m, V ≤ (finrank F E : ℝ) * h :=
      ⟨_, fun h hh => (hiff _).1 (hh E C' p hp) r f γ γ' h_step_34848⟩
    have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨V / finrank F E, fun h hh => ?_⟩
    rw [div_le_iff₀ hpos, mul_comm]
    exact hV h hh

end aux_sym_5167.AuxNs6225.aux_sym_3661
