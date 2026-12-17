import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs2114

variable {F E : Type} [Field F] [Field E] [Algebra F aux_sym_7787] [Algebra E aux_sym_7787]

def aux_sym_357 (hFE : AuxStruct101 F ≤ AuxStruct101 E) (a : F) : E := (hFE _ ⟨a, rfl⟩ : AuxStruct101 E (up a)).choose

theorem alg_hom_eq_lem_67 (hFE : AuxStruct101 F ≤ AuxStruct101 E) (a : F) :
    algebraMap E aux_sym_7787 (aux_sym_357 hFE a) = algebraMap F aux_sym_7787 a :=
  (hFE _ ⟨a, rfl⟩ : AuxStruct101 E (up a)).choose_spec

def aux_sym_240 (hFE : AuxStruct101 F ≤ AuxStruct101 E) : F →+* E where
  toFun := aux_sym_357 hFE
  map_one' := (algebraMap E aux_sym_7787).injective (by rw [alg_hom_eq_lem_67, map_one, map_one])
  map_mul' a b := (algebraMap E aux_sym_7787).injective (by
    rw [map_mul, alg_hom_eq_lem_67, alg_hom_eq_lem_67, alg_hom_eq_lem_67, map_mul])
  map_zero' := (algebraMap E aux_sym_7787).injective (by rw [alg_hom_eq_lem_67, map_zero, map_zero])
  map_add' a b := (algebraMap E aux_sym_7787).injective (by
    rw [map_add, alg_hom_eq_lem_67, alg_hom_eq_lem_67, alg_hom_eq_lem_67, map_add])

theorem aux_eq_lem_2410 (hFE : AuxStruct101 F ≤ AuxStruct101 E) (a : F) : up (aux_sym_240 hFE a) = up a := alg_hom_eq_lem_67 hFE a

end AuxNs2114

theorem AuxNs2114 : auxDef_10767 := by
  intro h_step_41414 hPL h_step_20409 h_step_19766 h_step_14043 N₀ g ε hε
  obtain ⟨A, hA⟩ := h_step_20409 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, ?_⟩
  intro F K _ _ _ _ _ _ C j h_step_48455 n P X s b V h_step_50180 h_step_45562 h_step_43819 h hh
  obtain ⟨f, Z, hf, h_step_26873, hV⟩ := h_step_43819
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f h_step_45562 hf h_step_26873
  obtain ⟨E, _, _, _, hFE, h_step_25909⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', h_step_46984, aux_sym_8976⟩ := hZ' E hFE (fun a ha => h_step_25909 a (by simp [ha])) T
  have aux_sym_10764 := hV E T (fun a ha => h_step_25909 a (by simp [ha]))
  let _ : Algebra F E := (AuxNs2114.aux_sym_240 hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := AuxNs2114.aux_eq_lem_2410 hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := h_step_41414 F E C
  obtain ⟨j', h_step_43539, h_step_19484⟩ := h_step_14043 F K C j h_step_48455 n P h_step_50180 E C' p hcomp hp
  have hXE : P.AuxNs243 E X.x := by
    intro σ hσ
    apply h_step_45562.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (h_step_19484 _).1 hXE
  have hvol := (h_step_19766 E K C' j' h_step_43539 X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have h_step_10179 : {y | P.AuxNs243 E y} = Set.range j' := Set.ext h_step_19484
  rw [h_step_10179] at h_step_46984
  have hle := hvol g f γ γ' h_step_46984
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at aux_sym_10764 aux_sym_8976
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end aux_sym_5167.AuxNs6225.aux_sym_3661
