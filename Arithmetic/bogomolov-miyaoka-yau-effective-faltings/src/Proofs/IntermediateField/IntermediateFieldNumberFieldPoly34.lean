import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.General.AuxModule63

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661.AuxNs2630

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial aux_sym_7037
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

theorem aux_lem_23963 (h_step_41414 : AuxNs2369.algHomDef_38) (hPL : AuxNs1230) (h_step_20409 : placeMatrixFinrankDef) (h_step_19766 : auxDef_82)
    (h_step_14043 : AuxNs447) : finrankDef_58 := by
  obtain ⟨c₁, t₁, h_step_20409⟩ := h_step_20409
  refine ⟨fun p => c₁ (p.1, (p.1 + 1) ^ 2, 1, p.2.1, p.2.2), by fun_prop, fun N₀ g ε hε => ?_⟩
  obtain ⟨A, e₁, hA⟩ := h_step_20409 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, e₁, ?_⟩
  clear e₁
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

end aux_sym_5167.AuxNs6225.aux_sym_3661.AuxNs2630

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.aux_sym_3661

theorem aux_sym_5886 : auxDef_8508 := fun g l =>
  AuxNs2630.aux_lem_23963 g.change g.place l (AuxNs2431 g.aux_sym_5632 g.place g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.fld_2239 g.aux_sym_7349 g.aux_sym_8957
    g.fld_2952 (AuxNs2118 g.aux_sym_6791)) (AuxNs5182 g.aux_sym_6791 g.place)

end aux_sym_5167.aux_sym_7037
