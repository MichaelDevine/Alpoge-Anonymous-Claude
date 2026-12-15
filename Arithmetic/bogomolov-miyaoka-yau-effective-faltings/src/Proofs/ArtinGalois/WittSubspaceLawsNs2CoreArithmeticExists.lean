import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs884

variable {F E : Type} [Field F] [Field E] [Algebra F ArtinGaloisStruct462] [Algebra E ArtinGaloisStruct462]

def IsCoreArithmeticExistsPred22 (hFE : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) : E := (hFE _ ⟨a, rfl⟩ : ArtinGaloisNs846 E (up a)).choose

theorem artin_galois_eq_lem_1618 (hFE : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) :
    algebraMap E ArtinGaloisStruct462 (IsCoreArithmeticExistsPred22 hFE a) = algebraMap F ArtinGaloisStruct462 a :=
  (hFE _ ⟨a, rfl⟩ : ArtinGaloisNs846 E (up a)).choose_spec

def IsCoreArithmeticEqPred10 (hFE : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) : F →+* E where
  toFun := IsCoreArithmeticExistsPred22 hFE
  map_one' := (algebraMap E ArtinGaloisStruct462).injective (by rw [artin_galois_eq_lem_1618, map_one, map_one])
  map_mul' a b := (algebraMap E ArtinGaloisStruct462).injective (by
    rw [map_mul, artin_galois_eq_lem_1618, artin_galois_eq_lem_1618, artin_galois_eq_lem_1618, map_mul])
  map_zero' := (algebraMap E ArtinGaloisStruct462).injective (by rw [artin_galois_eq_lem_1618, map_zero, map_zero])
  map_add' a b := (algebraMap E ArtinGaloisStruct462).injective (by
    rw [map_add, artin_galois_eq_lem_1618, artin_galois_eq_lem_1618, artin_galois_eq_lem_1618, map_add])

theorem artin_galois_eq_lem_1394 (hFE : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) : up (IsCoreArithmeticEqPred10 hFE a) = up a := artin_galois_eq_lem_1618 hFE a

end ArtinGaloisNs884

theorem ArtinGaloisNs884 : IsCoreArithmeticEqPred2288 := by
  intro h_log_le_hyp_870 hPL h_step_hyp_23044 h_le_hyp_5486 h_step_hyp_15928 N₀ g ε hε
  obtain ⟨A, hA⟩ := h_step_hyp_23044 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, ?_⟩
  intro F K _ _ _ _ _ _ C j h_step_hyp_54716 n P X s b V h_step_hyp_56674 h_step_hyp_51434 h_step_hyp_49500 h hh
  obtain ⟨f, Z, hf, h_mem_hyp_2074, hV⟩ := h_step_hyp_49500
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f h_step_hyp_51434 hf h_mem_hyp_2074
  obtain ⟨E, _, _, _, hFE, h_step_hyp_29334⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', h_step_hyp_53070, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hZ' E hFE (fun a ha => h_step_hyp_29334 a (by simp [ha])) T
  have mvpoly_poly_ideal_exists_lem_42 := hV E T (fun a ha => h_step_hyp_29334 a (by simp [ha]))
  let _ : Algebra F E := (ArtinGaloisNs884.IsCoreArithmeticEqPred10 hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := ArtinGaloisNs884.artin_galois_eq_lem_1394 hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := h_log_le_hyp_870 F E C
  obtain ⟨j', h_step_hyp_49216, h_le_hyp_5416⟩ := h_step_hyp_15928 F K C j h_step_hyp_54716 n P h_step_hyp_56674 E C' p hcomp hp
  have hXE : P.WittSubspaceNs42 E X.x := by
    intro σ hσ
    apply h_step_hyp_51434.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (h_le_hyp_5416 _).1 hXE
  have hvol := (h_le_hyp_5486 E K C' j' h_step_hyp_49216 X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have h_closed_hyp_32 : {y | P.WittSubspaceNs42 E y} = Set.range j' := Set.ext h_le_hyp_5416
  rw [h_closed_hyp_32] at h_step_hyp_53070
  have hle := hvol g f γ γ' h_step_hyp_53070
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end Arithmetic2.Parshin.WittSubspaceLawsNs2
