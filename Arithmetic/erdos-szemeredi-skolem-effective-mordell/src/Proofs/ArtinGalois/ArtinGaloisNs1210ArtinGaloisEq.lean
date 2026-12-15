module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart20
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart69
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart4
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois1090
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart22
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart10
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart6
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois58
public import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1210

open Module NumberField

section WittSubspaceWeightsNs4

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem artin_galois_eq_lem_1156 (u φ : F) (x : Fin g → F) : sum_eq_lem_32 L (u * φ) x = u • sum_eq_lem_32 L φ x := mul_smul _ _ _

theorem matrix_linear_ne_zero_lem_174 [CharZero L] (hB : MatrixLinearRelationsNs) {φ : F} {x : Fin g → F} (hx : AlgebraicIndependent L x)
    (hφ : φ ≠ 0) : sum_eq_lem_32 L φ x ≠ 0 := by
  rw [← mul_one φ, artin_galois_eq_lem_1156]
  exact smul_ne_zero hφ ((hB L F g x).2.1.1 hx)

end WittSubspaceWeightsNs4

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F]
  {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} {g : ℕ}

theorem artin_galois_eq_lem_9022 (hc : SchemesCurvesNs520 a ψ) {h : K} {c : ArtinGaloisStruct462} (e : ψ h = algebraMap ArtinGaloisStruct462 F c) :
    ∃ l : L, algebraMap L K l = h := by
  obtain ⟨-, lin, -⟩ := hc
  have core_arithmetic_prop_lem_2006 (x : Fin 2 → K) (hx : ∀ s t : L, algebraMap L K s * x 0 + algebraMap L K t * x 1 = 0 → s = 0 ∧ t = 0)
      (s t : ArtinGaloisStruct462) (hst : algebraMap ArtinGaloisStruct462 F s * ψ (x 0) + algebraMap ArtinGaloisStruct462 F t * ψ (x 1) = 0) : s = 0 ∧ t = 0 := by
    letI : Algebra L K := (algebraMap L K).toAlgebra
    letI : Algebra ArtinGaloisStruct462 F := (algebraMap ArtinGaloisStruct462 F).toAlgebra
    have k := lin 2 x (Fintype.linearIndependent_iff.2 fun v core_arithmetic_eq_lem_15176 i => by
      rw [Fin.sum_univ_two] at core_arithmetic_eq_lem_15176
      have := hx (v 0) (v 1) core_arithmetic_eq_lem_15176
      fin_cases i
      exacts [this.1, this.2])
    have := Fintype.linearIndependent_iff.1 k ![s, t] (by rw [Fin.sum_univ_two]; exact hst)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  by_contra hn
  push_neg at hn
  have z := core_arithmetic_prop_lem_2006 ![1, h] (fun s t hst => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      exact ⟨by simpa using hst, rfl⟩
    · have t0 : algebraMap L K t ≠ 0 := by simpa using ht
      refine (hn (-s / t) ?_).elim
      rw [map_div₀, map_neg, div_eq_iff t0]
      linear_combination -hst) c (-1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, e, map_neg]
    ring)
  exact absurd z.2 (by simp)

theorem mvpoly_poly_eq_lem_366 (hM : SchemesCurvesNs386) (hc : SchemesCurvesNs520 a ψ) {φ φ' : K} {x x' : Fin g → K}
    (h : sum_eq_lem_32 L φ x = sum_eq_lem_32 L φ' x') : sum_eq_lem_32 ArtinGaloisStruct462 (ψ φ) (ψ ∘ x) = sum_eq_lem_32 ArtinGaloisStruct462 (ψ φ') (ψ ∘ x') := by
  have neg {L F : Type} [Field L] [Field F] [Algebra L F] (u : F) (y : Fin g → F) : sum_eq_lem_32 L (-u) y = -sum_eq_lem_32 L u y :=
    neg_smul _ _
  have k := (hM L K ArtinGaloisStruct462 F a ψ g 2 ![φ, -φ'] ![x, x'] hc.1).1 (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, neg, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k
  rwa [map_neg, neg, add_neg_eq_zero] at k

theorem coeff_iff_lem_76 (hB : MatrixLinearRelationsNs) (m : AbelianHeightsNs168 L K g) : m.sum_eq_lem_32 ≠ 0 :=
  matrix_linear_ne_zero_lem_174 hB m.isTranscendenceBasis.1 fun h => m.coeff_ne_zero (Subtype.ext h)

variable {φ₀ : F} {x₀ : Fin g → F}

theorem polynomial_rings_iff_lem_222 (hB : MatrixLinearRelationsNs) (hA : ArtinGaloisNs1014) (hAB : PolynomialRingsModelNs) (hS : AbelianHeightsValuesNs2) (hc : SchemesCurvesNs520 a ψ)
    (mvpoly_poly_submodule_exists_lem_6 : IsNormExistsPred48 φ₀ x₀) (m : AbelianHeightsNs168 L K g) : m.Regular2 ↔ ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧
      sum_eq_lem_32 ArtinGaloisStruct462 (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 F c * φ₀) x₀ := by
  obtain ⟨basis, norm⟩ := (hA L K g).1 m
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have base := hAB L K F a ψ hc g (m.coeff : K) (fun j => (m.coord j : K))
  have hb : LinearRecurrenceNs4 ArtinGaloisStruct462 (ψ ∘ fun j => (m.coord j : K)) := base.1.1 basis
  have hn : ψ m.coeff ≠ 0 := (map_ne_zero ψ).2 coeff_ne_zero_of_val_lem
  have arch (σ : ArtinGaloisStruct462 →+* ℂ) :
      IsCoeffEqPred6 σ (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = m.IsCoeffNormSumEqPred (σ.comp a) := by
    rw [base.2 basis coeff_ne_zero_of_val_lem σ, norm]
  constructor
  · intro r
    obtain ⟨c, e⟩ := (mvpoly_poly_submodule_exists_lem_6.2.2 _ _).1 ⟨hb, hn, fun σ => by rw [arch]; exact r _⟩
    refine ⟨c, fun c0 => matrix_linear_ne_zero_lem_174 hB hb.1 hn ?_, e⟩
    rw [e, c0, map_zero, zero_mul]
    exact zero_smul _ _
  · rintro ⟨c, c0, e⟩ s
    obtain ⟨σ, rfl⟩ := (hS L a).2.2.1 s
    rw [← arch, (mvpoly_poly_submodule_exists_lem_6.2.2 _ _).2 c hb hn e σ]
    have p := mvpoly_poly_submodule_exists_lem_6.1.2.2 σ
    refine ⟨ENNReal.mul_pos ?_ p.1.ne', ENNReal.mul_lt_top (by simp) p.2⟩
    simpa using c0

theorem artin_galois_prop_lem_940 (hB : MatrixLinearRelationsNs) (hM : SchemesCurvesNs386) (hA : ArtinGaloisNs1014) (hAB : PolynomialRingsModelNs) (hS : AbelianHeightsValuesNs2)
    (hc : SchemesCurvesNs520 a ψ) (mvpoly_poly_submodule_exists_lem_6 : IsNormExistsPred48 φ₀ x₀) {m m' : AbelianHeightsNs168 L K g} {l : L} (hl : l ≠ 0)
    (e : m.sum_eq_lem_32 = algebraMap L K l • m'.sum_eq_lem_32) (r : m'.Regular2) : m.Regular2 := by
  obtain ⟨c, c0, e'⟩ := (polynomial_rings_iff_lem_222 hB hA hAB hS hc mvpoly_poly_submodule_exists_lem_6 m').1 r
  refine (polynomial_rings_iff_lem_222 hB hA hAB hS hc mvpoly_poly_submodule_exists_lem_6 m).2 ⟨a l * c, mul_ne_zero ((map_ne_zero a).2 hl) c0, ?_⟩
  have k := mvpoly_poly_eq_lem_366 hM hc (φ := (m.coeff : K)) (φ' := algebraMap L K l * m'.coeff)
    (x := fun j => (m.coord j : K)) (x' := fun j => (m'.coord j : K)) (by rw [artin_galois_eq_lem_1156]; exact e)
  have hl' : ψ (algebraMap L K l) = algebraMap ArtinGaloisStruct462 F (a l) := RingHom.congr_fun hc.1 l
  rw [k, map_mul, hl', artin_galois_eq_lem_1156, e', ← artin_galois_eq_lem_1156, ← mul_assoc, ← map_mul]

theorem complex_analytic_eq_of_mvpoly_poly_lem (hB : MatrixLinearRelationsNs) (hM : SchemesCurvesNs386) (hA : ArtinGaloisNs1014) (hAB : PolynomialRingsModelNs) (hS : AbelianHeightsValuesNs2)
    (hc : SchemesCurvesNs520 a ψ) (mvpoly_poly_submodule_exists_lem_6 : IsNormExistsPred48 φ₀ x₀) {m m' : AbelianHeightsNs168 L K g} (r : m.Regular2)
    (r' : m'.Regular2) : ∃ l : L, l ≠ 0 ∧ m.sum_eq_lem_32 = algebraMap L K l • m'.sum_eq_lem_32 := by
  obtain ⟨c, c0, e⟩ := (polynomial_rings_iff_lem_222 hB hA hAB hS hc mvpoly_poly_submodule_exists_lem_6 m).1 r
  obtain ⟨c', h_ne_zero_hyp_170, e'⟩ := (polynomial_rings_iff_lem_222 hB hA hAB hS hc mvpoly_poly_submodule_exists_lem_6 m').1 r'
  have basis' := ((hA L K g).1 m').1
  have hne' : (m'.coeff : K) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  obtain ⟨h, hh, -⟩ := ((hB L K g fun j => (m'.coord j : K)).2.2 basis').1 m.sum_eq_lem_32
  obtain ⟨u, hu⟩ : ∃ u, h = u * m'.coeff := ⟨h / m'.coeff, (div_mul_cancel₀ h hne').symm⟩
  have k := mvpoly_poly_eq_lem_366 hM hc (φ := (m.coeff : K)) (φ' := h) (x := fun j => (m.coord j : K))
    (x' := fun j => (m'.coord j : K)) hh
  have k' : algebraMap ArtinGaloisStruct462 F c • sum_eq_lem_32 ArtinGaloisStruct462 φ₀ x₀ = (ψ u * algebraMap ArtinGaloisStruct462 F c') • sum_eq_lem_32 ArtinGaloisStruct462 φ₀ x₀ := by
    rw [← artin_galois_eq_lem_1156, ← artin_galois_eq_lem_1156, ← e, mul_assoc, artin_galois_eq_lem_1156 (ψ u), ← e', ← artin_galois_eq_lem_1156, ← map_mul, ← hu]
    exact k
  have linear_recurrence_eq_lem_500 := smul_left_injective F (matrix_linear_ne_zero_lem_174 (L := ArtinGaloisStruct462) hB mvpoly_poly_submodule_exists_lem_6.1.1.1 mvpoly_poly_submodule_exists_lem_6.1.2.1) k'
  obtain ⟨l, hl⟩ := artin_galois_eq_lem_9022 hc (h := u) (c := c / c') (by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 h_ne_zero_hyp_170), ← linear_recurrence_eq_lem_500])
  refine ⟨l, fun convexMeasureDef_642 => c0 ?_, ?_⟩
  · rw [convexMeasureDef_642, map_zero] at hl
    rw [← hl, map_zero, zero_mul] at linear_recurrence_eq_lem_500
    exact (map_eq_zero _).1 linear_recurrence_eq_lem_500
  · rw [hh, hl, hu, artin_galois_eq_lem_1156]
    rfl

theorem schemes_curves_exists_of_scheme_lem_6 (h_step_hyp_62280 : ArtinGaloisNs1702) (hc : SchemesCurvesNs520 a ψ) (S : Finset F) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : IsGalois L L')
      (_ : FiniteDimensional L L') (a' : L' →+* ArtinGaloisStruct462) (K' : Type) (_ : Field K') (_ : Algebra L' K')
      (_ : Algebra K K') (ψ' : K' →+* F), IsCompositum (algebraMap L L') (algebraMap L K) (algebraMap L' K')
        (algebraMap K K') ∧ SchemesCurvesNs520 a' ψ' ∧ (S : Set F) ⊆ Set.range ψ' := by
  obtain ⟨L₁, _, -, mvpoly_poly_tot_deg_exists_lem_18, hS⟩ := (h_step_hyp_62280 L K F a ψ hc).1 S ∅
  let L₂ := IntermediateField.normalClosure ℚ L₁ ArtinGaloisStruct462
  have le : L₁ ≤ L₂ := IntermediateField.le_normalClosure L₁
  haveI : NumberField L₂ := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L₂).injective }
  let b : L →+* L₂ := a.codRestrict L₂.toSubfield fun x => le (mvpoly_poly_tot_deg_exists_lem_18 ⟨x, rfl⟩)
  letI : Algebra L L₂ := b.toAlgebra
  have hb : (algebraMap L₂ ArtinGaloisStruct462).comp (algebraMap L L₂) = a := by ext; rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, IsCombinatoricsGraphLtPred14⟩ := (h_step_hyp_62280 L K F a ψ hc).2 L₂ (algebraMap L L₂) (algebraMap L₂ ArtinGaloisStruct462) hb
  obtain ⟨ψ', hc', -, hrange⟩ := IsCombinatoricsGraphLtPred14 K' hK'
  haveI : IsGalois L L₂ := IsGalois.tower_top_of_isGalois ℚ L L₂
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  refine ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap L₂ ArtinGaloisStruct462, K',
    inferInstance, inferInstance, inferInstance, ψ', hK', hc', fun y hy => ?_⟩
  rw [← RingHom.coe_fieldRange, hrange]
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (show (L₁ : Set ArtinGaloisStruct462) ⊆ Set.range (algebraMap L₂ ArtinGaloisStruct462) from fun z hz => ⟨⟨z, le hz⟩, rfl⟩)))
    (hS hy)

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1210

namespace Arithmetic2.AbelianHeights.Dual

open ArtinGaloisNs1210

theorem artin_galois_eq_lem_10022 : IsCoreArithmeticEqPred258 := by
  classical
  intro hB hM hA hAB hS h_step_hyp_62280 L K F _ _ _ _ _ _ a ψ hc g φ₀ x₀ mvpoly_poly_submodule_exists_lem_6
  have h_step_hyp_48978 : IsGaloisExistsPred := polynomial_rings_eq_lem_3346 polynomial_rings_eq_lem_5558
    (core_arithmetic_eq_lem_23460 artin_galois_eq_lem_452 artin_galois_eq_lem_4174) polynomial_rings_eq_lem_4588
    schemes_curves_eq_lem_2972 schemes_curves_eq_lem_3824
  obtain ⟨L', _, _, _, _, _, a', K', _, _, _, ψ', hK', hc', hsub⟩ :=
    schemes_curves_exists_of_scheme_lem_6 h_step_hyp_62280 hc (insert φ₀ (Finset.univ.image x₀))
  obtain ⟨φ₁, hφ₁⟩ := hsub (Finset.mem_insert_self _ _)
  choose x₁ hx₁ using fun j => hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₀ (Finset.mem_univ j)))
  have hx : ψ' ∘ x₁ = x₀ := funext hx₁
  have h_step_hyp_4596 : LinearRecurrenceNs4 L' x₁ := ((hAB L' K' F a' ψ' hc' g φ₁ x₁).1).2 (hx ▸ mvpoly_poly_submodule_exists_lem_6.1.1)
  have h_ne_zero_hyp_1116 : φ₁ ≠ 0 := fun h => mvpoly_poly_submodule_exists_lem_6.1.2.1 (by rw [← hφ₁, h, map_zero])
  obtain ⟨m₁, h_step_hyp_10074, h_step_hyp_6994⟩ := ((hA L' K' g).2 φ₁ x₁ h_step_hyp_4596 h_ne_zero_hyp_1116).1
  have h_step_hyp_40804 : m₁.Regular2 := (polynomial_rings_iff_lem_222 hB hA hAB hS hc' mvpoly_poly_submodule_exists_lem_6 m₁).2 ⟨1, one_ne_zero, by
    rw [map_one, one_mul, h_step_hyp_10074, hφ₁, ← hx]
    congr 1
    exact funext fun j => by simp [h_step_hyp_6994]⟩
  obtain ⟨m, h_step_hyp_18320, -⟩ := h_step_hyp_48978 g L L' K K' (algebraMap K K') hK'
    (fun _ _ r r' => complex_analytic_eq_of_mvpoly_poly_lem hB hM hA hAB hS hc' mvpoly_poly_submodule_exists_lem_6 r r')
    (fun _ _ _ convexMeasureDef_642 e r' => artin_galois_prop_lem_940 hB hM hA hAB hS hc' mvpoly_poly_submodule_exists_lem_6 convexMeasureDef_642 e r') ⟨m₁, h_step_hyp_40804⟩
    (artin_galois_eq_lem_3648 g L L' K K' (algebraMap K K') hK' ⟨m₁⟩)
  refine ⟨m, h_step_hyp_18320, fun m' => ⟨fun r' => ?_, fun ⟨l, e⟩ => ?_⟩⟩
  · obtain ⟨l, -, e⟩ := complex_analytic_eq_of_mvpoly_poly_lem hB hM hA hAB hS hc mvpoly_poly_submodule_exists_lem_6 r' h_step_hyp_18320
    exact ⟨l, e⟩
  · have convexMeasureDef_642 : l ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_smul] at e
      exact coeff_iff_lem_76 hB m' e
    exact artin_galois_prop_lem_940 hB hM hA hAB hS hc mvpoly_poly_submodule_exists_lem_6 convexMeasureDef_642 e h_step_hyp_18320

end Arithmetic2.AbelianHeights.Dual
