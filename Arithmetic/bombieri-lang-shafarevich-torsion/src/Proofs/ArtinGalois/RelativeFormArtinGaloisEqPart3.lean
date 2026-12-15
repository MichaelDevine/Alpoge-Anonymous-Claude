module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open CoreArithmeticNs2408 _root_.Arithmetic2.AbelianHeights.Dual

namespace ArtinGaloisNs1754

theorem artin_galois_eq_lem_8356 {W ι : Type} {p : W → ι → ℂ} {σ : ℂ ≃+* ℂ} {b : W} (hp : p b ≠ 0)
    (h : IsArtinGaloisExistsPred326 p σ b b) (i j : ι) : σ (p b i / p b j) = p b i / p b j := by
  obtain ⟨κ, hκ⟩ := h
  have hκ' : ∀ i, σ (p b i) = κ * p b i := fun i => by simpa using congrFun hκ i
  have h_le_hyp_5262 : κ ≠ 0 := by
    rintro rfl
    exact hp (funext fun i => by simpa using hκ' i)
  rw [map_div₀, hκ', hκ', mul_div_mul_left _ _ h_le_hyp_5262]

theorem core_arithmetic_prop_lem_1756 {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ y ∈ B, σ y = y) {b : W}
    (hp : p b ≠ 0) (hb : WittSubspaceNs60 p B b) : IsArtinGaloisExistsPred326 p σ b b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have h_step_hyp_7262 : σ (p b j) ≠ 0 := by simpa using hj
  refine ⟨σ (p b j) / p b j, funext fun i => ?_⟩
  have h := hσ _ (hb i j)
  rw [map_div₀, div_eq_div_iff h_step_hyp_7262 hj] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h

theorem artin_galois_prop_lem_2726 (hA : IsArtinGaloisExistsPred110) {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} (hB : Countable B)
    {b : W} (hp : p b ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → IsArtinGaloisExistsPred326 p σ b b) : WittSubspaceNs60 p B b :=
  fun i j => (hA B hB).2 _ fun σ hσ => artin_galois_eq_lem_8356 hp (h σ hσ) i j

theorem mvpoly_poly_card_eq_lem_6 : Countable ArtinGaloisStruct462 := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ ArtinGaloisStruct462).trans ?_
  simp

theorem artin_galois_prop_lem_2266 [Algebra ArtinGaloisStruct462 ℂ] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range t)) := by
  have := mvpoly_poly_card_eq_lem_6
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le ArtinGaloisStruct462 (Set.range t)).trans (max_le (max_le ?_ ?_) le_rfl)
  · exact Cardinal.mk_le_aleph0
  · exact (Set.finite_range t).countable.le_aleph0

theorem artin_galois_eq_lem_10026 [Algebra ArtinGaloisStruct462 ℂ] (hA : IsArtinGaloisExistsPred110) {J : Type} [Finite J] {t u : J → ℂ} (ht : AlgebraicIndependent ArtinGaloisStruct462 t)
    (hu : AlgebraicIndependent ArtinGaloisStruct462 u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap ArtinGaloisStruct462 ℂ c) = algebraMap ArtinGaloisStruct462 ℂ c) ∧ ∀ i, σ (t i) = u i := by
  set E := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range t)
  let φ := ht.aevalEquivField.symm.trans hu.aevalEquivField
  let j : E.toSubfield →+* ℂ := (IntermediateField.val _).toRingHom.comp φ.toRingHom
  have hE : Countable E.toSubfield := artin_galois_prop_lem_2266 t
  obtain ⟨σ, hσ⟩ := (hA E.toSubfield hE).1 j
  refine ⟨σ, fun c => ?_, fun i => ?_⟩
  · have := hσ ⟨_, E.algebraMap_mem c⟩
    rw [this]
    exact congrArg Subtype.val (φ.commutes c)
  · have hX : (⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) =
        ht.aevalEquivField (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have := hσ ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [this]
    change (φ ⟨t i, _⟩ : ℂ) = u i
    rw [hX]
    simp [φ, hu.aevalEquivField_algebraMap_apply_coe]

end ArtinGaloisNs1754

open ArtinGaloisNs1754

theorem artin_galois_eq_lem_5148 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred110 → IsArtinGaloisExistsPred318 := by
  intro k hA _ K _ A L _ W ι _ _ G δ n 𝒞
  obtain ⟨hex, matrix_linear_exists_lem_288, -, mvpoly_poly_coeff_eq_lem_106⟩ := k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)
  have fixed : ∀ (σ : ℂ ≃+* ℂ) (P : A.points_2 (ArtinGaloisStruct12 K)) (χ : A.SchemesCurvesStruct8 →+* ℂ), IsImage σ P P → IsArtinGaloisPropPred76 P χ → (σ : ℂ →+* ℂ).comp χ = χ := by
    rintro σ P χ ⟨h, hP⟩ hχ
    have := (mvpoly_poly_coeff_eq_lem_106 ℂ (σ : ℂ →+* ℂ) (ArtinGaloisStruct12 K) h).2 P χ hχ
    rw [hP] at this
    exact (matrix_linear_exists_lem_288 P χ hχ).2 _ this
  refine ⟨fun B hB hL => ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · intro b χ hχ hb y
    refine (hA B hB).2 _ fun σ hσ => ?_
    have hs := 𝒞.prop_fld_108 σ (fun c => hσ _ (hL c)) b b (core_arithmetic_prop_lem_1756 hσ (𝒞.combinatorics_graph_ne_zero_lem_304 b) hb)
    exact congrArg (fun ψ : A.SchemesCurvesStruct8 →+* ℂ => ψ y) (fixed σ _ χ hs hχ)
  · intro a χ hχ hB'
    refine artin_galois_prop_lem_2726 hA hB (𝒞.combinatorics_graph_ne_zero_lem_304 _) fun σ hσ => 𝒞.prop_fld_1880 σ (fun c => hσ _ (hL c)) a a ?_
    have h_eq_hyp_6534 : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => hσ _ (hB' y)
    have hK : (σ : ℂ →+* ℂ).comp (ArtinGaloisStruct12 K) = ArtinGaloisStruct12 K := by
      rw [← (matrix_linear_exists_lem_288 a χ hχ).1, ← RingHom.comp_assoc, h_eq_hyp_6534]
    refine ⟨hK, (hex χ (matrix_linear_exists_lem_288 a χ hχ).1).unique ?_ hχ⟩
    simpa [h_eq_hyp_6534] using (mvpoly_poly_coeff_eq_lem_106 ℂ (σ : ℂ →+* ℂ) (ArtinGaloisStruct12 K) hK).2 a χ hχ
  · intro b c hb hc
    refine artin_galois_prop_lem_2726 hA hB (𝒞.combinatorics_graph_ne_zero_lem_304 _) fun σ hσ => ?_
    have hF : ConvexMeasureFixedNs σ L := fun c => hσ _ (hL c)
    exact 𝒞.prop_fld_1766 σ hF b b c c (core_arithmetic_prop_lem_1756 hσ (𝒞.combinatorics_graph_ne_zero_lem_304 b) hb) (core_arithmetic_prop_lem_1756 hσ (𝒞.combinatorics_graph_ne_zero_lem_304 c) hc)
  · obtain ⟨b₀, χ₀, coeff_ne_zero_of_val_lem, hind, hχ₀⟩ := 𝒞.generic
    obtain ⟨σ, h_step_hyp_57380, hσ⟩ := artin_galois_eq_lem_10026 hA hind hu
    have hF : ConvexMeasureFixedNs σ L := fun c => h_step_hyp_57380 _
    obtain ⟨b, κ, hκ⟩ := 𝒞.prop_fld_2166 σ hF b₀
    have hκ' : ∀ i, σ (𝒞.p b₀ i) = κ * 𝒞.p b i := fun i => by simpa using congrFun hκ i
    have h_step_hyp_22660 : σ (𝒞.p b₀ (𝒞.f none)) ≠ 0 := by simpa using coeff_ne_zero_of_val_lem
    have h_le_hyp_5262 : κ ≠ 0 := fun h => h_step_hyp_22660 (by rw [hκ', h, zero_mul])
    have h_step_hyp_9938 : 𝒞.p b (𝒞.f none) ≠ 0 := fun h => h_step_hyp_22660 (by rw [hκ', h, mul_zero])
    obtain ⟨h, hP⟩ := 𝒞.prop_fld_108 σ hF b₀ b ⟨κ, hκ⟩
    refine ⟨b, (σ : ℂ →+* ℂ).comp χ₀, h_step_hyp_9938, funext fun i => ?_, ?_⟩
    · rw [← hσ i]
      simp only [ncard_supp_eq_zero_of_lin_indep_lem, artin_galois_eq_lem_56, map_div₀, hκ', mul_div_mul_left _ _ h_le_hyp_5262]
    · rw [← hP]
      exact (mvpoly_poly_coeff_eq_lem_106 ℂ (σ : ℂ →+* ℂ) (ArtinGaloisStruct12 K) h).2 _ χ₀ hχ₀

end Arithmetic2.AbelianHeights.RelativeForm
