import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module

namespace ArtinGaloisNs2624

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem artin_galois_eq_lem_7838 {N : CoreArithmeticNs172 L t} {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b' b :=
  fun a ha => (h a ha).symm

theorem artin_galois_prop_lem_238 {N : CoreArithmeticNs172 L t} {b b' b'' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b')
    (h' : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b' b'') : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'' :=
  fun a ha => (h a ha).trans (h' a ha)

theorem prod_eq_lem_54 {N N' : CoreArithmeticNs172 L t} (hle : N.1 ≤ N'.1) {b b' : ArtinGaloisDefsNs6 L t}
    (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N' b b') : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' :=
  fun a ha => h a (hle ha)

theorem artin_galois_eq_lem_6012 {N : CoreArithmeticNs172 L t} {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def PolynomialRingsNs46 (N : CoreArithmeticNs172 L t) (φ : ArtinGaloisDefsNs6 L t → ℝ) : Prop :=
  ∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → φ b = φ b'

def ArtinGaloisNs1900 (N : CoreArithmeticNs172 L t) (φ : ArtinGaloisDefsNs6 L t → ℝ) : Prop :=
  ∃ s : Finset (ArtinGaloisDefsNs6 L t), ∀ b, φ b = 0 ∨ ∃ b' ∈ s, ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'

def mvpolyPolySumDef_68 (N : CoreArithmeticNs172 L t) (σ : Place L N.1 → ArtinGaloisDefsNs6 L t) (φ : ArtinGaloisDefsNs6 L t → ℝ) : ℝ :=
  ∑ᶠ P, φ (σ P) / ((σ P).tensor_liouville_prop_lem_2 N * finrank L⟮t⟯ N.1)

theorem PolynomialRingsNs46.mono {N N' : CoreArithmeticNs172 L t} (hle : N.1 ≤ N'.1) {φ : ArtinGaloisDefsNs6 L t → ℝ}
    (h : PolynomialRingsNs46 N φ) : PolynomialRingsNs46 N' φ :=
  fun b b' hs => h b b' (prod_eq_lem_54 hle hs)

theorem ArtinGaloisNs1900.add {N : CoreArithmeticNs172 L t} {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ArtinGaloisNs1900 N φ)
    (hψ : ArtinGaloisNs1900 N ψ) : ArtinGaloisNs1900 N (φ + ψ) := by
  classical
  obtain ⟨s₁, h₁⟩ := hφ
  obtain ⟨s₂, h₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun b => ?_⟩
  rcases h₁ b with h₁ | ⟨b', hb', hs⟩
  · rcases h₂ b with h₂ | ⟨b', hb', hs⟩
    · left; simp [h₁, h₂]
    · exact Or.inr ⟨b', Finset.mem_union_right _ hb', hs⟩
  · exact Or.inr ⟨b', Finset.mem_union_left _ hb', hs⟩

theorem ArtinGaloisNs1900.smul {N : CoreArithmeticNs172 L t} {φ : ArtinGaloisDefsNs6 L t → ℝ} (c : ℝ) (hφ : ArtinGaloisNs1900 N φ) :
    ArtinGaloisNs1900 N (c • φ) := by
  obtain ⟨s, h⟩ := hφ
  refine ⟨s, fun b => ?_⟩
  rcases h b with h | h
  · left; simp [h]
  · exact Or.inr h

section h_step_hyp_45244

variable {N : CoreArithmeticNs172 L t} {π : ArtinGaloisDefsNs6 L t → Place L N.1} {σ : Place L N.1 → ArtinGaloisDefsNs6 L t}

theorem fin_place_abs_le_lem (hπ : IsArtinGaloisPropPred56 N π) (hσ : ∀ P, π (σ P) = P) {φ : ArtinGaloisDefsNs6 L t → ℝ}
    (hφ : ArtinGaloisNs1900 N φ) : ∃ T : Finset (Place L N.1), ∀ P ∉ T, φ (σ P) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s.image π, fun P hP => ?_⟩
  rcases hs (σ P) with h | ⟨b', hb', h_step_hyp_50286⟩
  · exact h
  · exfalso
    apply hP
    rw [Finset.mem_image]
    exact ⟨b', hb', by rw [(hπ.2.1 b' (σ P)).mpr (artin_galois_eq_lem_7838 h_step_hyp_50286), hσ]⟩

theorem finrank_sum_mem_lem {φ : ArtinGaloisDefsNs6 L t → ℝ} (T : Finset (Place L N.1))
    (hT : ∀ P ∉ T, φ (σ P) = 0) :
    mvpolyPolySumDef_68 N σ φ = ∑ P ∈ T, φ (σ P) / ((σ P).tensor_liouville_prop_lem_2 N * finrank L⟮t⟯ N.1) := by
  unfold mvpolyPolySumDef_68
  apply finsum_eq_sum_of_support_subset
  intro P hP
  by_contra h
  exact hP (by simp only [hT P h, zero_div])

theorem artin_galois_eq_lem_1884 (hπ : IsArtinGaloisPropPred56 N π) (hσ : ∀ P, π (σ P) = P) {φ ψ : ArtinGaloisDefsNs6 L t → ℝ}
    (hφ : ArtinGaloisNs1900 N φ) (hψ : ArtinGaloisNs1900 N ψ) :
    mvpolyPolySumDef_68 N σ (φ + ψ) = mvpolyPolySumDef_68 N σ φ + mvpolyPolySumDef_68 N σ ψ := by
  classical
  obtain ⟨T₁, h₁⟩ := fin_place_abs_le_lem hπ hσ hφ
  obtain ⟨T₂, h₂⟩ := fin_place_abs_le_lem hπ hσ hψ
  have h₁' : ∀ P ∉ T₁ ∪ T₂, φ (σ P) = 0 := fun P hP =>
    h₁ P fun h => hP (Finset.mem_union_left _ h)
  have h₂' : ∀ P ∉ T₁ ∪ T₂, ψ (σ P) = 0 := fun P hP =>
    h₂ P fun h => hP (Finset.mem_union_right _ h)
  rw [finrank_sum_mem_lem _ h₁', finrank_sum_mem_lem _ h₂',
    finrank_sum_mem_lem (φ := φ + ψ) _ fun P hP => by simp [h₁' P hP, h₂' P hP],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.add_apply, add_div]

theorem artin_galois_eq_lem_10338 (hπ : IsArtinGaloisPropPred56 N π) (hσ : ∀ P, π (σ P) = P) {φ : ArtinGaloisDefsNs6 L t → ℝ} (c : ℝ)
    (hφ : ArtinGaloisNs1900 N φ) : mvpolyPolySumDef_68 N σ (c • φ) = c * mvpolyPolySumDef_68 N σ φ := by
  obtain ⟨T, hT⟩ := fin_place_abs_le_lem hπ hσ hφ
  rw [finrank_sum_mem_lem _ hT, finrank_sum_mem_lem (φ := c • φ) T fun P hP => by simp [hT P hP],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem matrix_linear_iff_lem_1026 (hM : ArtinGaloisStruct296) (hc : MatrixLinearNs232 L N.1) (hπ : IsArtinGaloisPropPred56 N π) (b : ArtinGaloisDefsNs6 L t)
    (hu : 0 < b.tensor_liouville_prop_lem_2 N) (a : N.1) : a ∈ (π b).R ↔ b.1 a ≤ 1 := by
  have := hc
  rw [hM L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [Place.suppSumProdDef]
  rw [Place.matrix_linear_iff_lem_570 _ ha]
  have h := hπ.2.2 b a
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b.1 a := by
    have : b.1 (a : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha'
    exact_mod_cast pos_iff_ne_zero.mpr this
  constructor
  · intro h0
    by_contra h1
    rw [not_le] at h1
    have hl : matrixLinearDef_900 (b.1 a) < 0 := by
      unfold matrixLinearDef_900
      exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast h1))
    rw [h] at hl
    have : (0 : ℝ) ≤ ((π b).nat_deg_exists_lem a : ℝ) := by exact_mod_cast h0
    nlinarith
  · intro h1
    have hl : 0 ≤ matrixLinearDef_900 (b.1 a) := by
      unfold matrixLinearDef_900
      exact neg_nonneg.mpr (Real.log_nonpos polynomial_rings_eq_lem_496.le (by exact_mod_cast h1))
    rw [h] at hl
    exact_mod_cast nonneg_of_mul_nonneg_left hl hu

end h_step_hyp_45244

theorem artin_galois_eq_lem_1044 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : Place k F}
    (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section CoreArithmeticNs3786

variable {N N' : CoreArithmeticNs172 L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1]
  [FiniteDimensional N.1 N'.1] {π : ArtinGaloisDefsNs6 L t → Place L N.1} {π' : ArtinGaloisDefsNs6 L t → Place L N'.1}

theorem artin_galois_eq_lem_4704 (hM : ArtinGaloisStruct296) (hc : MatrixLinearNs232 L N.1) (hc' : MatrixLinearNs232 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : IsArtinGaloisPropPred56 N π)
    (hπ' : IsArtinGaloisPropPred56 N' π') (b : ArtinGaloisDefsNs6 L t) (hu : 0 < b.tensor_liouville_prop_lem_2 N) (hu' : 0 < b.tensor_liouville_prop_lem_2 N') :
    (π' b).IsPolynomialRingsLePred N.1 = π b := by
  apply artin_galois_eq_lem_1044
  ext a
  simp only [Place.IsPolynomialRingsLePred, ValuationSubring.mem_comap]
  rw [matrix_linear_iff_lem_1026 hM hc' hπ' b hu', matrix_linear_iff_lem_1026 hM hc hπ b hu, hcoe]

theorem fin_place_log_le_lem_2 (hC : LinearRecurrenceNs64) (hc : MatrixLinearNs232 L N.1) (hc' : MatrixLinearNs232 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : IsArtinGaloisPropPred56 N π)
    (hπ' : IsArtinGaloisPropPred56 N' π') (b : ArtinGaloisDefsNs6 L t) (hu : 0 < b.tensor_liouville_prop_lem_2 N) (hu' : 0 < b.tensor_liouville_prop_lem_2 N') :
    (((π' b).matrix_linear_ne_zero_lem_412 N.1 : ℕ) : ℝ) = b.tensor_liouville_prop_lem_2 N / b.tensor_liouville_prop_lem_2 N' := by
  have := hc
  have h_subset_hyp_228 := artin_galois_eq_lem_4704 hC.val_fld_892 hc hc' hcoe hπ hπ' b hu hu'
  have h1 := hπ'.2.2 b (algebraMap N.1 N'.1 (π b).polynomial_rings_exists_lem_18)
  have h2 := hπ.2.2 b (π b).polynomial_rings_exists_lem_18
  rw [hcoe] at h1
  rw [h1, Place.matrix_linear_exists_lem_1188 _ hC.val_fld_3306] at h2
  unfold Place.matrix_linear_ne_zero_lem_412
  rw [h_subset_hyp_228]
  set z := (π' b).nat_deg_exists_lem (algebraMap N.1 N'.1 (π b).polynomial_rings_exists_lem_18)
  have hz : (z : ℝ) = b.tensor_liouville_prop_lem_2 N / b.tensor_liouville_prop_lem_2 N' := by
    rw [eq_div_iff hu'.ne', h2]
    simp
  have h_step_hyp_21172 : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [hz]; positivity
    exact_mod_cast this
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg h_step_hyp_21172]

end CoreArithmeticNs3786

theorem artin_galois_prop_of_finrank_lem_8 (hC : LinearRecurrenceNs64) (hu : ∀ (M : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), 0 < b.tensor_liouville_prop_lem_2 M)
    {N N' : CoreArithmeticNs172 L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1] [FiniteDimensional N.1 N'.1]
    (hc : MatrixLinearNs232 L N.1) (hc' : MatrixLinearNs232 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a)
    (IsPolyCoeffNatDegLePred6 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1)
    {π : ArtinGaloisDefsNs6 L t → Place L N.1} {π' : ArtinGaloisDefsNs6 L t → Place L N'.1} (hπ : IsArtinGaloisPropPred56 N π)
    (hπ' : IsArtinGaloisPropPred56 N' π') {σ : Place L N.1 → ArtinGaloisDefsNs6 L t} {σ' : Place L N'.1 → ArtinGaloisDefsNs6 L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : ArtinGaloisDefsNs6 L t → ℝ} (hfac : PolynomialRingsNs46 N φ)
    (hfin : ArtinGaloisNs1900 N φ) : mvpolyPolySumDef_68 N' σ' φ = mvpolyPolySumDef_68 N σ φ := by
  classical
  have := hc
  have := hc'
  have := N.2
  obtain ⟨T, hT⟩ := fin_place_abs_le_lem hπ hσ hfin
  choose S hS hsum using fun P : Place L N.1 => hC.val_fld_6272 L N.1 N'.1 P
  have h_subset_hyp_228 : ∀ b, (π' b).IsPolynomialRingsLePred N.1 = π b := fun b =>
    artin_galois_eq_lem_4704 hC.val_fld_892 hc hc' hcoe hπ hπ' b (hu N b) (hu N' b)
  have h_step_hyp_50286 : ∀ Q, ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (σ' Q) (σ (Q.IsPolynomialRingsLePred N.1)) := fun Q => by
    apply (hπ.2.1 _ _).mp
    rw [← h_subset_hyp_228, hσ', hσ]
  have h_abs_hyp_36 : ∀ Q, φ (σ' Q) / ((σ' Q).tensor_liouville_prop_lem_2 N' * finrank L⟮t⟯ N'.1) =
      φ (σ (Q.IsPolynomialRingsLePred N.1)) / ((σ (Q.IsPolynomialRingsLePred N.1)).tensor_liouville_prop_lem_2 N * finrank L⟮t⟯ N'.1) * Q.matrix_linear_ne_zero_lem_412 N.1 := by
    intro Q
    have hr := fin_place_log_le_lem_2 hC hc hc' hcoe hπ hπ' (σ' Q) (hu N _) (hu N' _)
    rw [hσ'] at hr
    rw [hr, hfac _ _ (h_step_hyp_50286 Q), artin_galois_eq_lem_6012 (h_step_hyp_50286 Q)]
    have h1 := (hu N (σ (Q.IsPolynomialRingsLePred N.1))).ne'
    have h2 := (hu N' (σ' Q)).ne'
    have h3 : (finrank L⟮t⟯ N'.1 : ℝ) ≠ 0 := by
      rw [IsPolyCoeffNatDegLePred6]
      have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
      have : 0 < finrank N.1 N'.1 := finrank_pos
      positivity
    field_simp
  have hdisj : (T : Set (Place L N.1)).PairwiseDisjoint S := by
    intro P _ P' _ coeff_ne_zero_of_val_lem
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact coeff_ne_zero_of_val_lem (((hS P Q).mpr hQ).symm.trans ((hS P' Q).mpr hQ'))
  have hsupp : ∀ Q ∉ T.biUnion S, φ (σ' Q) = 0 := by
    intro Q hQ
    rw [hfac _ _ (h_step_hyp_50286 Q)]
    apply hT
    intro hP
    exact hQ (Finset.mem_biUnion.mpr ⟨_, hP, (hS _ Q).mp rfl⟩)
  rw [finrank_sum_mem_lem _ hsupp, finrank_sum_mem_lem _ hT, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : ∀ Q ∈ S P, Q.IsPolynomialRingsLePred N.1 = P := fun Q hQ => (hS P Q).mpr hQ
  rw [Finset.sum_congr rfl fun Q hQ' => by rw [h_abs_hyp_36 Q, hQ Q hQ'], ← Finset.mul_sum]
  have hs : (∑ Q ∈ S P, (Q.matrix_linear_ne_zero_lem_412 N.1 : ℝ)) = finrank N.1 N'.1 := by exact_mod_cast hsum P
  rw [hs, IsPolyCoeffNatDegLePred6]
  have h1 := (hu N (σ P)).ne'
  have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
  have : 0 < finrank N.1 N'.1 := finrank_pos
  field_simp

theorem artin_galois_eq_lem_10516 (hC : LinearRecurrenceNs64) (hu : ∀ (M : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), 0 < b.tensor_liouville_prop_lem_2 M)
    {N N' : CoreArithmeticNs172 L t} (hle : N.1 ≤ N'.1) (hc : MatrixLinearNs232 L N.1) (hc' : MatrixLinearNs232 L N'.1)
    {π : ArtinGaloisDefsNs6 L t → Place L N.1} {π' : ArtinGaloisDefsNs6 L t → Place L N'.1} (hπ : IsArtinGaloisPropPred56 N π)
    (hπ' : IsArtinGaloisPropPred56 N' π') {σ : Place L N.1 → ArtinGaloisDefsNs6 L t} {σ' : Place L N'.1 → ArtinGaloisDefsNs6 L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : ArtinGaloisDefsNs6 L t → ℝ} (hfac : PolynomialRingsNs46 N φ)
    (hfin : ArtinGaloisNs1900 N φ) : mvpolyPolySumDef_68 N' σ' φ = mvpolyPolySumDef_68 N σ φ := by
  have := N.2
  have := N'.2
  let _ : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L⟮t⟯ N.1 N'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hle).commutes x).symm
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional N.1 N'.1 := FiniteDimensional.right L⟮t⟯ N.1 N'.1
  have hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a := fun a => rfl
  have : Module.Free L⟮t⟯ N.1 := Module.Free.of_divisionRing _ _
  have : Module.Free N.1 N'.1 := Module.Free.of_divisionRing _ _
  have IsPolyCoeffNatDegLePred6 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1 := by
    rw [← finrank_mul_finrank L⟮t⟯ N.1 N'.1, Nat.cast_mul]
  exact artin_galois_prop_of_finrank_lem_8 hC hu hc hc' hcoe IsPolyCoeffNatDegLePred6 hπ hπ' hσ hσ' hfac hfin

end ArtinGaloisNs2624

open ArtinGaloisNs2624 in
theorem artin_galois_lt_lem_268 : IsArtinGaloisEqPred234 := by
  intro hC _ hR hU hF hO L Ω _ _ _ t hb
  classical
  have hu : ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), 0 < b.tensor_liouville_prop_lem_2 N := fun N b => (hU L Ω t hb N b).1
  choose h_mem_hyp_2336 π hπ using hR L Ω t hb
  let σ : ∀ N : CoreArithmeticNs172 L t, Place L N.1 → ArtinGaloisDefsNs6 L t := fun N => Function.surjInv (hπ N).1
  have hσ : ∀ N P, π N (σ N P) = P := fun N => Function.surjInv_eq (hπ N).1
  have h_step_hyp_37360 : ∀ φ, ConvexMeasureNs18 φ → ∀ N, ArtinGaloisNs1900 N φ := fun φ hφ N =>
    hF L Ω t hb N (fun b => φ b = 0) hφ.2
  have hcmp : ∀ (N₁ N₂ : CoreArithmeticNs172 L t) (φ : ArtinGaloisDefsNs6 L t → ℝ), PolynomialRingsNs46 N₁ φ → PolynomialRingsNs46 N₂ φ →
      ArtinGaloisNs1900 N₁ φ → ArtinGaloisNs1900 N₂ φ → mvpolyPolySumDef_68 N₁ (σ N₁) φ = mvpolyPolySumDef_68 N₂ (σ N₂) φ := by
    intro N₁ N₂ φ h₁ h₂ f₁ f₂
    have := N₁.2
    have := N₂.2
    let N₃ : CoreArithmeticNs172 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
    rw [← artin_galois_eq_lem_10516 hC hu (N := N₁) (N' := N₃) le_sup_left (h_mem_hyp_2336 N₁) (h_mem_hyp_2336 N₃) (hπ N₁) (hπ N₃)
        (hσ N₁) (hσ N₃) h₁ f₁,
      artin_galois_eq_lem_10516 hC hu (N := N₂) (N' := N₃) le_sup_right (h_mem_hyp_2336 N₂) (h_mem_hyp_2336 N₃) (hπ N₂) (hπ N₃)
        (hσ N₂) (hσ N₃) h₂ f₂]
  let I : (ArtinGaloisDefsNs6 L t → ℝ) → ℝ := fun φ =>
    if h : ∃ N, PolynomialRingsNs46 N φ then mvpolyPolySumDef_68 h.choose (σ h.choose) φ else 0
  have hI : ∀ N φ, PolynomialRingsNs46 N φ → (∀ N', ArtinGaloisNs1900 N' φ) → I φ = mvpolyPolySumDef_68 N (σ N) φ := by
    intro N φ hN hfin
    have h : ∃ N, PolynomialRingsNs46 N φ := ⟨N, hN⟩
    simp only [I, dite_eq_left h]
    exact hcmp _ _ _ h.choose_spec hN (hfin _) (hfin _)
  have h_eq_hyp_8354 : MatrixLinearLocalNs12 I := by
    refine ⟨fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_, fun φ hφ h0 => ?_, fun N b => ?_⟩
    · obtain ⟨N₁, h₁⟩ := hφ.1
      obtain ⟨N₂, h₂⟩ := hψ.1
      have := N₁.2
      have := N₂.2
      let N₃ : CoreArithmeticNs172 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      have h₁' : PolynomialRingsNs46 N₃ φ := PolynomialRingsNs46.mono (N := N₁) le_sup_left h₁
      have h₂' : PolynomialRingsNs46 N₃ ψ := PolynomialRingsNs46.mono (N := N₂) le_sup_right h₂
      rw [hI N₃ (φ + ψ) (fun b b' hs => by simp only [Pi.add_apply, h₁' b b' hs, h₂' b b' hs])
          fun M => (h_step_hyp_37360 φ hφ M).add (h_step_hyp_37360 ψ hψ M),
        hI N₃ φ h₁' (h_step_hyp_37360 φ hφ), hI N₃ ψ h₂' (h_step_hyp_37360 ψ hψ),
        artin_galois_eq_lem_1884 (hπ N₃) (hσ N₃) (h_step_hyp_37360 φ hφ N₃) (h_step_hyp_37360 ψ hψ N₃)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N (c • φ) (fun b b' hs => by simp only [Pi.smul_apply, hN b b' hs])
          fun M => (h_step_hyp_37360 φ hφ M).smul c,
        hI N φ hN (h_step_hyp_37360 φ hφ), artin_galois_eq_lem_10338 (hπ N) (hσ N) c (h_step_hyp_37360 φ hφ N)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N φ hN (h_step_hyp_37360 φ hφ)]
      exact finsum_nonneg fun P => div_nonneg (h0 _) (mul_nonneg (hu N _).le (Nat.cast_nonneg _))
    · let χ : ArtinGaloisDefsNs6 L t → ℝ := fun b' => if ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' then b.tensor_liouville_prop_lem_2 N else 0
      show I χ = _
      have hfac : PolynomialRingsNs46 N χ := by
        intro b' b'' hs
        by_cases h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'
        · simp only [χ, ite_eq_left h, ite_eq_left (artin_galois_prop_lem_238 h hs)]
        · have h' : ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'' := fun h' => h (artin_galois_prop_lem_238 h' (artin_galois_eq_lem_7838 hs))
          simp only [χ, ite_eq_right h, ite_eq_right h']
      have h_step_hyp_62476 : ConvexMeasureNs18 χ := by
        refine ⟨⟨N, hfac⟩, ?_⟩
        obtain ⟨a, ha, h⟩ := hO L Ω t hb N b
        exact ⟨a, ha, fun b' hb' => ite_eq_right (h b' hb')⟩
      have hT : ∀ P ∉ ({π N b} : Finset (Place L N.1)), χ (σ N P) = 0 := by
        intro P hP
        have hs : ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b (σ N P) := fun hs =>
          hP (Finset.mem_singleton.mpr ((hσ N P).symm.trans (((hπ N).2.1 _ _).mpr hs).symm))
        simp only [χ, ite_eq_right hs]
      have hs : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b (σ N (π N b)) := ((hπ N).2.1 _ _).mp (hσ N _).symm
      rw [hI N χ hfac (h_step_hyp_37360 χ h_step_hyp_62476), finrank_sum_mem_lem _ hT, Finset.sum_singleton]
      simp only [χ, ite_eq_left hs]
      rw [← artin_galois_eq_lem_6012 hs]
      have := N.2
      have h1 := (hu N b).ne'
      have h2 : (finrank L⟮t⟯ N.1 : ℝ) ≠ 0 := by
        have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
        positivity
      field_simp
  unfold integrable_integral_eq_of_tendsto_lem
  exact Classical.epsilon_spec ⟨I, h_eq_hyp_8354⟩

end Arithmetic2.CoreArithmeticNs3662
