import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1428

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem core_arithmetic_eq_lem_284 {N : CoreArithmeticNs172 L t} {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem matrix_linear_exists_of_poly_lem {m : ℕ} (hm : 0 < m) (hc : IsAlgClosed Ω) (ψ : ArtinGaloisDefsNs6 L t → ℝ) (a₀ : Ω)
    (ha₀ : a₀ ≠ 0) (h : ∀ b : ArtinGaloisDefsNs6 L t, 0 ≤ m * ψ b + matrixLinearDef_900 (b.1 a₀)) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ b : ArtinGaloisDefsNs6 L t, 0 ≤ ψ b + matrixLinearDef_900 (b.1 a) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq a₀ hm
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    exact ha₀ (by rw [← ha, zero_pow hm.ne'])
  · have h1 := h b
    rw [← ha, map_pow, card_eq_lem_550] at h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : 0 ≤ (m : ℝ) * (ψ b + matrixLinearDef_900 (b.1 a)) := by rw [mul_add]; exact h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hm' (not_le.1 hneg)
    linarith

end ArtinGaloisNs1428

theorem ArtinGaloisNs1428 : PolynomialRingsNs1002 := by
  intro k L Ω _ _ _ t h ψ hψ h_eq_hyp_8354
  classical
  have hM := k.artin_galois_eq_lem_4804 h
  obtain ⟨⟨N, hN⟩, matrix_eq_lem_2288⟩ := hψ
  obtain ⟨h_mem_hyp_2336, π, h_surj_hyp_72, h_step_hyp_39570, h_mem_hyp_2274, h_step_hyp_10452, -⟩ := hM.card_le_lem_860 N
  obtain ⟨s, hs⟩ := hM.finite N _ matrix_eq_lem_2288
  set S := s.image π with hS
  let IsConvexMeasureLtPred50 : Place L N.1 → ArtinGaloisDefsNs6 L t := fun P => (h_surj_hyp_72 P).choose
  have h_le_hyp_8214 : ∀ P, π (IsConvexMeasureLtPred50 P) = P := fun P => (h_surj_hyp_72 P).choose_spec
  let c : Place L N.1 → ℝ := fun P => ψ (IsConvexMeasureLtPred50 P) / (IsConvexMeasureLtPred50 P).tensor_liouville_prop_lem_2 N
  have h_step_hyp_23174 : ∀ b, ψ b = c (π b) * b.tensor_liouville_prop_lem_2 N := by
    intro b
    have hs' : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (IsConvexMeasureLtPred50 (π b)) b := (h_step_hyp_39570 _ _).1 (h_le_hyp_8214 _)
    have hu : (IsConvexMeasureLtPred50 (π b)).tensor_liouville_prop_lem_2 N = b.tensor_liouville_prop_lem_2 N := ArtinGaloisNs1428.core_arithmetic_eq_lem_284 hs'
    have hpos := (hM.deriv_norm_eventually_lem N b).1
    have h_norm_mem_hyp_6 : ψ (IsConvexMeasureLtPred50 (π b)) = ψ b := hN _ _ hs'
    simp only [c, hu, h_norm_mem_hyp_6]
    field_simp
  have h_mem_hyp_1054 : ∀ P, c P ≠ 0 → P ∈ S := by
    intro P hP
    rcases hs (IsConvexMeasureLtPred50 P) with h0 | ⟨b', hb', h_step_hyp_50286⟩
    · exact absurd (by simp [c, h0]) hP
    · rw [hS, Finset.mem_image]
      refine ⟨b', hb', ?_⟩
      rw [← h_le_hyp_8214 P]
      exact (h_step_hyp_39570 _ _).2 fun a ha => (h_step_hyp_50286 a ha).symm
  let cf : Place L N.1 →₀ ℝ := Finsupp.onFinset S c h_mem_hyp_1054
  have h_step_hyp_24182 : integrable_integral_eq_of_tendsto_lem ψ = (∑ P ∈ S, c P) / finrank L⟮t⟯ N.1 := by
    have e : ψ = fun b => cf (π b) * b.tensor_liouville_prop_lem_2 N := funext fun b => by
      rw [h_step_hyp_23174 b]
      rfl
    rw [e, (h_step_hyp_10452 cf).2, Finsupp.onFinset_sum h_mem_hyp_1054 (fun _ => rfl)]
  have hsum : 0 < ∑ P ∈ S, c P := by
    have h0 : (0 : ℝ) ≤ (finrank L⟮t⟯ N.1 : ℝ) := Nat.cast_nonneg _
    refine lt_of_not_ge fun hle => ?_
    have h1 := div_nonpos_of_nonpos_of_nonneg hle h0
    rw [← h_step_hyp_24182] at h1
    exact absurd h_eq_hyp_8354 (not_lt.2 h1)
  have : MatrixLinearNs232 L N.1 := h_mem_hyp_2336
  obtain ⟨X⟩ := k.zmod_eq_of_lin_indep_lem_2 (Ω := L) (F := N.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((genus L N.1 : ℝ) + S.card) / ∑ P ∈ S, c P)
  have h_ideal_norm_ideal_le_hyp_8 : (genus L N.1 : ℝ) + S.card < m * ∑ P ∈ S, c P := (div_lt_iff₀ hsum).1 hm
  have hg0 : (0 : ℝ) ≤ (genus L N.1 : ℝ) + S.card :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at h_ideal_norm_ideal_le_hyp_8
    linarith
  let D : SchemesCurvesNs8 L N.1 := Finsupp.onFinset S
    (fun P => if P ∈ S then ⌊(m : ℝ) * c P⌋ else 0)
    (by intro P hP; by_contra h'; exact hP (by simp [h']))
  have IsPolyCoeffNatDegLePred6 : (genus L N.1 : ℤ) < D.deg_ne_lem := by
    have e : D.deg_ne_lem = ∑ P ∈ S, ⌊(m : ℝ) * c P⌋ := by
      unfold SchemesCurvesNs8.deg_ne_lem
      rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
      exact Finset.sum_congr rfl fun P hP => by simp [hP]
    have h1 : ∑ P ∈ S, ((m : ℝ) * c P - 1) ≤ ∑ P ∈ S, (⌊(m : ℝ) * c P⌋ : ℝ) :=
      Finset.sum_le_sum fun P _ => (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ((genus L N.1 : ℤ) : ℝ) < (D.deg_ne_lem : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h2
  have h_eq_hyp_1778 := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_1850 L N.1 X D
  have hpos : 0 < finrank L (matrixDef_200 L D) := by
    have h0 : (0 : ℤ) ≤ finrank L (matrixDef_200 L (X.K - D)) := Nat.cast_nonneg _
    have h1 : (1 : ℤ) ≤ finrank L (matrixDef_200 L D) := by linarith
    exact_mod_cast h1
  have coeff_ne_zero_of_val_lem : matrixDef_200 L D ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  have h_finrank_le_hyp_46 := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 L N.1 D f).1 hf
  have h_step_hyp_10254 : (f : Ω) ≠ 0 := by exact_mod_cast core_arithmetic_eq_zero_lem_46
  refine ArtinGaloisNs1428.matrix_linear_exists_of_poly_lem hm0 h.closed ψ (f : Ω) h_step_hyp_10254 fun b => ?_
  rw [h_mem_hyp_2274 b f, h_step_hyp_23174 b]
  have hu := (hM.deriv_norm_eventually_lem N b).1
  rcases h_finrank_le_hyp_46 (π b) with h0 | hle
  · exact absurd h0 core_arithmetic_eq_zero_lem_46
  · have hD : D (π b) = if π b ∈ S then ⌊(m : ℝ) * c (π b)⌋ else 0 := rfl
    rw [hD] at hle
    have e : (m : ℝ) * (c (π b) * b.tensor_liouville_prop_lem_2 N) + ((π b).nat_deg_exists_lem f : ℝ) * b.tensor_liouville_prop_lem_2 N =
        ((m : ℝ) * c (π b) + (π b).nat_deg_exists_lem f) * b.tensor_liouville_prop_lem_2 N := by ring
    rw [e]
    refine mul_nonneg ?_ hu.le
    split_ifs at hle with hb
    · have h3 := Int.floor_le ((m : ℝ) * c (π b))
      have h4 : -((⌊(m : ℝ) * c (π b)⌋ : ℤ) : ℝ) ≤ ((π b).nat_deg_exists_lem f : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hc0 : c (π b) = 0 := by
        by_contra h'
        exact hb (h_mem_hyp_1054 _ h')
      have h4 : (0 : ℝ) ≤ ((π b).nat_deg_exists_lem f : ℝ) := by exact_mod_cast (by simpa using hle)
      rw [hc0, mul_zero, zero_add]
      exact h4

end Arithmetic2.Parshin.CoreArithmeticNs12
