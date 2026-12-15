import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs1266

theorem core_arithmetic_eq_lem_284 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : CoreArithmeticNs172 L t}
    {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') : b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

end ArtinGaloisNs1266

theorem ArtinGaloisNs1266 : IsArtinGaloisEqPred232 := by
  intro hB L Ω _ _ _ t ht φ hφ hpos
  have hM := hB.2.mean L Ω t ht
  have hC := hB.1
  obtain ⟨⟨N, hN⟩, h_coeff_nat_deg_eq_hyp⟩ := hφ
  obtain ⟨h_mem_hyp_2010, π, hπ, h_ne_zero_hyp_1086, h_step_hyp_30152, h_eq_hyp_8354, -⟩ := hM.card_le_lem_860 N
  have := h_mem_hyp_2010
  obtain ⟨s, hs⟩ := hM.finite N _ h_coeff_nat_deg_eq_hyp
  let h_step_hyp_45810 : Place L N.1 → ℝ := fun P => φ (hπ P).choose / (hπ P).choose.tensor_liouville_prop_lem_2 N
  have h_step_hyp_10642 : ∀ b, h_step_hyp_45810 (π b) * b.tensor_liouville_prop_lem_2 N = φ b := by
    intro b
    have h_step_hyp_50286 : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (hπ (π b)).choose b := (h_ne_zero_hyp_1086 _ _).1 (hπ (π b)).choose_spec
    have hu := (hM.deriv_norm_eventually_lem N b).1
    show φ (hπ (π b)).choose / (hπ (π b)).choose.tensor_liouville_prop_lem_2 N * b.tensor_liouville_prop_lem_2 N = φ b
    rw [hN _ _ h_step_hyp_50286, ArtinGaloisNs1266.core_arithmetic_eq_lem_284 h_step_hyp_50286]
    exact div_mul_cancel₀ _ hu.ne'
  have hsupp : ∀ P, h_step_hyp_45810 P ≠ 0 → P ∈ s.image π := by
    intro P hP
    obtain ⟨b, rfl⟩ := hπ P
    have hb : φ b ≠ 0 := by
      intro h0
      apply hP
      have h1 := h_step_hyp_10642 b
      rw [h0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hM.deriv_norm_eventually_lem N b).1.ne'
    rcases hs b with h | ⟨b', hb', h_step_hyp_50286⟩
    · exact absurd h hb
    · exact Finset.mem_image.2 ⟨b', hb', ((h_ne_zero_hyp_1086 b b').2 h_step_hyp_50286).symm⟩
  let ψ : Place L N.1 →₀ ℝ := Finsupp.onFinset (s.image π) h_step_hyp_45810 hsupp
  have hψ : ∀ P, ψ P = h_step_hyp_45810 P := fun P => Finsupp.onFinset_apply
  have h_log_eq_hyp_18 : φ = fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N := by
    funext b
    rw [hψ, h_step_hyp_10642]
  have hsum : 0 < ψ.sum (fun _ x => x) := by
    rw [h_log_eq_hyp_18, (h_eq_hyp_8354 ψ).2] at hpos
    have h0 : (0 : ℝ) < finrank L⟮t⟯ N.1 := by
      have := N.2
      exact_mod_cast Module.finrank_pos
    exact (div_pos_iff_of_pos_right h0).1 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((2 * genus L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x))
  have core_arithmetic_le_lem_1142 : 0 < n := by
    have h0 :
        (0 : ℝ) ≤ ((2 * genus L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x) :=
      div_nonneg (Nat.cast_nonneg _) hsum.le
    exact_mod_cast h0.trans_lt hn
  have hnS : ((2 * genus L N.1 + ψ.support.card : ℕ) : ℝ) < n * ψ.sum (fun _ x => x) := by
    rwa [div_lt_iff₀ hsum] at hn
  let IsPolynomialRingsExistsPred180 : Place L N.1 → ℤ := fun P => ⌊(n : ℝ) * ψ P⌋
  have h_step_hyp_48128 : ∀ P, IsPolynomialRingsExistsPred180 P ≠ 0 → P ∈ ψ.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    show ⌊(n : ℝ) * ψ P⌋ = 0
    rw [h0, mul_zero, Int.floor_zero]
  let E : SchemesCurvesNs8 L N.1 := Finsupp.onFinset ψ.support IsPolynomialRingsExistsPred180 h_step_hyp_48128
  have hE : ∀ P, E P = IsPolynomialRingsExistsPred180 P := fun P => Finsupp.onFinset_apply
  have IsPolyCoeffNatDegLePred6 : 2 * (genus L N.1 : ℤ) < E.deg_ne_lem := by
    have h1 : E.deg_ne_lem = ∑ P ∈ ψ.support, IsPolynomialRingsExistsPred180 P := by
      unfold SchemesCurvesNs8.deg_ne_lem
      exact Finsupp.onFinset_sum h_step_hyp_48128 (fun _ => rfl)
    have h2 : ψ.sum (fun _ x => x) = ∑ P ∈ ψ.support, ψ P := rfl
    have h3 : ∑ P ∈ ψ.support, ((n : ℝ) * ψ P - 1) ≤ ∑ P ∈ ψ.support, (IsPolynomialRingsExistsPred180 P : ℝ) :=
      Finset.sum_le_sum fun P _ => by
        have := Int.sub_one_lt_floor ((n : ℝ) * ψ P)
        simp only [IsPolynomialRingsExistsPred180]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← h2] at h3
    have h4 : (2 * (genus L N.1 : ℝ)) < ((∑ P ∈ ψ.support, IsPolynomialRingsExistsPred180 P : ℤ) : ℝ) := by
      push_cast at hnS ⊢
      linarith
    rw [h1]
    exact_mod_cast h4
  have hrank := hC.val_fld_3828 L N.1 E (by omega)
  have h_lt_hyp_1972 : 0 < Module.finrank L (matrixDef_200 L E) := by omega
  have := Module.nontrivial_of_finrank_pos h_lt_hyp_1972
  obtain ⟨⟨f, h_mem_hyp_170⟩, core_arithmetic_eq_zero_lem_46⟩ := exists_ne (0 : matrixDef_200 L E)
  have h_ne_zero_hyp_494 : f ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (Subtype.ext h)
  have IsSumExistsPred28 := (hC.val_fld_2362 L N.1 E f).1 h_mem_hyp_170
  have := ht.closed
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((f : N.1) : Ω) core_arithmetic_le_lem_1142
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    apply h_ne_zero_hyp_494
    have h0 : ((f : N.1) : Ω) = 0 := by rw [← ha, zero_pow core_arithmetic_le_lem_1142.ne']
    exact_mod_cast h0
  · have hl : matrixLinearDef_900 (b.1 ((f : N.1) : Ω)) = (π b).nat_deg_exists_lem f * b.tensor_liouville_prop_lem_2 N := h_step_hyp_30152 b f
    have hp : matrixLinearDef_900 (b.1 (a ^ n)) = n * matrixLinearDef_900 (b.1 a) := by rw [map_pow, card_eq_lem_550]
    rw [ha, hl] at hp
    rcases IsSumExistsPred28 (π b) with h | h
    · exact absurd h h_ne_zero_hyp_494
    rw [hE] at h
    have hfl : (IsPolynomialRingsExistsPred180 (π b) : ℝ) ≤ n * ψ (π b) := Int.floor_le _
    have hu := (hM.deriv_norm_eventually_lem N b).1
    have h_step_hyp_20040 : φ b = ψ (π b) * b.tensor_liouville_prop_lem_2 N := by rw [hψ, h_step_hyp_10642]
    have h' : ((-(IsPolynomialRingsExistsPred180 (π b)) : ℤ) : ℝ) ≤ ((π b).nat_deg_exists_lem f : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hn' : (0 : ℝ) < n := by exact_mod_cast core_arithmetic_le_lem_1142
    have hk : -(n : ℝ) * φ b ≤ n * matrixLinearDef_900 (b.1 a) := by
      rw [← hp, h_step_hyp_20040]
      nlinarith
    nlinarith

end Arithmetic2.Parshin.MatrixLinearNs1896
