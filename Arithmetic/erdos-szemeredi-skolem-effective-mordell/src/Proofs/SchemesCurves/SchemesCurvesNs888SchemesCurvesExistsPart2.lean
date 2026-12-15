module
public import Proofs.SchemesCurves.SchemesCurvesNs888SchemesCurvesExists
public import Proofs.SchemesCurves.SchemesCurvesNs888SchemesCurvesEq
public import Proofs.CoreArithmetic.SchemesCurvesNs888CoreArithmetic1656
public import Proofs.SchemesCurves.SchemesCurvesNs756MvpolyPolyAbs
public import Proofs.MatrixLinear.SchemesCurvesNs888IdealSubmoduleIff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs888

open NumberField Module KaehlerDifferential

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem schemes_curves_exists_of_sum_lem_2 (O : Subring K) (t : Fin g → K) (v : Fin g → Ω[K⁄L])
    (core_arithmetic_eq_lem_15176 : ∀ i, ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ v i = ∑ j, c j • D L K (t j)) :
    ∃ h ∈ O, exteriorPower.ιMulti K g v = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  choose c h_mem_hyp_2236 hc using core_arithmetic_eq_lem_15176
  set η := exteriorPower.ιMulti K g (fun i => D L K (t i))
  have hvc : v = fun i => ∑ j, c i j • D L K (t j) := funext hc
  have hs : exteriorPower.ιMulti K g (fun i => ∑ j, c i j • D L K (t j)) =
      ∑ r : Fin g → Fin g, exteriorPower.ιMulti K g (fun i => c i (r i) • D L K (t (r i))) :=
    (exteriorPower.ιMulti K g).toMultilinearMap.map_sum (fun i j => c i j • D L K (t j))
  rw [hvc, hs]
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • η) ?_ ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro σ _
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : exteriorPower.ιMulti K g (fun i => c i (σ i) • D L K (t (σ i))) =
        (∏ i, c i (σ i)) • exteriorPower.ιMulti K g (fun i => D L K (t (σ i))) :=
      (exteriorPower.ιMulti K g).toMultilinearMap.map_smul_univ (fun i => c i (σ i)) (fun i => D L K (t (σ i)))
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, c i (σ i) ∈ O := O.prod_mem fun i _ => h_mem_hyp_2236 i (σ i)
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have h_step_hyp_4030 := (exteriorPower.ιMulti K g).map_perm (fun i => D L K (t i)) e
      have he : (fun i => D L K (t (σ i))) = (fun i => D L K (t i)) ∘ e := rfl
      refine ⟨(∏ i, c i (σ i)) * ((Equiv.Perm.sign e : ℤ) : K), O.mul_mem mvpoly_poly_tot_deg_le_lem_206 (intCast_mem O _), ?_⟩
      rw [he, h_step_hyp_4030, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul K]
    · refine ⟨0, O.zero_mem, ?_⟩
      rw [(exteriorPower.ιMulti K g).map_eq_zero_of_not_injective _ (fun h => hσ fun a b hab =>
        h (congrArg (fun k => D L K (t k)) hab)), smul_zero, zero_smul]

theorem sum_mem_lem_550 (O : Subring K) (B : Set K) (h_eq_hyp_8564 : B ⊆ O) (hO : IsSchemesCurvesExistsPred110 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i)) (y : K) (hy : y ∈ O) :
    ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ D L K y = ∑ j, c j • D L K (t j) := by
  obtain ⟨b, hb, s, hs, hs0, h_eq_hyp_2826, rfl⟩ := hO y hy
  obtain ⟨IsCoreArithmeticLtPred24, hcb, h_step_hyp_52604⟩ := ht b hb
  obtain ⟨cs, hcs, hDs⟩ := ht s hs
  have hinv : D L K s⁻¹ = -(s⁻¹ * s⁻¹) • D L K s := by
    have h1 : D L K (s * s⁻¹) = 0 := by rw [mul_inv_cancel₀ hs0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : s • D L K s⁻¹ = -(s⁻¹ • D L K s) := eq_neg_of_add_eq_zero_left h1
    calc D L K s⁻¹ = s⁻¹ • (s • D L K s⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun j => s⁻¹ * IsCoreArithmeticLtPred24 j + b * (-(s⁻¹ * s⁻¹)) * cs j, fun j => ?_, ?_⟩
  · exact O.add_mem (O.mul_mem h_eq_hyp_2826 (h_eq_hyp_8564 (hcb j)))
      (O.mul_mem (O.mul_mem (h_eq_hyp_8564 hb) (O.neg_mem (O.mul_mem h_eq_hyp_2826 h_eq_hyp_2826))) (h_eq_hyp_8564 (hcs j)))
  · rw [Derivation.leibniz, hinv, h_step_hyp_52604, hDs, smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

theorem schemes_curves_exists_of_sum_lem (O : Subring K) (B : Set K) (h_eq_hyp_8564 : B ⊆ O) (hO : IsSchemesCurvesExistsPred110 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i))
    (ω : ⋀[K]^g Ω[K⁄L]) (hω : RegularOn L (O : Set K) ω) :
    ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := hω
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • exteriorPower.ιMulti K g (fun i => D L K (t i))) ?_
    ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro j _
    obtain ⟨h, hh, he⟩ := schemes_curves_exists_of_sum_lem_2 O t _ fun i =>
      sum_mem_lem_550 O B h_eq_hyp_8564 hO t ht (f j i) ((hmem j).2 i)
    exact ⟨a j * h, O.mul_mem (hmem j).1 hh, by rw [he, mul_smul]⟩

theorem schemes_curves_prop_lem_1482 (hD : FinrankSumStruct8) (hF : SchemesCurvesStruct220) (hN : SchemesCurvesNs756)
    (hK : SchemesCurvesStruct82) : SchemesCurvesNs888 := by
  intro L K _ _ _ _ g B ω hg hB hreg
  obtain ⟨t, h_step_hyp_23630, ht⟩ := hD L K g B hg hB
  have place : ∀ O : Subalgebra (𝓞 L) K, B ≤ O → (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) → IsSchemesCurvesExistsPred110 (B : Set K) O →
      ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
    intro O h_eq_hyp_8564 core_arithmetic_eq_lem_15176 hfr
    obtain ⟨h1, h2⟩ := hF L K B O hB h_eq_hyp_8564 hfr
    exact schemes_curves_exists_of_sum_lem O.toSubring B h_eq_hyp_8564 hfr t ht ω (hreg O ⟨core_arithmetic_eq_lem_15176, h1, h2⟩ h_eq_hyp_8564)
  have h_eq_hyp_7502 := hB.2.1
  have htop : IsSchemesCurvesExistsPred110 (B : Set K) (⊤ : Subalgebra (𝓞 L) K) := by
    intro y _
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    refine ⟨a, a.2, s, s.2, ?_, Algebra.mem_top, div_eq_mul_inv _ _⟩
    exact fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  obtain ⟨h₀, -, h_ne_zero_hyp_1736⟩ := place ⊤ le_top (fun _ => Or.inl (Algebra.mem_top)) htop
  by_cases hη : exteriorPower.ιMulti K g (fun i => D L K (t i)) = 0
  · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rw [h_ne_zero_hyp_1736, hη, smul_zero]
    simp
  · have hB₀ : h₀ ∈ B := by
      by_contra hx
      obtain ⟨h_step_hyp_52980, hInt⟩ := hN L K B hB
      obtain ⟨O, h_eq_hyp_8564, core_arithmetic_eq_lem_15176, hfr, h_eq_hyp_5250⟩ := hK K B.toSubring h_step_hyp_52980 hInt h_eq_hyp_7502 h₀ hx
      let O' : Subalgebra (𝓞 L) K := { O with algebraMap_mem' := fun r => h_eq_hyp_8564 (B.algebraMap_mem r) }
      obtain ⟨h, hh, hω⟩ := place O' (fun x hx => h_eq_hyp_8564 hx) core_arithmetic_eq_lem_15176 hfr
      have : h₀ = h := smul_left_injective K hη (h_ne_zero_hyp_1736.symm.trans hω)
      exact h_eq_hyp_5250 (by rw [this]; exact hh)
    refine ⟨1, fun _ => h₀, fun _ => t, fun _ => ⟨hB₀, h_step_hyp_23630⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact h_ne_zero_hyp_1736

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs888

namespace Arithmetic2.AbelianHeights.Neron

public theorem schemes_curves_eq_lem_222 : SchemesCurvesNs888 :=
  SchemesCurvesNs888.schemes_curves_prop_lem_1482 SchemesCurvesNs888.schemes_curves_eq_lem_3680 SchemesCurvesNs888.core_arithmetic_eq_lem_6436
    SchemesCurvesNs888.schemes_curves_eq_lem_646 SchemesCurvesNs888.matrix_linear_eq_lem_236

end Arithmetic2.AbelianHeights.Neron
