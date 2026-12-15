module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGaloisNs2992
public import Proofs.ArtinGalois.ArtinDedekindLSeriesFieldArtinGalois898

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def IsCombinatoricsGraphNeZeroPred4 (β₁ η : ℝ) : ℕ := (artinGaloisDef_898 β₁ η).toNat

theorem combinatorics_graph_ne_zero_lem_282 {β₁ η : ℝ} (hβ₁ : 0 < β₁) (hη : 0 < η) {n : ℕ} {f : ℤ → ℕ}
    (hf : IsArtinGaloisNeZeroPred36 β₁ η n f) :
    (∀ k, f k ≠ 0 → 0 ≤ k ∧ k < IsCombinatoricsGraphNeZeroPred4 β₁ η) ∧ (IsCombinatoricsGraphNeZeroPred4 β₁ η : ℝ) * η < β₁ + η := by
  have hpos : (0 : ℝ) < β₁ / η := div_pos hβ₁ hη
  have hT : (0 : ℤ) < artinGaloisDef_898 β₁ η := by unfold artinGaloisDef_898; exact Int.ceil_pos.mpr hpos
  have hE : ((IsCombinatoricsGraphNeZeroPred4 β₁ η : ℕ) : ℤ) = artinGaloisDef_898 β₁ η := by unfold IsCombinatoricsGraphNeZeroPred4; exact Int.toNat_of_nonneg hT.le
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h0, schemes_curves_mem_lem_272⟩ := hf.2 k hk
    refine ⟨h0, ?_⟩
    rw [hE]
    have h2 : ((k : ℝ) + 1) ≤ β₁ / η := (le_div_iff₀ hη).mpr schemes_curves_mem_lem_272
    unfold artinGaloisDef_898
    rw [Int.lt_ceil]
    linarith
  · have hR : ((IsCombinatoricsGraphNeZeroPred4 β₁ η : ℕ) : ℝ) = ((artinGaloisDef_898 β₁ η : ℤ) : ℝ) := by rw [← hE, Int.cast_natCast]
    rw [hR]
    unfold artinGaloisDef_898
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (β₁ / η)) hη
    have h2 : β₁ / η * η = β₁ := div_mul_cancel₀ _ hη.ne'
    rw [add_mul, h2, one_mul] at h1
    exact h1

theorem card_eq_lem_506 (D : ArtinGaloisNs2992 F) (n : ℕ) (t : Fin (D.MatrixLinearNs650 n)) :
    (Finset.univ.filter fun u => D.ρ n u = some t).card = D.Q n := by
  classical
  have h_closed_hyp_32 : (Finset.univ.filter fun u => D.ρ n u = some t) =
      Finset.univ.image (fun r : Fin (D.Q n) => D.y n (t, r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      unfold ArtinGaloisNs2992.ρ at h
      split_ifs at h with hex
      · refine ⟨(Classical.choose hex).2, ?_⟩
        have hc := Classical.choose_spec hex
        have h' : (Classical.choose hex).1 = t := Option.some.inj h
        rw [← h']
        exact hc
    · rintro ⟨r, rfl⟩
      unfold ArtinGaloisNs2992.ρ
      split_ifs with hex
      · rw [D.inj_fld_2 n (Classical.choose_spec hex)]
      · exact absurd ⟨_, rfl⟩ hex
  rw [h_closed_hyp_32, Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd (D.inj_fld_2 n h)]
  simp

theorem combinatorics_graph_le_lem_372 {G : Type*} (D : ArtinGaloisNs2992 F) (h_step_hyp_10282 : ℕ)
    (hg : ∀ n t k, D.g n t k ≤ n) (τ : G) (b n j : ℕ) :
    0 ≤ coreArithmeticDef_276 (G := G) (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ τ b n j ∧
      coreArithmeticDef_276 (G := G) (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ τ b n j ≤ n := by
  have h_abs_hyp_36 : ∀ o : Option (Fin (D.MatrixLinearNs650 n)),
      0 ≤ absDef_406 (injDef_18 D h_step_hyp_10282 n) o j ∧ absDef_406 (injDef_18 D h_step_hyp_10282 n) o j ≤ n := by
    rintro (_ | t)
    · simp [absDef_406]
    · simp only [absDef_406, injDef_18, matrixLinearDef_60]
      exact ⟨by positivity, by exact_mod_cast hg n t _⟩
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [coreArithmeticDef_276]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (h_abs_hyp_36 _).1)
  · calc (Fintype.card F : ℝ)⁻¹ * ∑ y, absDef_406 (injDef_18 D h_step_hyp_10282 n) (D.ρ n y) j
          ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _y : F, (n : ℝ) := by
            gcongr with y
            exact (h_abs_hyp_36 _).2
      _ = n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

theorem combinatorics_graph_prop_lem_742 {G : Type*} (D : ArtinGaloisNs2992 F) (h_step_hyp_10282 : ℕ)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k) (τ : G) (b n j : ℕ) (hj : h_step_hyp_10282 ≤ j) :
    coreArithmeticDef_276 (G := G) (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ τ b n j = 0 := by
  simp only [coreArithmeticDef_276]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  generalize D.ρ n y = o
  cases o with
  | none => rfl
  | some t =>
    simp only [absDef_406, injDef_18, matrixLinearDef_60]
    have : D.g n t ((h_step_hyp_10282 : ℤ) - 1 - j) = 0 := by
      by_contra h
      have := hg n t _ h
      omega
    simp [this]

theorem sum_mem_lem_2014 {G : Type*} (D : ArtinGaloisNs2992 F) {β₁ η : ℝ} (hη : 0 < η) (n : ℕ)
    (hg : ∀ t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < IsCombinatoricsGraphNeZeroPred4 β₁ η) (hK : 1 ≤ D.MatrixLinearNs650 n) (J : ℕ)
    (matrix_eq_zero_lem_168 : IsCombinatoricsGraphNeZeroPred4 β₁ η ≤ J + 1) (τ : G) (b : ℕ) :
    η * ∑ j ∈ Finset.range (J + 1),
        coreArithmeticDef_276 (G := G) (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D (IsCombinatoricsGraphNeZeroPred4 β₁ η)) D.ρ τ b n j =
      (D.Q n * D.MatrixLinearNs650 n : ℕ) / (Fintype.card F : ℝ) * sumDef_292 β₁ η (D.g n) := by
  classical
  let f : ℤ → ℝ := fun k => ∑ t, (D.g n t k : ℝ)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hKc : (D.MatrixLinearNs650 n : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.MatrixLinearNs650 n ≠ 0)
  have ha : ∀ j, coreArithmeticDef_276 (G := G) (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D (IsCombinatoricsGraphNeZeroPred4 β₁ η)) D.ρ τ b n j =
      (Fintype.card F : ℝ)⁻¹ * (D.Q n * f ((IsCombinatoricsGraphNeZeroPred4 β₁ η : ℤ) - 1 - j)) := by
    intro j
    simp only [coreArithmeticDef_276]
    rw [sum_eq_of_card_lem (card_eq_lem_506 D n) (fun o => absDef_406 (injDef_18 D (IsCombinatoricsGraphNeZeroPred4 β₁ η) n) o j) rfl]
    rfl
  have h0 : ∀ k : ℤ, k < 0 → f k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have coeff_ne_zero_of_val_lem : D.g n t k ≠ 0 := fun h' => h (by rw [h']; simp)
    have := (hg t k coeff_ne_zero_of_val_lem).1
    omega
  have s1 : ∑ j ∈ Finset.range (J + 1), f ((IsCombinatoricsGraphNeZeroPred4 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (IsCombinatoricsGraphNeZeroPred4 β₁ η), f ((IsCombinatoricsGraphNeZeroPred4 β₁ η : ℤ) - 1 - j) := by
    symm
    refine Finset.sum_subset
      (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) matrix_eq_zero_lem_168)) fun j hj h_step_hyp_45132 => h0 _ ?_
    simp only [Finset.mem_range] at hj h_step_hyp_45132
    omega
  have s2 : ∑ j ∈ Finset.range (IsCombinatoricsGraphNeZeroPred4 β₁ η), f ((IsCombinatoricsGraphNeZeroPred4 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (IsCombinatoricsGraphNeZeroPred4 β₁ η), f j := by
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_range_reflect (fun j : ℕ => f j) (IsCombinatoricsGraphNeZeroPred4 β₁ η))
    have := Finset.mem_range.mp hj
    show f _ = f _
    congr 1
    omega
  have witt_subspace_eq_lem_2272 : ∑ j ∈ Finset.range (IsCombinatoricsGraphNeZeroPred4 β₁ η), f j = ∑ k ∈ Finset.Ico 0 (artinGaloisDef_898 β₁ η), f k := by
    refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all [Finset.mem_Ico, Finset.mem_range, IsCombinatoricsGraphNeZeroPred4]
  simp only [ha]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s1, s2, witt_subspace_eq_lem_2272]
  simp only [sumDef_292, f]
  rw [← Finset.sum_div]
  push_cast
  field_simp

end ArtinDedekindLSeries.CoreArithmeticNs202
