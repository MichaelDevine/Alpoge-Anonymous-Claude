import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace WittSubspaceNs226

variable {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ}
  (C : Plane F K n)

theorem matrix_zmod_iff_lem (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) (a : ArtinGaloisStruct462) (φ : K) : C.ρ γ (a • φ) = γ a • C.ρ γ φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416]

theorem convex_measure_prop_of_zmod_lem_308 {φ : K} (z : F) (h : C.WittSubspaceNs42 F φ) : C.WittSubspaceNs42 F (up z • φ) := by
  intro γ hγ
  rw [matrix_zmod_iff_lem, hγ, h γ hγ]

theorem witt_subspace_eq_lem_1108 {a b : K} (ha : C.WittSubspaceNs42 F a) (hb : C.WittSubspaceNs42 F b) : C.WittSubspaceNs42 F (a * b) := by
  intro γ hγ
  rw [map_mul, ha γ hγ, hb γ hγ]

theorem sum_mem_lem_1108 {a b : K} (ha : C.WittSubspaceNs42 F a) (hb : C.WittSubspaceNs42 F b) : C.WittSubspaceNs42 F (a - b) := by
  intro γ hγ
  rw [map_sub, ha γ hγ, hb γ hγ]

theorem sum_mem_lem_1742 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C.WittSubspaceNs42 F (f i)) :
    C.WittSubspaceNs42 F (∑ i ∈ s, f i) := by
  intro γ hγ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ hγ

theorem witt_subspace_le_of_fin_place_lem_98 [NumberField F] {v : AbsoluteValue ArtinGaloisStruct462 ℝ} {l : FinitePlace F} (core_arithmetic_eq_lem_15176 : WittSubspaceWeightNs2 v l)
    {a : F} (ha : l a ≤ 1) : v (up a) ≤ 1 := by
  obtain ⟨-, t, ht, hvt⟩ := core_arithmetic_eq_lem_15176
  rw [hvt]
  exact Real.rpow_le_one (by positivity) ha ht.le

end WittSubspaceNs226

theorem WittSubspaceNs226 : IsMatrixLinearEqPred522 := by
  intro hP hR F K _ _ _ _ _ _ n C X g ν n₀ n₁ G q v l hx core_arithmetic_eq_lem_15176 hG η hη
  obtain ⟨hD, -, hind⟩ := hR F K n C
  obtain ⟨⟨m, c, p, hp, rfl⟩, h_step_hyp_33804⟩ := hη
  have hw : ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (G w j) := hG
  have h_step_hyp_29856 : ∀ i, C.WittSubspaceNs42 F (p i) := by
    intro i
    obtain ⟨i', hi'⟩ := (hp i).1
    rw [← hi']
    exact hw 2 (by simp [convex_measure_le_of_zmod_lem]) i'
  have h_step_hyp_58844 : ∀ j, C.WittSubspaceNs42 F (G (2 * n₀ + n₁ - 1) j) := hw _ (by simp [convex_measure_le_of_zmod_lem])
  have h2 := h_step_hyp_33804
  choose M d φ hφ hsum using h2
  have h_step_hyp_31040 : ∀ j k, C.WittSubspaceNs42 F (φ j k) := by
    intro j k
    rcases (hφ j k).1 with ((⟨i, i', l', h⟩ | ⟨i, l', -, h⟩) | ⟨i, h⟩) <;>
      first | rw [h] | rw [← h]
    · have h0 := hw n₀ (by simp [convex_measure_le_of_zmod_lem])
      have hD' : ∀ a, C.WittSubspaceNs42 F a → C.WittSubspaceNs42 F (X.D a) := fun a ha γ hγ => by
        rw [hD X hx γ a, ha γ hγ]
      exact WittSubspaceNs226.witt_subspace_eq_lem_1108 C (WittSubspaceNs226.sum_mem_lem_1108 C
        (WittSubspaceNs226.witt_subspace_eq_lem_1108 C (h0 i) (hD' _ (h0 i')))
        (WittSubspaceNs226.witt_subspace_eq_lem_1108 C (h0 i') (hD' _ (h0 i)))) (hw n₁ (by simp [convex_measure_le_of_zmod_lem]) l')
    · exact WittSubspaceNs226.witt_subspace_eq_lem_1108 C (hw 2 (by simp [convex_measure_le_of_zmod_lem]) i) (h_step_hyp_58844 l')
    · exact WittSubspaceNs226.convex_measure_prop_of_zmod_lem_308 C q (hw _ (by simp [convex_measure_le_of_zmod_lem]) i)
  let x : (Fin m ⊕ Σ j : Fin (dim g (2 * n₀ + n₁ - 1)), Fin (M j)) → ArtinGaloisStruct462 :=
    Sum.elim c fun det_deriv_eq_lem_6 => d det_deriv_eq_lem_6.1 det_deriv_eq_lem_6.2
  have hx1 : ∀ i, v (x i) ≤ 1 := by
    rintro (i | ⟨j, k⟩)
    · exact (hp i).2
    · exact (hφ j k).2
  obtain ⟨N, β, z, hβ, supp_coeff_le_of_mvpoly_poly_lem_80, hxs⟩ := hP.flat F v l core_arithmetic_eq_lem_15176 _ x hx1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ r i, v (up (z r i)) ≤ 1 := fun r i => WittSubspaceNs226.witt_subspace_le_of_fin_place_lem_98 core_arithmetic_eq_lem_15176 ((supp_coeff_le_of_mvpoly_poly_lem_80 r).2 i)
  let η' : Fin N → K := fun r => ∑ i, up (z r (.inl i)) • p i
  let χ : Fin N → Fin (dim g (2 * n₀ + n₁ - 1)) → K := fun r j =>
    ∑ k, up (z r (.inr ⟨j, k⟩)) • φ j k
  have h_le_hyp_5690 : ∀ r, C.WittSubspaceNs42 F (η' r) := fun r =>
    WittSubspaceNs226.sum_mem_lem_1742 C _ _ fun i _ => WittSubspaceNs226.convex_measure_prop_of_zmod_lem_308 C _ (h_step_hyp_29856 i)
  have h_step_hyp_11172 : ∀ r j, C.WittSubspaceNs42 F (χ r j) := fun r j =>
    WittSubspaceNs226.sum_mem_lem_1742 C _ _ fun k _ => WittSubspaceNs226.convex_measure_prop_of_zmod_lem_308 C _ (h_step_hyp_31040 j k)
  have h_step_hyp_15200 : ∑ i, c i • p i = ∑ r, β r • η' r := by
    have hc : ∀ i, c i = ∑ r, β r * up (z r (.inl i)) := fun i => hxs (.inl i)
    simp only [η', Finset.smul_sum, smul_smul, hc, Finset.sum_smul]
    exact Finset.sum_comm
  have h_eq_hyp_7608 : ∀ j, (∑ i, c i • p i) * G (2 * n₀ + n₁ - 1) j = ∑ r, β r • χ r j := by
    intro j
    have hd : ∀ k, d j k = ∑ r, β r * up (z r (.inr ⟨j, k⟩)) := fun k => hxs (.inr ⟨j, k⟩)
    rw [hsum j]
    simp only [χ, Finset.smul_sum, smul_smul, hd, Finset.sum_smul]
    exact Finset.sum_comm
  have witt_subspace_eq_zero_lem_174 : ∀ j r, η' r * G (2 * n₀ + n₁ - 1) j = χ r j := by
    intro j
    have h0 : ∑ r, β r • (η' r * G (2 * n₀ + n₁ - 1) j - χ r j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← h_eq_hyp_7608 j, h_step_hyp_15200, Finset.sum_mul, smul_mul_assoc]
      exact sub_self _
    intro r
    exact sub_eq_zero.mp (hind N β _ hβ (fun r => WittSubspaceNs226.sum_mem_lem_1108 C
      (WittSubspaceNs226.witt_subspace_eq_lem_1108 C (h_le_hyp_5690 r) (h_step_hyp_58844 j)) (h_step_hyp_11172 r j)) h0 r)
  refine ⟨N, β, η', fun r => ⟨⟨⟨⟨m, _, p, fun i => ⟨(hp i).1, mvpoly_poly_ideal_exists_lem_42 r (.inl i)⟩, rfl⟩, fun j => ?_⟩,
    h_le_hyp_5690 r⟩, (supp_coeff_le_of_mvpoly_poly_lem_80 r).1⟩, h_step_hyp_15200⟩
  exact ⟨M j, _, φ j, fun k => ⟨(hφ j k).1, mvpoly_poly_ideal_exists_lem_42 r (.inr ⟨j, k⟩)⟩, witt_subspace_eq_zero_lem_174 j r⟩

end Arithmetic2.Parshin.WittSubspaceNs2
