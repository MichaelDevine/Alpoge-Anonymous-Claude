import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs244

theorem combinatoricsGraphDef_634 (h2 : ArtinGaloisNs94) (h12 : PolynomialRingsNs2336) (matrix_linear_le_lem_842 : IsCompactExistsPred) (a2 : MatrixLinearNs2) (h4 : IsArtinGaloisMemPred24) (t0 : IsSumLePred106) (alg : IsMatrixLinearEqZeroPred42) (c1 : SchemesCurvesNs34)
    (tr : F.ArtinGaloisNs3102) : PolynomialRingsNs1868 := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, absDef_436⟩ mk hn hx' complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hB
  have hX := polynomial_rings_subset_lem_30 𝔩 τ₀
  have hBs : B ⊆ absDef_314 g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := absDef_436 M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have MatrixLinearNs1918 := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have CoreArithmeticNs3124 := (MatrixLinearNs1918.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have polynomial_rings_prop_lem_452 : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ artin_galois_exists_of_submodule_lem g M, Y = arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, IsMatrixLinearExistsPred124 ρ u n τ' τ := by
    intro n core_arithmetic_le_lem_1142
    have hM' : 0 < M * n := Nat.mul_pos hM core_arithmetic_le_lem_1142
    obtain ⟨h_step_hyp_59978, l'⟩ := absDef_436 (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have ArtinGaloisNs1956 := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : IsMultiplicativeSpectrumPoint g, Closed2 (artinGaloisDef_872 (M * n)) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g (M * n)) (arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀)) := fun γ => by
      obtain ⟨h_step_hyp_27536, -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ h_step_hyp_59978 l').1 h_step_hyp_27536 _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ artin_galois_exists_of_submodule_lem g M, Z = abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g (M * n)) (arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀)}.Finite :=
      (abs_exists_lem_504 h2 _ (a2 g _ h_step_hyp_59978 l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := polynomial_rings_exists_lem_474 hBs ⟨x', hx'⟩ (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 _ hM' (Dvd.intro n rfl))
      (fin.image (F.IsAbsExistsPred156 (flip (IsMatrixLinearExistsPred124 ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (ArtinGaloisNs1956.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : IsMatrixLinearExistsPred124 ρ u (2 * M ^ 2) τ' τ₂ := polynomial_rings_prop_lem_326 mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (CoreArithmeticNs3124 τ₂ τ' r₃).2 ((CoreArithmeticNs3124 τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, polynomial_rings_mem_lem_546 h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((ArtinGaloisNs1956.2 _ (cl γ)).2.1 x x' (polynomial_rings_mem_lem_138 mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [witt_subspace_eq_of_matrix_lem_54 h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, tensorLiouvilleDef_56, m₂, c₂⟩ := hsub hτ'
      rw [← polynomial_rings_eq_lem_3604 h2 hδ (polynomial_rings_subset_lem_52 h2 γ hX), ← witt_subspace_eq_of_matrix_lem_54 h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := polynomial_rings_mem_lem_470 h2 δ₂⁻¹ (polynomial_rings_prop_lem_1294 l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := polynomial_rings_eq_lem_6134 h4 m₂ ε (Or.inl (matrix_linear_eq_lem_9064 (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, core_arithmetic_iff_lem_162 h2 _ (polynomial_rings_subset_lem_52 h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = tensorLiouvilleDef_56 ∧ TensorLiouvilleNs68 n (tensorLiouvilleDef_56 n) (u n) :=
        ⟨_, rfl, polynomial_rings_dvd_lem_58 (m₂.core_arithmetic_ne_zero_lem_468 n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (polynomial_rings_dvd_lem_58 (matrix_linear_eq_lem_9064 ⟨2 * M ^ 2 * n, by ring⟩ c₂) (polynomial_rings_eq_lem_6244 (mk.core_arithmetic_ne_zero_lem_468 n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := matrix_linear_prop_of_matrix_lem_262 (matrix_linear_eq_lem_9064 (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ artin_galois_exists_of_submodule_lem g M, Y = arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((matrix_linear_le_lem_842 g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := norm_abs_exists_of_card_lem fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, IsMatrixLinearExistsPred124 ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, polynomial_rings_prop_lem_326 mk a b e⟩) polynomial_rings_prop_lem_452
  exact ⟨γ, hγ, hx, h⟩

theorem polynomial_rings_prop_lem_1164 (h2 : ArtinGaloisNs94) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_48100 : PolynomialRingsNs1912) (polynomial_rings_eq_lem_4466 : IsLinearRecurrenceExistsPred8) (a2 : MatrixLinearNs2) (h4 : IsArtinGaloisMemPred24) (alg : IsMatrixLinearEqZeroPred42) (c1 : SchemesCurvesNs34)
    (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (combinatoricsGraphDef_290 : PolynomialRingsNs2338) (tr : F.ArtinGaloisNs3102) : PolynomialRingsNs2174 := by
  intro g M ρ y' y u₀ 𝔩 τ₀ absDef_436 sum_le_lem_864 mk ht
  have hX := polynomial_rings_subset_lem_30 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := absDef_436.2 M absDef_436.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := absDef_436.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have IsConvexMeasureExistsPred82 := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨IsMatrixLinearExistsPred280, ArtinGaloisNs1126, -, MatrixLinearNs2862, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ IsConvexMeasureExistsPred82.1
  obtain ⟨B, h, h_step_hyp_27536, h_mem_hyp_3230, hh, ⟨w, hw, hw0⟩, polynomial_rings_iff_lem_290, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, matrix_linear_eq_zero_lem_1696, mono⟩ := sum_le_lem_864 _ (MatrixLinearNs2862 IsConvexMeasureExistsPred82)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have abelianHeightsDef_16 : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : arithmeticAction γ.1 z ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) {τ ∈ absDef_314 g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (abs_eq_zero_lem_300 hf)] at this
    exact this.2))
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ContinuousOn f (absDef_314 g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).artin_galois_prop_lem_1672.continuousOn
  obtain ⟨O, hO, matrix_linear_le_lem_604⟩ := continuousOn_iff'.1 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 {0}ᶜ isOpen_compl_singleton
  have h_mem_hyp_4180 : ∀ τ ∈ absDef_314 g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (matrix_linear_le_lem_604.subset ⟨a, hτ⟩).1, fun a => (matrix_linear_le_lem_604.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', h_eq_hyp_4800, -, ⟨x, hx⟩, gen⟩ := polynomial_rings_eq_lem_4466 g 𝔩 τ₀ O ht.1 hO ⟨z, (h_mem_hyp_4180 z (hX hz)).1 abelianHeightsDef_16, hz⟩
  have hg : GeneralPosition (submoduleAbsDef 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := polynomial_rings_iff_lem_290 x'' ((ArtinGaloisNs1126 x x'' r'').1 (polynomial_rings_mem_lem_546 h2 _ _ hx.2))
    fun h0 => (h_mem_hyp_4180 x (hX hx.2)).2 (h_eq_hyp_4800 hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ absDef_314 g := h_mem_hyp_3230.trans (polynomial_rings_subset_lem_70 IsMatrixLinearExistsPred280)
  have m := polynomial_rings_eq_lem_7314 h4 (hBs hx') ε (polynomial_rings_prop_lem_1970 l hε) m₁
  obtain ⟨δ, -, hδ, matrix_linear_mem_lem_2820⟩ := combinatoricsGraphDef_634 g M ρ x' x _ 𝔩 τ₀ B absDef_436 m ht.1 hx' (fun M' _ _ => complex_analytic_eq_zero_of_mvpoly_poly_lem_12 M') fun τ' hτ' => by
    have : arithmeticAction ε.1 τ' ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) _ := ⟨ε, hε, τ', h_mem_hyp_3230 hτ', rfl⟩
    rw [st _ IsMatrixLinearExistsPred280] at this
    obtain ⟨τ, hτ, tensorLiouvilleDef_56, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, polynomial_rings_eq_lem_7314 h4 (hBs hτ') ε (polynomial_rings_prop_lem_1970 l hε) m₂,
      matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_dvd_lem_58 c₂ (polynomial_rings_eq_lem_6244 c₁)) (polynomial_rings_eq_lem_5264 _ _)⟩
  have h_step_hyp_21206 : arithmeticAction δ.1 '' submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef 𝔩 τ₀ := by
    obtain ⟨t, ht', measurableDef_2⟩ := hδ
    have := polynomial_rings_eq_lem_5726 h2 hX (hg.2 δ⁻¹ (by rw [← measurableDef_2, core_arithmetic_iff_lem_162 h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : submoduleAbsDef 𝔩 x = submoduleAbsDef 𝔩 τ₀ := ((h_eq_hyp_32 g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨h_step_hyp_27536, x', x, _, (matrix_linear_eq_zero_lem_1696 x' hx').1, hg, m, ?_, ?_⟩
  · exact combinatoricsGraphDef_290 g M 𝒯 ρ x' x _ 𝔩 h_step_hyp_27536 B l m (((h_step_hyp_48100 g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← h_step_hyp_21206]; exact matrix_linear_mem_lem_2820)
      (matrix_linear_eq_zero_lem_1696 x' hx').1 mono
  · refine ((MatrixLinearNs2862 IsConvexMeasureExistsPred82).2.2 _ _ ((alg g M 𝒯 l).1 h_step_hyp_27536 x' (matrix_linear_eq_zero_lem_1696 x' hx').1.1).1.1 (abs_eq_zero_lem_300 hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨polynomial_rings_subset_lem_70 IsMatrixLinearExistsPred280 hτ, h0⟩
    · exact Or.inl (matrix_linear_subset_lem_24 _ (matrix_linear_eq_zero_lem_1696 x' hx').2 (polynomial_rings_iff_lem_290 τ hτ h0))

end PolynomialRingsNs244
end MatrixLinearNs2372
