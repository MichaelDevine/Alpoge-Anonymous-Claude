import Proofs.PolynomialRings.CoreArithmeticNs1418SchemesCurvesNs450
import Proofs.SchemesCurves.WittSubspaceNs26CoeffMemMvpoly

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.PolynomialRingsNs1114
open MatrixLinearNs2372 Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem polynomial_rings_mem_lem_144 (hL2 : ArtinGaloisNs94) (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) ∧ arithmeticAction δ.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : combinatoricsGraphDef_32 (γ * δ).1 = combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 δ.1 := by
    ext i j
    simp [combinatoricsGraphDef_32, Matrix.mul_apply]
  obtain ⟨h_mem_hyp_26, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_mem_hyp_26⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem polynomial_rings_eq_lem_174 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  have matrix_linear_le_lem_796 : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 := by
    ext i j
    simp [combinatoricsGraphDef_32, Matrix.one_apply]
  rw [(hL2 g).1, matrix_linear_le_lem_796, ((hL2 g).2.2.1 τ).1]

theorem core_arithmetic_eq_lem_17706 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 τ) = τ := by
  rw [← (polynomial_rings_mem_lem_144 hL2 _ _ hτ).1, inv_mul_cancel, polynomial_rings_eq_lem_174 hL2]

theorem polynomial_rings_eq_lem_3044 (hL2 : ArtinGaloisNs94) {M : ℕ} {V : Set (ArtinGaloisNs1088 g)} (hV : Closed2 (artinGaloisDef_872 M) V)
    (hinv : abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) V = V) (γ h : IsMultiplicativeSpectrumPoint g) (hh : h ∈ artin_galois_exists_of_submodule_lem g M) :
    arithmeticAction (γ * h).1 '' V = arithmeticAction γ.1 '' V := by
  have hVs : V ⊆ absDef_314 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ artin_galois_exists_of_submodule_lem g M, ∀ τ ∈ V, arithmeticAction k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨arithmeticAction h.1 τ, hmem h hh τ hτ, ((polynomial_rings_mem_lem_144 hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨arithmeticAction h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (polynomial_rings_mem_lem_144 hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem polynomial_rings_eq_lem_4958 (hL2 : ArtinGaloisNs94) (val_fld_5648 : PolynomialRingsNs2336) (γ : IsMultiplicativeSpectrumPoint g) {p : ArtinGaloisNs1088 g} (hp : p ∈ absDef_314 g)
    {𝔥 : Lie g} {N : ℕ} (hA : ConvexMeasureNs1540 𝔥 p) (h_finrank_le_hyp_74 : finrankDef_12 𝔥 p = sd p) (hD : SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N) :
    ∃ h_step_hyp_41076 : Lie g, ConvexMeasureNs1540 h_step_hyp_41076 (arithmeticAction γ.1 p) ∧ finrankDef_12 h_step_hyp_41076 (arithmeticAction γ.1 p) = sd (arithmeticAction γ.1 p) ∧ SchemesCurvesNs30 (h_step_hyp_41076 : Set (AbelianHeightsNs14 g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, matrix_linear_exists_lem_288, h_prod_mem_hyp_4⟩ := val_fld_5648 g _ hα
  obtain ⟨h_step_hyp_41076, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_prod_mem_hyp_4 𝔥 h_step_hyp_41076 h'
  obtain ⟨-, -, hadm, -, h_finrank_le_hyp_122⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨h_step_hyp_41076, hadm hA, by rw [h_finrank_le_hyp_122, h_finrank_le_hyp_74, (matrix_linear_exists_lem_288 p hp).2.1], hden γ rfl N hD⟩

theorem polynomial_rings_eq_lem_3068 (hL2 : ArtinGaloisNs94) (val_fld_5648 : PolynomialRingsNs2336) (γ : IsMultiplicativeSpectrumPoint g) {p : ArtinGaloisNs1088 g} (hp : p ∈ absDef_314 g) :
    sd (arithmeticAction γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((val_fld_5648 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem polynomial_rings_eq_lem_3416 (val_fld_5750 : MatrixLinearNs2856) (val_fld_4274 : ArtinGaloisNs2432) (h_step_hyp_24254 : IsMatrixLinearIffPred70) {𝔥 : Lie g} {N : ℕ} {v : PlacedSiteTensor g ℤ}
    {p q : ArtinGaloisNs1088 g} (hA : ConvexMeasureNs1540 𝔥 p) (h_finrank_le_hyp_74 : finrankDef_12 𝔥 p = sd p) (core_arithmetic_eq_lem_15176 : MatrixLinearNs80 𝔥 N v) (hq : q ∈ absDef_314 g)
    (hk : WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : ConvexMeasureNs1540 𝔥 q ∧ finrankDef_12 𝔥 q = sd q := by
  obtain ⟨h_step_hyp_32212, hdom, hdn, hda, -⟩ := (val_fld_4274 g p).2.1 𝔥 hA
  have hnq : ArtinGaloisNs1668 𝔥 q := (h_step_hyp_24254 g 𝔥 N v p h_step_hyp_32212 core_arithmetic_eq_lem_15176 q hq).1 hk
  have h_diff_hyp_96 : q ∈ IsAbsExistsPred6 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 h_diff_hyp_96, ?_⟩
  rw [((val_fld_5750 g 𝔥 p h_step_hyp_32212).2.1 q (hdom ▸ h_diff_hyp_96)).2.2, h_finrank_le_hyp_74, hs]

theorem polynomial_rings_prop_of_abs_lem_38 (val_fld_4274 : ArtinGaloisNs2432) (h_step_hyp_24254 : IsMatrixLinearIffPred70) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔩 τ →
      SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N → ∃ v : PlacedSiteTensor g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : ArtinGaloisNs1088 g} (hτ : CombinatoricsGraphNs10 c τ) {𝔥 : Lie g} {N : ℕ} (h_step_hyp_44056 : N ≤ T)
    (hA : ConvexMeasureNs1540 𝔥 τ) (hD : SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N) :
    ∃ v : PlacedSiteTensor g ℤ, MatrixLinearNs80 𝔥 N v ∧ WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_step_hyp_32212 : ArtinGaloisNs1668 𝔥 τ := ((val_fld_4274 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, core_arithmetic_eq_lem_15176⟩ := hC 𝔥 τ N hτ h_step_hyp_32212 hD
  have hp : MatrixLinearNs80 𝔥 N v := ⟨hD.1, core_arithmetic_eq_lem_15176⟩
  refine ⟨v, hp, (h_step_hyp_24254 g 𝔥 N v τ h_step_hyp_32212 hp τ hA.1).2 h_step_hyp_32212, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_step_hyp_44056
  have val_fld_4070 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := by
  simpa [combinatoricsGraphDef_32] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem polynomial_rings_mem_lem_82 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  rw [(hL2 g).1, show combinatoricsGraphDef_32 ((1 : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = 1 by simp [combinatoricsGraphDef_32]]
  exact ((hL2 g).2.2.1 τ).1

theorem polynomial_rings_mem_lem_578 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).1

theorem polynomial_rings_eq_lem_878 (hL2 : ArtinGaloisNs94) (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, matrix_eq_lem_772]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ (mvpoly_poly_submodule_exists_lem_6 δ).1

theorem polynomial_rings_eq_lem_4328 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (-γ.1) τ = arithmeticAction γ.1 τ := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, h1, hα⟩ := hL2 g
  have hm : (-1 : AbelianHeightsNs14 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : combinatoricsGraphDef_32 (-γ.1) = -1 * combinatoricsGraphDef_32 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem polynomial_rings_eq_lem_7456 (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hl : ConvexMeasureCellNs8 g M 𝒯)
    {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : Over Γ M) {D : Set (ArtinGaloisNs1088 g)} (hD : D ⊆ absDef_314 g) :
    abelian_heights_le_lem_94 Γ (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) D) = abelian_heights_le_lem_94 Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.polynomial_rings_prop_of_mvpoly_poly_lem_702 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (polynomial_rings_eq_lem_878 hL2 γ s (hD hτ')).symm
    · let t : IsMultiplicativeSpectrumPoint g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [polynomial_rings_eq_lem_878 hL2 γ t (hD hτ')]
      exact congrArg (arithmeticAction γ.1) (polynomial_rings_eq_lem_4328 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (artin_galois_exists_of_submodule_lem g M).one_mem, τ', hτ', (polynomial_rings_mem_lem_82 hL2 τ').symm⟩, rfl⟩

theorem abs_exists_lem_272 (hL2 : ArtinGaloisNs94) {M : ℕ} (hst : (artin_galois_exists_of_submodule_lem g M).FiniteIndex)
    (hinv : ∀ W, Closed2 (artinGaloisDef_872 M) W → abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) W = W) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g))
    {W : Set (ArtinGaloisNs1088 g)} (hW : Closed2 (artinGaloisDef_872 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticAction γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ absDef_314 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ artin_galois_exists_of_submodule_lem g M, (fun τ => arithmeticAction s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ artin_galois_exists_of_submodule_lem g M, (fun τ => arithmeticAction s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticAction (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticAction s.1 (arithmeticAction (s⁻¹).1 τ) = τ
    rw [← polynomial_rings_eq_lem_878 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, polynomial_rings_mem_lem_82 hL2]
  have := hst
  refine (Set.finite_range fun q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M => (fun τ => arithmeticAction q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) γ
  refine ⟨(γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => polynomial_rings_eq_lem_878 hL2 γ s (hWs hτ)

theorem polynomial_rings_iff_lem_408 (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hl : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : Over Γ M) (S' : Set (ArtinGaloisNs1088 g)) :
    WittSubspaceNs904 Γ S' ↔ ∃ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ∧ S' = F.IsAbsExistsPred10 (fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, IsAbsExistsPred6 𝔥 ⊆ absDef_314 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩
    exact ⟨abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥), ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩, (polynomial_rings_eq_lem_7456 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩, rfl⟩
    exact ⟨𝔥, coeff_ne_zero_of_val_lem, polynomial_rings_eq_lem_7456 hL2 hl hΓ (hdom 𝔥)⟩

theorem polynomial_rings_exists_lem_318 (hA2 : MatrixLinearNs2) (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯} (hl : ConvexMeasureCellNs8 g M 𝒯) (γ : IsMultiplicativeSpectrumPoint g) : ∃ (π : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M) (ζ : MatrixLinearNs1568 g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ absDef_314 g, ConvexMeasureNs1122 (fun i => ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (π i)) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) = s • fun i => ζ (π.symm i) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (polynomial_rings_mem_lem_578 hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem sum_prop_of_witt_mvpoly_lem (hA2 : MatrixLinearNs2) (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯} (hl : ConvexMeasureCellNs8 g M 𝒯) :
    (artin_galois_exists_of_submodule_lem g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using polynomial_rings_exists_lem_318 hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (MatrixLinearNs1568 g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := MatrixLinearNs1568 g M → MatrixLinearNs1568 g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (polynomial_rings_mem_lem_578 hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (polynomial_rings_mem_lem_578 hL2 q.out⁻¹ hτ)
      rw [← polynomial_rings_eq_lem_878 hL2 _ _ hτ, mul_inv_cancel, polynomial_rings_mem_lem_82 hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [polynomial_rings_eq_lem_878 hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem matrix_linear_eq_lem_136 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, WittSubspaceNs26.mvpoly_poly_eq_lem_336 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem polynomial_rings_prop_lem_1632 (hA2 : MatrixLinearNs2) (hL2 : ArtinGaloisNs94) {M δ : ℕ} {𝒯} (hl : ConvexMeasureCellNs8 g M 𝒯) (γ : IsMultiplicativeSpectrumPoint g) {V : Set (ArtinGaloisNs1088 g)}
    (hV : IsMvpolyPolyAbsExistsPred30 Set.univ M δ V) : IsMvpolyPolyAbsExistsPred30 Set.univ M δ (arithmeticAction γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := polynomial_rings_exists_lem_318 hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ absDef_314 g, ∀ P ∈ 𝒢, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [matrix_linear_eq_lem_136 hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨polynomial_rings_mem_lem_578 hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (polynomial_rings_mem_lem_578 hL2 γ hτ.1) P hP, core_arithmetic_eq_lem_17706 hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨polynomial_rings_mem_lem_578 hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← polynomial_rings_eq_lem_878 hL2 _ _ hτ.1, mul_inv_cancel, polynomial_rings_mem_lem_82 hL2]⟩

theorem zmodZmodDef_10 (f : SchemesCurvesNs450) {M : ℕ} {𝒯} {𝔉 : ArtinGaloisNs1088 g → Prop} {c K B ε : ℝ} (hl : ConvexMeasureCellNs8 g M 𝒯) (h_step_hyp_146 : IsMatrixLinearExistsPred248 g M)
    (h_step_hyp_26672 : ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, 𝔉 (arithmeticAction γ.1 τ)) (h_step_hyp_54000 : ∀ τ, 𝔉 τ → CombinatoricsGraphNs10 c τ) (hCS : MatrixLinearNs1524 g c K) (hK1 : 1 ≤ K)
    {V : Set (ArtinGaloisNs1088 g)} (hV : Closed2 (artinGaloisDef_872 M) V)
    (hC : ∀ (γ : IsMultiplicativeSpectrumPoint g) (T : ℝ) (S : Finset (ArtinGaloisNs1088 g)) (v : ArtinGaloisNs1088 g → PlacedSiteTensor g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ arithmeticAction γ.1 '' V ∧ 𝔉 p ∧ WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → ArtinGaloisNs1088 g) (w : ℂ → PlacedSiteTensor g ℂ),
        ArtinGaloisNs2220 τ ∧ ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ arithmeticAction γ.1 '' V ∧ WittSubspacePointsNs4 (w t) (τ t))
    (r T : ℕ) (S : Finset (ArtinGaloisNs1088 g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) (matrixLinearDef_428 M p) = r ∧ ∃ N ≤ T, IsMatrixLinearExistsPred94 M (matrixLinearDef_428 M p) N)
    (coreArithmeticDef_1500 : ∀ p ∈ S, ∀ q ∈ S, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M q) → p = q)
    (hcard : ((artin_galois_exists_of_submodule_lem g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.CoreArithmeticNs78 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (matrixLinearDef_428 M) V p := by
  classical
  have hL2 := f.val_fld_4024
  have val_fld_5750 := f.val_fld_1554
  have val_fld_4274 := f.val_fld_6634
  have val_fld_5648 := f.val_fld_6048
  have h_step_hyp_24254 := f.val_fld_4386
  have h_eq_hyp_1492 := f.val_fld_5342
  have val_fld_6406 := f.val_fld_3252
  have val_fld_5644 := f.val_fld_1930
  obtain ⟨hstab, -, hfin, -, hclosed, h_step_hyp_10712, -, -⟩ := f.val_fld_3636 g M 𝒯 hl
  have hVs : V ⊆ absDef_314 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have h_eq_hyp_6460 := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (artin_galois_exists_of_submodule_lem g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : IsMultiplicativeSpectrumPoint g, τ ∈ absDef_314 g → 𝔉 (arithmeticAction γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ absDef_314 g
    · obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_step_hyp_46616 h_step_hyp_11924 using hγ
  let cls : ArtinGaloisNs1088 g → Q := fun p => (h_step_hyp_46616 p : Q)
  have hout : ∀ p, arithmeticAction (Quotient.out (cls p)).1 '' V = arithmeticAction (h_step_hyp_46616 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) (h_step_hyp_46616 p)
    change arithmeticAction (Quotient.out (QuotientGroup.mk (h_step_hyp_46616 p) : Q)).1 '' V = _
    rw [hh]
    exact polynomial_rings_eq_lem_3044 hL2 hV (h_step_hyp_10712 V hV) _ _ h.2
  have h_le_hyp_5486 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have deriv_coeff_nat_deg_le_lem_6 : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set CombinatoricsGraphNs800 := S.filter fun p => cls p = x with h_sum_hyp_82
  have h_mem_hyp_88 : ∀ p ∈ CombinatoricsGraphNs800, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_mem_hyp_568 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, ConvexMeasureNs1540 𝔥 (arithmeticAction (h_step_hyp_46616 p).1 p) ∧
      finrankDef_12 𝔥 (arithmeticAction (h_step_hyp_46616 p).1 p) = sd (arithmeticAction (h_step_hyp_46616 p).1 p) ∧ SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_step_hyp_44056, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (h_eq_hyp_1492 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_finrank_le_hyp_74, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨h_step_hyp_41076, h'⟩ := polynomial_rings_eq_lem_4958 hL2 val_fld_5648 (h_step_hyp_46616 p) hps hA h_finrank_le_hyp_74 hD
    exact ⟨h_step_hyp_41076, N, h_step_hyp_44056, h'⟩
  have core_arithmetic_eq_lem_15176 : ∀ τ : ArtinGaloisNs1088 g, ∃ v : PlacedSiteTensor g ℤ, (∃ p ∈ S, τ = arithmeticAction (h_step_hyp_46616 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      ConvexMeasureNs1540 𝔥 τ ∧ finrankDef_12 𝔥 τ = sd τ ∧ MatrixLinearNs80 𝔥 N v ∧ WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = arithmeticAction (h_step_hyp_46616 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_step_hyp_44056, hA, h_finrank_le_hyp_74, hD⟩ := h_mem_hyp_568 p hp
      obtain ⟨v, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782⟩ := polynomial_rings_prop_of_abs_lem_38 val_fld_4274 h_step_hyp_24254 hCS le_rfl hK0
        (h_step_hyp_54000 _ (h_step_hyp_11924 p (hVs (hS p hp).1))) h_step_hyp_44056 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_finrank_le_hyp_74, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose val_le_lem_110 hvf using core_arithmetic_eq_lem_15176
  set S' := CombinatoricsGraphNs800.image fun p => arithmeticAction (h_step_hyp_46616 p).1 p with hS'
  have hinj : Set.InjOn (fun p => arithmeticAction (h_step_hyp_46616 p).1 p) CombinatoricsGraphNs800 := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_mem_hyp_88 p hp
    obtain ⟨h_mem_hyp_2486, h_ideal_hyp_46⟩ := h_mem_hyp_88 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q h_mem_hyp_2486).1
    have polynomial_rings_eq_lem_148 : ((h_step_hyp_46616 p)⁻¹ * h_step_hyp_46616 q) ∈ artin_galois_exists_of_submodule_lem g M := QuotientGroup.eq.1 (hpx.trans h_ideal_hyp_46.symm)
    have hpq' : p = arithmeticAction ((h_step_hyp_46616 p)⁻¹ * h_step_hyp_46616 q).1 q := by
      rw [(polynomial_rings_mem_lem_144 hL2 _ _ hqs).1, ← show arithmeticAction (h_step_hyp_46616 p).1 p = arithmeticAction (h_step_hyp_46616 q).1 q from hpq,
        core_arithmetic_eq_lem_17706 hL2 _ hps]
    have := (hstab _).1 polynomial_rings_eq_lem_148 q hqs
    rw [← hpq'] at this
    exact (coreArithmeticDef_1500 q h_mem_hyp_2486 p hpS this).symm
  have h_card_hyp_80 : S'.card = CombinatoricsGraphNs800.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_step_hyp_40584, h_step_hyp_57534, h_le_hyp_8702, hw0, hrk, h_step_hyp_39522⟩ := h_eq_hyp_6460 x (K * (T : ℝ) ^ 2) S' val_le_lem_110
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_mem_hyp_88 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_step_hyp_11924 p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_card_hyp_80]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← deriv_coeff_nat_deg_le_lem_6]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨h_mem_hyp_2486, h_ideal_hyp_46⟩ := h_mem_hyp_88 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_step_hyp_38794, -⟩ := h_mem_hyp_88 q' hq'
  have hqs := hVs (hS q h_mem_hyp_2486).1
  obtain ⟨𝔥, N, hA, h_finrank_le_hyp_74, h_step_hyp_27034, -, -⟩ := hvf _ ⟨q', h_step_hyp_38794, rfl⟩
  have core_arithmetic_exists_lem_758 : WittSubspacePointsNs4 ((val_le_lem_110 (arithmeticAction (h_step_hyp_46616 q').1 q')).map (Int.cast : ℤ → ℂ)) (arithmeticAction (h_step_hyp_46616 q).1 q) := by
    have := (h_step_hyp_39522 0 (Metric.mem_ball_self one_pos)).2
    rwa [h_le_hyp_8702, hw0] at this
  have artin_galois_eq_lem_3870 : sd (arithmeticAction (h_step_hyp_46616 q).1 q) = sd (arithmeticAction (h_step_hyp_46616 q').1 q') := by
    rw [polynomial_rings_eq_lem_3068 hL2 val_fld_5648 _ hqs, polynomial_rings_eq_lem_3068 hL2 val_fld_5648 _ (hVs (hS q' h_step_hyp_38794).1), (h_mem_hyp_568 q h_mem_hyp_2486).1,
      (h_mem_hyp_568 q' h_step_hyp_38794).1]
  obtain ⟨hA₁, h_step_hyp_48658⟩ := polynomial_rings_eq_lem_3416 val_fld_5750 val_fld_4274 h_step_hyp_24254 hA h_finrank_le_hyp_74 h_step_hyp_27034
    (polynomial_rings_mem_lem_144 hL2 1 (h_step_hyp_46616 q) hqs).2 core_arithmetic_exists_lem_758 artin_galois_eq_lem_3870
  have hA₀ : ConvexMeasureNs1540 𝔥 (τ 0) := by rw [h_le_hyp_8702]; exact hA₁
  have h_step_hyp_23572 : finrankDef_12 𝔥 (τ 0) = sd (τ 0) := by rw [h_le_hyp_8702]; exact h_step_hyp_48658
  have matrix_eq_zero_lem_168 := val_fld_6406 g M 𝒯 hl h_step_hyp_146 (arithmeticAction (Quotient.out x).1 '' V) 𝔥 N (val_le_lem_110 (arithmeticAction (h_step_hyp_46616 q').1 q')) τ w
    (hclosed _ V hV) h_step_hyp_40584 h_step_hyp_57534 hrk hw0 h_step_hyp_27034 hA₀ h_step_hyp_23572 h_step_hyp_39522
  have hVx : arithmeticAction (Quotient.out x).1 '' V = arithmeticAction (h_step_hyp_46616 q).1 '' V := by rw [← h_ideal_hyp_46]; exact hout q
  rw [h_le_hyp_8702, hVx] at matrix_eq_zero_lem_168
  exact ⟨q, h_mem_hyp_2486, val_fld_5644 g M 𝒯 hl (h_step_hyp_46616 q) V q hVs hqs matrix_eq_zero_lem_168⟩

theorem polynomial_rings_prop_lem_166 (f : SchemesCurvesNs450) {M b δ n : ℕ} {𝒯} {𝔉 : ArtinGaloisNs1088 g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : ConvexMeasureCellNs8 g M 𝒯) (h_step_hyp_146 : IsMatrixLinearExistsPred248 g M)
    (h_step_hyp_26672 : ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, 𝔉 (arithmeticAction γ.1 τ)) (h_step_hyp_54000 : ∀ τ, 𝔉 τ → CombinatoricsGraphNs10 c τ) (hCS : MatrixLinearNs1524 g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : IsCardAbsExistsPred4 g M 𝔉 C) :
    IsCardExistsPred92 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (matrixLinearDef_428 M) (IsMatrixLinearExistsPred94 M) δ n ((artin_galois_exists_of_submodule_lem g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS coreArithmeticDef_1500 hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := zmodZmodDef_10 f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl h_step_hyp_146 h_step_hyp_26672 h_step_hyp_54000 hCS hb' (hV.submodule_mem_lem_6 subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (polynomial_rings_prop_lem_1632 f.val_fld_3636 f.val_fld_4024 hl γ hV)) r T S hT hS coreArithmeticDef_1500 h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((artin_galois_exists_of_submodule_lem g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end CoreArithmeticNs1418.PolynomialRingsNs1114
