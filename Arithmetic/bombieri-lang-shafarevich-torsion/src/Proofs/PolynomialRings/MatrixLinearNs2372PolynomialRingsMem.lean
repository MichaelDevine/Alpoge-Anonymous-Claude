import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs642

private theorem polynomial_rings_mem_lem_144 (hL2 : ArtinGaloisNs94) (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) ∧ arithmeticAction δ.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : combinatoricsGraphDef_32 (γ * δ).1 = combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 δ.1 := by
    ext i j
    simp [combinatoricsGraphDef_32, Matrix.mul_apply]
  obtain ⟨h_mem_hyp_26, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_mem_hyp_26⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem polynomial_rings_eq_lem_174 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  have matrix_linear_le_lem_796 : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 := by
    ext i j
    simp [combinatoricsGraphDef_32, Matrix.one_apply]
  rw [(hL2 g).1, matrix_linear_le_lem_796, ((hL2 g).2.2.1 τ).1]

private theorem core_arithmetic_eq_lem_17706 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 τ) = τ := by
  rw [← (polynomial_rings_mem_lem_144 hL2 _ _ hτ).1, inv_mul_cancel, polynomial_rings_eq_lem_174 hL2]

private theorem polynomial_rings_eq_lem_3044 (hL2 : ArtinGaloisNs94) {M : ℕ} {V : Set (ArtinGaloisNs1088 g)} (hV : Closed2 (artinGaloisDef_872 M) V)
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

private theorem polynomial_rings_eq_lem_4958 (hL2 : ArtinGaloisNs94) (val_fld_5648 : PolynomialRingsNs2336) (γ : IsMultiplicativeSpectrumPoint g) {p : ArtinGaloisNs1088 g} (hp : p ∈ absDef_314 g)
    {𝔥 : Lie g} {N : ℕ} (hA : ConvexMeasureNs1540 𝔥 p) (h_finrank_le_hyp_74 : finrankDef_12 𝔥 p = sd p) (hD : SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N) :
    ∃ h_step_hyp_41076 : Lie g, ConvexMeasureNs1540 h_step_hyp_41076 (arithmeticAction γ.1 p) ∧ finrankDef_12 h_step_hyp_41076 (arithmeticAction γ.1 p) = sd (arithmeticAction γ.1 p) ∧ SchemesCurvesNs30 (h_step_hyp_41076 : Set (AbelianHeightsNs14 g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, matrix_linear_exists_lem_288, h_prod_mem_hyp_4⟩ := val_fld_5648 g _ hα
  obtain ⟨h_step_hyp_41076, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_prod_mem_hyp_4 𝔥 h_step_hyp_41076 h'
  obtain ⟨-, -, hadm, -, h_finrank_le_hyp_122⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨h_step_hyp_41076, hadm hA, by rw [h_finrank_le_hyp_122, h_finrank_le_hyp_74, (matrix_linear_exists_lem_288 p hp).2.1], hden γ rfl N hD⟩

private theorem polynomial_rings_eq_lem_3068 (hL2 : ArtinGaloisNs94) (val_fld_5648 : PolynomialRingsNs2336) (γ : IsMultiplicativeSpectrumPoint g) {p : ArtinGaloisNs1088 g} (hp : p ∈ absDef_314 g) :
    sd (arithmeticAction γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((val_fld_5648 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem polynomial_rings_eq_lem_3416 (val_fld_5750 : MatrixLinearNs2856) (val_fld_4274 : ArtinGaloisNs2432) (h_step_hyp_24254 : IsMatrixLinearIffPred70) {𝔥 : Lie g} {N : ℕ} {v : PlacedSiteTensor g ℤ}
    {p q : ArtinGaloisNs1088 g} (hA : ConvexMeasureNs1540 𝔥 p) (h_finrank_le_hyp_74 : finrankDef_12 𝔥 p = sd p) (core_arithmetic_eq_lem_15176 : MatrixLinearNs80 𝔥 N v) (hq : q ∈ absDef_314 g)
    (hk : WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : ConvexMeasureNs1540 𝔥 q ∧ finrankDef_12 𝔥 q = sd q := by
  obtain ⟨h_step_hyp_32212, hdom, hdn, hda, -⟩ := (val_fld_4274 g p).2.1 𝔥 hA
  have hnq : ArtinGaloisNs1668 𝔥 q := (h_step_hyp_24254 g 𝔥 N v p h_step_hyp_32212 core_arithmetic_eq_lem_15176 q hq).1 hk
  have h_diff_hyp_96 : q ∈ IsAbsExistsPred6 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 h_diff_hyp_96, ?_⟩
  rw [((val_fld_5750 g 𝔥 p h_step_hyp_32212).2.1 q (hdom ▸ h_diff_hyp_96)).2.2, h_finrank_le_hyp_74, hs]

private theorem polynomial_rings_prop_of_abs_lem_38 (val_fld_4274 : ArtinGaloisNs2432) (h_step_hyp_24254 : IsMatrixLinearIffPred70) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔩 τ →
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

end PolynomialRingsNs642

end MatrixLinearNs2372

theorem MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_eq_lem_1360 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.IsMatrixLinearIffPred70 → MatrixLinearNs2372.IsAbsExistsPred70 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.MatrixLinearNs352 → MatrixLinearNs2372.PolynomialRingsNs1402 → MatrixLinearNs2372.PolynomialRingsNs736 := by
  intro hL2 val_fld_5750 val_fld_4274 val_fld_5648 h_step_hyp_24254 val_fld_3632 hA2 h_eq_hyp_1492 val_fld_6406 val_fld_5644 g M 𝒯 c hl h_step_hyp_146 hc h_step_hyp_26672 h_card_hyp_132 V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, h_step_hyp_10712, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ absDef_314 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose CoreArithmeticNs2664 h_eq_hyp_6460 using fun x : Q => h_card_hyp_132 (arithmeticAction (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨IsTendstoNeZeroPred2, hCS⟩ := val_fld_3632 g c hc
  set K : ℝ := max IsTendstoNeZeroPred2 1 with h_step_hyp_26958
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (CoreArithmeticNs2664 x) 0 with h_step_hyp_21066
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS coreArithmeticDef_1500 hcard
  have hγ : ∀ τ, ∃ γ : IsMultiplicativeSpectrumPoint g, τ ∈ absDef_314 g → CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ) := by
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
    exact PolynomialRingsNs642.polynomial_rings_eq_lem_3044 hL2 hV (h_step_hyp_10712 V hV) _ _ h.2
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
    obtain ⟨h_step_hyp_41076, h'⟩ := PolynomialRingsNs642.polynomial_rings_eq_lem_4958 hL2 val_fld_5648 (h_step_hyp_46616 p) hps hA h_finrank_le_hyp_74 hD
    exact ⟨h_step_hyp_41076, N, h_step_hyp_44056, h'⟩
  have core_arithmetic_eq_lem_15176 : ∀ τ : ArtinGaloisNs1088 g, ∃ v : PlacedSiteTensor g ℤ, (∃ p ∈ S, τ = arithmeticAction (h_step_hyp_46616 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      ConvexMeasureNs1540 𝔥 τ ∧ finrankDef_12 𝔥 τ = sd τ ∧ MatrixLinearNs80 𝔥 N v ∧ WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = arithmeticAction (h_step_hyp_46616 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_step_hyp_44056, hA, h_finrank_le_hyp_74, hD⟩ := h_mem_hyp_568 p hp
      obtain ⟨v, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782⟩ := PolynomialRingsNs642.polynomial_rings_prop_of_abs_lem_38 val_fld_4274 h_step_hyp_24254 hCS (le_max_left _ _) hK0
        (h_step_hyp_11924 p (hVs (hS p hp).1)) h_step_hyp_44056 hA hD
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
      rw [(PolynomialRingsNs642.polynomial_rings_mem_lem_144 hL2 _ _ hqs).1, ← show arithmeticAction (h_step_hyp_46616 p).1 p = arithmeticAction (h_step_hyp_46616 q).1 q from hpq,
        PolynomialRingsNs642.core_arithmetic_eq_lem_17706 hL2 _ hps]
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
      have h1 : CoreArithmeticNs2664 x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (CoreArithmeticNs2664 y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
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
    rw [PolynomialRingsNs642.polynomial_rings_eq_lem_3068 hL2 val_fld_5648 _ hqs, PolynomialRingsNs642.polynomial_rings_eq_lem_3068 hL2 val_fld_5648 _ (hVs (hS q' h_step_hyp_38794).1), (h_mem_hyp_568 q h_mem_hyp_2486).1,
      (h_mem_hyp_568 q' h_step_hyp_38794).1]
  obtain ⟨hA₁, h_step_hyp_48658⟩ := PolynomialRingsNs642.polynomial_rings_eq_lem_3416 val_fld_5750 val_fld_4274 h_step_hyp_24254 hA h_finrank_le_hyp_74 h_step_hyp_27034
    (PolynomialRingsNs642.polynomial_rings_mem_lem_144 hL2 1 (h_step_hyp_46616 q) hqs).2 core_arithmetic_exists_lem_758 artin_galois_eq_lem_3870
  have hA₀ : ConvexMeasureNs1540 𝔥 (τ 0) := by rw [h_le_hyp_8702]; exact hA₁
  have h_step_hyp_23572 : finrankDef_12 𝔥 (τ 0) = sd (τ 0) := by rw [h_le_hyp_8702]; exact h_step_hyp_48658
  have matrix_eq_zero_lem_168 := val_fld_6406 g M 𝒯 hl h_step_hyp_146 (arithmeticAction (Quotient.out x).1 '' V) 𝔥 N (val_le_lem_110 (arithmeticAction (h_step_hyp_46616 q').1 q')) τ w
    (hclosed _ V hV) h_step_hyp_40584 h_step_hyp_57534 hrk hw0 h_step_hyp_27034 hA₀ h_step_hyp_23572 h_step_hyp_39522
  have hVx : arithmeticAction (Quotient.out x).1 '' V = arithmeticAction (h_step_hyp_46616 q).1 '' V := by rw [← h_ideal_hyp_46]; exact hout q
  rw [h_le_hyp_8702, hVx] at matrix_eq_zero_lem_168
  exact ⟨q, h_mem_hyp_2486, val_fld_5644 g M 𝒯 hl (h_step_hyp_46616 q) V q hVs hqs matrix_eq_zero_lem_168⟩
