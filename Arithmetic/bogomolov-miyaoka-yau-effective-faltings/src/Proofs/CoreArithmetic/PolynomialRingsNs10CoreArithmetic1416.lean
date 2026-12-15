import Proofs.CoreArithmetic.PolynomialRingsNs10PolynomialRingsPred54

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10

open Set Filter Topology Metric
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)

namespace CoreArithmeticNs3642

theorem core_arithmetic_prop_lem_1416 {g n N : ℕ} {e : ℤ} {M M₁ D : ℂ → SchemesCurvesNs12 ℂ g n} (h : IsModel M N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), M₁ s = M s) : IsModel M₁ N e D := by
  obtain ⟨hN, r, hr, hd, core_arithmetic_eq_lem_15176, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → M₁ (s ^ N) = M (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun p => (hd p).mono hsub,
    fun s hs => core_arithmetic_eq_lem_15176 s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (sdiff_subset_sdiff_left hsub)).congr fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem core_arithmetic_prop_lem_702 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {β β' : X → ℝ}
    (h : U.EffectiveForm β) (he : ∀ x ∈ U.Ω, β x = β' x) : U.EffectiveForm β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by
    simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem core_arithmetic_prop_lem_138 {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X 0} (hU : U.IsMatrixLinearEqPred1430)
    (β : X → ℝ) : U.EffectiveForm β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1,
    ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩, fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by
      rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

theorem core_arithmetic_eq_lem_1202 {g n : ℕ} {M M' : SchemesCurvesNs12 ℂ g n} (hg : M.card_le_of_prime_lem_16 = M'.card_le_of_prime_lem_16)
    (he : ∀ p, M.wittSubspaceDef_20 p = M'.wittSubspaceDef_20 p) : M = M' := by
  obtain ⟨⟨S, f⟩, v⟩ := M
  obtain ⟨⟨S', f'⟩, v'⟩ := M'
  simp only at hg
  subst hg
  have hf : f = f' := by
    funext j
    ext m
    have := he (Sum.inl (j, m + j))
    simpa [SchemesCurvesNs12.wittSubspaceDef_20, Genus.CoreArithmeticNs2430.c] using this
  have core_arithmetic_eq_lem_15176 : v = v' := by
    funext i j
    exact he (Sum.inr (i, j))
  subst hf
  subst core_arithmetic_eq_lem_15176
  rfl

theorem core_arithmetic_dvd_lem_132 {g n : ℕ} (p : WittSubspaceNs16 n) (hp : p ∈ (matrixLinearDef_1230 g n).filter fun p => 0 < p.mvpolyPolyIdealDef) :
    p.mvpolyPolyIdealDef.toNat ∣ small g := by
  have hB : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 4 * g + 1 ≤ (4 * g + 2) ^ 2 := by nlinarith
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, hw⟩ := hp
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · rw [matrixLinearDef_1230, Finset.inl_mem_disjSum, Genus.matrixLinearDef_1230, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inl] at hw ⊢
    have core_arithmetic_exists_lem_718 : w ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; exact hp.2.2
    have := Int.toNat_le.2 core_arithmetic_exists_lem_718
    exact Nat.dvd_factorial (by omega) (by omega)
  · rw [matrixLinearDef_1230, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inr, Int.toNat_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)

end CoreArithmeticNs3642

theorem CoreArithmeticNs3642 : IsCoreArithmeticEqPred1190 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_11594 matrixLinearDef_792 matrix_linear_mem_of_mvpoly_poly_lem_134 constant g n k S₀ X _ U M ψ hg hU hψ absDef_164 sumDef_264 h_step_hyp_7706
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  let M' : X → SchemesCurvesNs12 ℂ g n := fun x => if x ∈ U.Ω then M x else M x₀
  have hM' : ∀ x ∈ U.Ω, M' x = M x := fun x hx => by simp [M', hx]
  have core_arithmetic_eq_lem_7230 : ∀ x, (M' x).IsForm S₀ ∧ IsIntegrallyClosed (M' x).ring := fun x => by
    by_cases hx : x ∈ U.Ω
    · rw [hM' x hx]; exact sumDef_264 x hx
    · have e : M' x = M x₀ := by simp [M', hx]
      rw [e]; exact sumDef_264 x₀ hx₀
  have h_step_hyp_48954 : ∀ p, U.MatrixLinearNs1264 fun x => (M' x).wittSubspaceDef_20 p := fun p =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 k X U hU.1).2.2.1 _ _ (absDef_164 p) fun x hx => by simp only [hM' x hx]
  have h_step_hyp_44144 : ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∃ N e D, IsModel (M' ∘ σ) N e D ∧ IsLogNormAbsEventuallyPred σ ψ (-e / N) := by
    intro σ hσ
    obtain ⟨N, e, D, hD, ho⟩ := h_step_hyp_7706 σ hσ
    exact ⟨N, e, D, CoreArithmeticNs3642.core_arithmetic_prop_lem_1416 hD (hσ.1.mono fun s hs => hM' _ hs.2), ho⟩
  have h_eq_hyp_5294 : ∀ C : MatrixLinearNs626 X 1, C.IsMvpolyPolyAbsNeZeroPred2 → (∀ f, U.MatrixLinearNs1264 f → C.MatrixLinearNs1264 f) →
      (∀ σ, C.IsMvpolyPolyCoeffEqZeroPred2 σ → U.IsMvpolyPolyCoeffEqZeroPred2 σ) →
        IsPolynomialRingsPropPred54 C ψ (fun p x => (M' x).wittSubspaceDef_20 p) (fun p => p.mvpolyPolyIdealDef.toNat) (∑ i ∈ S₀, i) :=
    fun C hC hm ha => matrixLinearDef_792 g n S₀ X C M' ψ hg hC (fun p => hm _ (h_step_hyp_48954 p)) core_arithmetic_eq_lem_7230
      fun σ hσ => h_step_hyp_44144 σ (ha σ hσ)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain _ | k := k
    · exact CoreArithmeticNs3642.core_arithmetic_prop_lem_138 hU _
    have hnz : ∀ x ∈ U.Ω, ∃ p ∈ (matrixLinearDef_1230 g n).filter (fun p => 0 < p.mvpolyPolyIdealDef),
        (fun p x => (M' x).wittSubspaceDef_20 p) p x ≠ 0 := by
      intro x hx
      simp only [hM' x hx]
      obtain ⟨⟨⟨core_arithmetic_eq_lem_15176, -, hn, -⟩, -⟩, hi⟩ := sumDef_264 x hx
      by_contra! h0
      obtain ⟨h1, h2, -⟩ := core_arithmetic_eq_lem_11594.val_fld_4366 ℂ g (M x).toCoreArithmeticNs2430 hg core_arithmetic_eq_lem_15176
      refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
      simp only [Genus.matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc] at hp
      have := h0 (Sum.inl p) (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, hp.2.2⟩⟩),
        by simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inl]; omega⟩)
      simpa [SchemesCurvesNs12.wittSubspaceDef_20] using this
    refine CoreArithmeticNs3642.core_arithmetic_prop_lem_702 (matrix_linear_mem_of_mvpoly_poly_lem_134 k (small g) (∑ i ∈ S₀, i) X (WittSubspaceNs16 n) U ψ
      (fun p x => (M' x).wittSubspaceDef_20 p) (fun p => p.mvpolyPolyIdealDef.toNat)
      ((matrixLinearDef_1230 g n).filter fun p => 0 < p.mvpolyPolyIdealDef) hU hψ h_step_hyp_48954 (Nat.factorial_pos _)
      CoreArithmeticNs3642.core_arithmetic_dvd_lem_132 hnz h_eq_hyp_5294 ε hε) fun x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply, SchemesCurvesNs12.mass_2, hM' x hx]
  · rintro rfl hle -
    have hc := constant (∑ i ∈ S₀, i) X (WittSubspaceNs16 n) U ψ (fun p x => (M' x).wittSubspaceDef_20 p)
      (fun p => p.mvpolyPolyIdealDef.toNat) hU h_step_hyp_48954 (matrixLinearDef_792 g n S₀ X U M' ψ hg hU.1 h_step_hyp_48954 core_arithmetic_eq_lem_7230 h_step_hyp_44144) hle
    refine ⟨M x₀, fun x hx => CoreArithmeticNs3642.core_arithmetic_eq_lem_1202 ?_ fun p => ?_⟩
    · exact (sumDef_264 x hx).1.1.2.2.2.trans (sumDef_264 x₀ hx₀).1.1.2.2.2.symm
    · simpa only [hM' x hx, hM' x₀ hx₀] using hc p x hx x₀ hx₀

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10
