module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEqPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def polynomial_rings_eq_lem_1228 (v : ConvexMeasureNs106 fun _ : Fin d => n) : WittJetPolynomials.V d := v.1

theorem inj_eq_lem_240 : Function.Injective (polynomial_rings_eq_lem_1228 : ConvexMeasureNs106 (fun _ : Fin d => n) → WittJetPolynomials.V d) := Subtype.val_injective

theorem witt_subspace_eq_lem_980 {ι : Type} [Fintype ι] [DecidableEq ι] : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [wittSubspaceDef_564]

theorem matrix_linear_eq_lem_7436 (a : CombinatoricsGraphNs4 fun _ : Fin d => n) :
    (Finsupp.weight (WittJetPolynomials.sumDef_514 p) (a.mapDomain polynomial_rings_eq_lem_1228) : ℝ) = deg_ne_lem p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (WittJetPolynomials.sumDef_514 p) (a.mapDomain polynomial_rings_eq_lem_1228) = Finsupp.weight (IsWittSubspaceLePred124 p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj inj_eq_lem_240]
    simp [IsWittSubspaceLePred124, WittJetPolynomials.sumDef_514, polynomial_rings_eq_lem_1228]
  rw [e, ← mul_div_assoc, ← witt_subspace_eq_lem_980, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem supp_exists_lem_10 {Q : CoreArithmeticNs16 K fun _ : Fin d => n} {b : WittJetPolynomials.V d →₀ ℕ} (hb : b ∈ (rename polynomial_rings_eq_lem_1228 Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain polynomial_rings_eq_lem_1228 := by
  classical
  rw [support_rename_of_injective inj_eq_lem_240, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_176 {N : ℝ} {Q : CoreArithmeticNs16 K fun _ : Fin d => n} (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 N) :
    WittJetPolynomials.PolynomialRingsNs1934 (WittJetPolynomials.sumDef_514 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename polynomial_rings_eq_lem_1228 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 hb
  refine Nat.le_floor ?_
  rw [matrix_linear_eq_lem_7436]
  exact mul_le_mul_of_nonneg_right (supp_iff_lem_50.1 hQ a ha) (by positivity)

theorem witt_subspace_prop_lem_764 {θ : ℝ} (hθ : 0 < θ) {Q : CoreArithmeticNs16 K fun _ : Fin d => n} (hQ : Q ∈ IsSubmoduleAbsLtPred6 p _ K 1 θ) :
    WittJetPolynomials.PolynomialRingsNs1090 (WittJetPolynomials.sumDef_514 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename polynomial_rings_eq_lem_1228 Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [matrix_linear_eq_lem_7436]
  exact mul_lt_mul_of_pos_right (supp_iff_lem_16.1 hQ a ha) (by positivity)

theorem supp_abs_lt_lem (Q : CoreArithmeticNs16 K fun _ : Fin d => n) :
    rename polynomial_rings_eq_lem_1228 Q ∈ supported K {v : WittJetPolynomials.V d | WittJetPolynomials.wittPrimeDef_6 v < n * d} := by
  classical
  rw [mem_supported]
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename polynomial_rings_eq_lem_1228 Q (Finset.mem_coe.1 core_arithmetic_eq_lem_15176))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem witt_subspace_eq_lem_216 (z : ArtinGaloisNs1088 p (Fin d) K) (Q : CoreArithmeticNs16 K fun _ : Fin d => n) :
    WittJetPolynomials.trans z (rename polynomial_rings_eq_lem_1228 Q) = rename polynomial_rings_eq_lem_1228 (mvpoly_poly_eq_lem_4 _ K z Q) := by
  have e : WittJetPolynomials.trans z (rename polynomial_rings_eq_lem_1228 Q) =
      ev K (fun _ : Fin d => n) (fun i => WittJetPolynomials.IsAbelianHeightsLePred24 p K (MvPolynomial (WittJetPolynomials.V d) K) (z i) + WittJetPolynomials.threeSiteGhzOrWittVar p K i) Q := by
    rw [WittJetPolynomials.trans, WittJetPolynomials.ev, aeval_rename]
    rfl
  rw [e, mvpoly_poly_eq_lem_4, witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) Q
  rw [ArtinGaloisNs1088.witt_eq_lem_4, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [ArtinGaloisNs1088.map, WittJetPolynomials.IsAbelianHeightsLePred24]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) polynomial_rings_eq_lem_1228 (⟨(i, j), j.2⟩ : ConvexMeasureNs106 fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, ArtinGaloisNs1088.map, threeSiteGhzOrWittVar, WittJetPolynomials.threeSiteGhzOrWittVar, j.2, polynomial_rings_eq_lem_1228]

omit [Fact p.Prime] in
theorem matrix_linear_eq_zero_of_card_lem_4 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem measurableDef_6 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoreArithmeticNs16 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WittJetPolynomials.mvpoly_poly_ne_zero_lem_54 (n * d) M
  refine ⟨D, fun p _ h_step_hyp_15138 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_ne_zero_hyp_604
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_supp_mem_hyp_60 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_step_hyp_10776, h_step_hyp_4864⟩ := hD (WittJetPolynomials.witt_subspace_prop_lem_334 (p := p) (n := d) (k := K)) (rename polynomial_rings_eq_lem_1228 Q) _ _
    (fun h => h_ne_zero_hyp_604 (rename_injective polynomial_rings_eq_lem_1228 inj_eq_lem_240 (by simpa using h))) (supp_abs_lt_lem Q) (witt_subspace_prop_of_mvpoly_poly_lem_176 hQ)
    (Nat.succ_pos _) h_supp_mem_hyp_60
  obtain ⟨H₀, rfl, IsPolyCoeffNatDegLePred6⟩ := WittJetPolynomials.PolynomialRingsNs1666.witt_subspace_eq_lem_3194 h_step_hyp_15138 h_step_hyp_10776
  refine hH ?_
  rw [matrix_linear_eq_zero_of_card_lem_4 h_step_hyp_15138 IsPolyCoeffNatDegLePred6 fun ω h => ?_, map_zero]
  have h2 := h_step_hyp_4864 (WittJetPolynomials.trans (wittDef_82 p K ω)) (WittJetPolynomials.witt_subspace_eq_of_witt_lem_70 _) (WittJetPolynomials.poly_eq_of_witt_lem _) (by
    rw [witt_subspace_eq_lem_216]
    exact witt_subspace_prop_lem_764 hθ (hω ω h))
  rw [WittJetPolynomials.witt_subspace_eq_of_witt_mvpoly_lem_34, WittJetPolynomials.ev, aeval_rename] at h2
  simpa [Function.comp_def, witt_coeff_eq_lem_84, aeval_eq_eval] using h2

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
