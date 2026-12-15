module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Foundations.TensorSpectrum.WittJetPolynomialsWittSubspaceEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def polynomial_rings_eq_lem_1228 (v : ConvexMeasureNs106 fun _ : Fin d => n) : WittJetPolynomials.V d := v.1

theorem inj_eq_lem_240 : Function.Injective (polynomial_rings_eq_lem_1228 : ConvexMeasureNs106 (fun _ : Fin d => n) → WittJetPolynomials.V d) :=
  fun _ _ h => Subtype.ext h

theorem witt_subspace_eq_lem_980 {ι : Type} [Fintype ι] [DecidableEq ι] : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 :=
  funext fun l => if_pos (Finset.mem_univ l)

theorem matrix_linear_eq_lem_7436 (a : CombinatoricsGraphNs4 fun _ : Fin d => n) :
    (Finsupp.weight (WittJetPolynomials.sumDef_514 p) (a.mapDomain polynomial_rings_eq_lem_1228) : ℝ) = deg_ne_lem p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : Finsupp.weight (WittJetPolynomials.sumDef_514 p) (a.mapDomain polynomial_rings_eq_lem_1228) =
      Finsupp.weight (IsWittSubspaceLePred124 p n Finset.univ) a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
    | single v k =>
      rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
      simp only [IsWittSubspaceLePred124, Finset.mem_univ, if_true, Nat.sub_self, add_zero, WittJetPolynomials.sumDef_514, polynomial_rings_eq_lem_1228]
  have h := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  rw [witt_subspace_eq_lem_980] at h
  rw [e, mul_div_assoc', eq_div_iff hp, h]

variable {K : Type} [Field K]

theorem supp_exists_lem_10 {Q : CoreArithmeticNs16 K fun _ : Fin d => n} {b : WittJetPolynomials.V d →₀ ℕ}
    (hb : b ∈ (rename polynomial_rings_eq_lem_1228 Q).support) : ∃ a ∈ Q.support, b = a.mapDomain polynomial_rings_eq_lem_1228 := by
  classical
  rw [support_rename_of_injective inj_eq_lem_240] at hb
  exact (Finset.mem_image.1 hb).imp fun a ⟨ha, e⟩ => ⟨ha, e.symm⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_176 {N : ℝ} {Q : CoreArithmeticNs16 K fun _ : Fin d => n} (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 N) :
    WittJetPolynomials.PolynomialRingsNs1934 (WittJetPolynomials.sumDef_514 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename polynomial_rings_eq_lem_1228 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 hb
  apply Nat.le_floor
  rw [matrix_linear_eq_lem_7436]
  gcongr
  exact supp_iff_lem_50.1 hQ a ha

theorem witt_subspace_prop_lem_764 {θ : ℝ} (hθ : 0 < θ) {Q : CoreArithmeticNs16 K fun _ : Fin d => n} (hQ : Q ∈ IsSubmoduleAbsLtPred6 p _ K 1 θ) :
    WittJetPolynomials.PolynomialRingsNs1090 (WittJetPolynomials.sumDef_514 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename polynomial_rings_eq_lem_1228 Q) := by
  have hc : (0 : ℝ) < (p : ℝ) ^ n / p := by have := (Fact.out : p.Prime).pos; positivity
  intro b hb
  obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 hb
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), matrix_linear_eq_lem_7436]
  gcongr
  exact supp_iff_lem_16.1 hQ a ha

theorem supp_abs_lt_lem (Q : CoreArithmeticNs16 K fun _ : Fin d => n) :
    rename polynomial_rings_eq_lem_1228 Q ∈ supported K {v : WittJetPolynomials.V d | WittJetPolynomials.wittPrimeDef_6 v < n * d} := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename polynomial_rings_eq_lem_1228 Q)).trans ?_
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 core_arithmetic_eq_lem_15176)
  show u.1.2 * d + (u.1.1 : ℕ) < n * d
  have h := Nat.mul_le_mul_right d (show u.1.2 + 1 ≤ n from u.2)
  rw [add_mul] at h
  have := u.1.1.2
  omega

theorem witt_subspace_eq_lem_216 (z : ArtinGaloisNs1088 p (Fin d) K) (Q : CoreArithmeticNs16 K fun _ : Fin d => n) :
    WittJetPolynomials.trans z (rename polynomial_rings_eq_lem_1228 Q) = rename polynomial_rings_eq_lem_1228 (mvpoly_poly_eq_lem_4 _ K z Q) := by
  rw [mvpoly_poly_eq_lem_4, witt_eq_lem_238, WittJetPolynomials.trans, WittJetPolynomials.ev, aeval_rename]
  change ev K (fun _ : Fin d => n) (fun i => WittJetPolynomials.IsAbelianHeightsLePred24 p K _ (z i) + WittJetPolynomials.threeSiteGhzOrWittVar p K i) Q = _
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) Q
  rw [ArtinGaloisNs1088.witt_eq_lem_4, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [ArtinGaloisNs1088.map, WittJetPolynomials.IsAbelianHeightsLePred24]
  · refine TruncatedWittVector.ext fun j => ?_
    simp [WittVector.coeff_truncate, ArtinGaloisNs1088.map, threeSiteGhzOrWittVar, WittJetPolynomials.threeSiteGhzOrWittVar, j.2, polynomial_rings_eq_lem_1228]
    exact (rename_X (R := K) polynomial_rings_eq_lem_1228 (⟨(i, j), j.2⟩ : ConvexMeasureNs106 fun _ : Fin d => n)).symm

omit [Fact p.Prime] in
theorem matrix_linear_eq_zero_of_card_lem_4 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  let S : Finset K := (Finset.range (D + 1)).image Nat.cast
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb => CharP.natCast_injOn_Iio K p
      (show a < p by simp at ha; omega) (show b < p by simp at hb; omega), Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S) (fun i => ?_) fun x hx => ?_
  · rw [hS]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    convert h (fun i => (k i : ℤ)) (fun i => by have := Finset.mem_range.1 (hk i); omega) using 3
    exact funext fun i => by simp [hkx]

theorem measurableDef_6 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoreArithmeticNs16 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨B, hB⟩ := WittJetPolynomials.mvpoly_poly_ne_zero_lem_54 (n * d) M
  refine ⟨B, fun p _ h_eq_hyp_7758 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_ne_zero_hyp_604
  have h_supp_mem_hyp_60 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    apply Nat.floor_le_of_le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := by gcongr
      _ = M * (θ * ((p : ℝ) ^ n / p)) := by ring
      _ ≤ M * ((⌊θ * ((p : ℝ) ^ n / p)⌋₊ : ℝ) + 1) := by gcongr; exact (Nat.lt_floor_add_one _).le
      _ = ((M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have h_eq_hyp_6570 : rename polynomial_rings_eq_lem_1228 Q ≠ 0 := fun h =>
    h_ne_zero_hyp_604 (rename_injective polynomial_rings_eq_lem_1228 inj_eq_lem_240 (h.trans (map_zero _).symm))
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_10776, h_step_hyp_4864⟩ := hB (WittJetPolynomials.witt_subspace_prop_lem_334 (p := p) (n := d) (k := K)) (rename polynomial_rings_eq_lem_1228 Q) _ _
    h_eq_hyp_6570 (supp_abs_lt_lem Q) (witt_subspace_prop_of_mvpoly_poly_lem_176 hQ) (Nat.succ_pos _) h_supp_mem_hyp_60
  obtain ⟨H₀, rfl, IsPolyCoeffNatDegLePred6⟩ := WittJetPolynomials.PolynomialRingsNs1666.witt_subspace_eq_lem_3194 h_eq_hyp_7758 h_step_hyp_10776
  apply h_ne_zero_hyp_280
  suffices hz : H₀ = 0 by rw [hz, map_zero]
  refine matrix_linear_eq_zero_of_card_lem_4 h_eq_hyp_7758 IsPolyCoeffNatDegLePred6 fun ω h_step_hyp_54794 => ?_
  have key := h_step_hyp_4864 (WittJetPolynomials.trans (wittDef_82 p K ω)) (WittJetPolynomials.witt_subspace_eq_of_witt_lem_70 _) (WittJetPolynomials.poly_eq_of_witt_lem _) (by
    rw [witt_subspace_eq_lem_216]
    exact witt_subspace_prop_lem_764 hθ (hω ω h_step_hyp_54794))
  rw [WittJetPolynomials.witt_subspace_eq_of_witt_mvpoly_lem_34, WittJetPolynomials.ev, aeval_rename] at key
  simpa [Function.comp_def, witt_coeff_eq_lem_84, aeval_eq_eval] using key

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
