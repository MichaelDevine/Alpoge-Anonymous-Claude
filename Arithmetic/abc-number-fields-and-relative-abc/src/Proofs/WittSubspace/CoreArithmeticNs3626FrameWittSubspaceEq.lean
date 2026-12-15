import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart3

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (primeZmodDef_40)

private theorem witt_subspace_eq_lem_1138 {α L : Type} [Lattice L] {f g : α → L} {x : ArtinGaloisJoinNs α} (h : x.CoreArithmeticNs186 fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section CoreArithmeticNs3364
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def IsWittSubspaceEqZeroPred6 {V : Type} [Zero V] (x : G.CoreArithmeticModNs dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem witt_subspace_eq_lem_504 {V : Type} [Zero V] (s : CoreArithmeticNs3364) (β : G.WittSubspaceNs122 dep) : (G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s (V := V) β).CoreArithmeticNs186 IsWittSubspaceEqZeroPred6 :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem core_arithmetic_prop_lem_3962 {V : Type} [Zero V] (s : CoreArithmeticNs3364) : (G.CoreArithmeticNs3364.M dep s (V := V)).CoreArithmeticNs186 IsWittSubspaceEqZeroPred6 := by
  unfold G.CoreArithmeticNs3364.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (ArtinGaloisJoinNs.abs_iff_lem_158 _ _ _).2 ⟨witt_subspace_eq_lem_504 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact witt_subspace_eq_lem_504 s β

private theorem core_arithmetic_prop_lem_1902 {V : Type} [Zero V] (s : CoreArithmeticNs3364) : (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V)).CoreArithmeticNs186 IsWittSubspaceEqZeroPred6 := by
  refine ⟨core_arithmetic_prop_lem_3962 s, (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem witt_subspace_prop_lem_410 {V V' : Type} [Zero V] [Zero V'] (s : CoreArithmeticNs3364) :
    (G.CoreArithmeticNs3364.M dep s (V := V)).map (G.CoreArithmeticModNs.map fun _ => (0 : V')) = G.CoreArithmeticNs3364.M dep s (V := V') := by
  unfold G.CoreArithmeticNs3364.M
  rcases h : (Finset.univ : Finset (G.WittSubspaceNs122 dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_18496, List.map_map]
    rfl

private theorem witt_subspace_prop_lem_316 {V V' : Type} [Zero V] [Zero V'] (s : CoreArithmeticNs3364) :
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V)).map (G.CoreArithmeticModNs.map fun _ => (0 : V')) = G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V') := by
  unfold G.CoreArithmeticNs3364.CoreArithmeticNs16
  show ArtinGaloisJoinNs.polynomial_rings_eq_lem_4 _ (ArtinGaloisJoinNs.inf _ _) = ArtinGaloisJoinNs.inf _ _
  rw [ArtinGaloisJoinNs.polynomial_rings_eq_lem_4]
  congr 1
  · exact witt_subspace_prop_lem_410 s
  · rw [ArtinGaloisJoinNs.core_arithmetic_eq_lem_9694, List.map_map]
    rfl

private theorem witt_subspace_prop_lem_1032 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : CoreArithmeticNs3364) (f : G.CoreArithmeticModNs dep V → L)
    (g : G.CoreArithmeticModNs dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.CoreArithmeticNs3364.M dep s (V := V)).eval f = (G.CoreArithmeticNs3364.M dep s (V := V')).eval g := by
  rw [← witt_subspace_prop_lem_410 (V := V) (V' := V') s, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12]
  refine witt_subspace_eq_lem_1138 (ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun x hx => ?_) (core_arithmetic_prop_lem_3962 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem witt_subspace_prop_lem_680 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : CoreArithmeticNs3364) (f : G.CoreArithmeticModNs dep V → L)
    (g : G.CoreArithmeticModNs dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V)).eval f = (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V')).eval g := by
  rw [← witt_subspace_prop_lem_316 (V := V) (V' := V') s, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12]
  refine witt_subspace_eq_lem_1138 (ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun x hx => ?_) (core_arithmetic_prop_lem_1902 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end CoreArithmeticNs3364

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_lt_lem_332 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.MatrixLinearNs1586 dep → M) :
    G.matrix_linear_exists_lem dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.matrix_linear_exists_lem]

omit [Fintype ι] in
private theorem matrix_zmod_eq_lem_30 : Matrix.of (zmodDef_304 dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [zmodDef_304]
  · simp [zmodDef_304, h, Ne.symm h]

private theorem lin_indep_prop_lem_46 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (core_arithmetic_eq_lem_15176 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at core_arithmetic_eq_lem_15176 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := core_arithmetic_eq_lem_15176 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := core_arithmetic_eq_lem_15176 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem witt_subspace_prop_of_matrix_prime_lem {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (WittSubspaceNs46 p)}
    (h : IsFrame M) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (χ : WittSubspaceNs46 p) : IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact lin_indep_prop_lem_46 h coeff_ne_zero_of_val_lem _

private theorem matrix_coeff_eq_lem_16 : IsFrame (Matrix.of (zmodDef_304 dep p)) := by
  unfold IsFrame
  have e : (fun α l => (Matrix.of (zmodDef_304 dep p) α l).coeff 0) = fun α => Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) (G.MatrixLinearNs1586 dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [zmodDef_304]
    · simp [zmodDef_304, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def poly_tot_deg_mem_of_mvpoly_lem (z : ι → WittSubspaceNs46 p) (S : Finset (G.WittSubspaceNs122 dep)) : G.MatrixLinearNs1586 dep → G.MatrixLinearNs1586 dep → WittSubspaceNs46 p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then zmodDef_304 dep p α + z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1) • zmodDef_304 dep p (α.1, true)
  else zmodDef_304 dep p α

omit [Fintype ι] in
private theorem witt_subspace_eq_lem_2930 (z : ι → WittSubspaceNs46 p) : poly_tot_deg_mem_of_mvpoly_lem z (∅ : Finset (G.WittSubspaceNs122 dep)) = zmodDef_304 dep p := by
  funext α
  simp [poly_tot_deg_mem_of_mvpoly_lem]

private theorem matrix_lt_lem_66 (z : ι → WittSubspaceNs46 p) : poly_tot_deg_mem_of_mvpoly_lem z (Finset.univ : Finset (G.WittSubspaceNs122 dep)) = G.matrix_linear_exists_lem dep z (zmodDef_304 dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [poly_tot_deg_mem_of_mvpoly_lem, G.matrix_linear_exists_lem]

omit [Fintype ι] in
private theorem matrix_eq_lem_2358 (z : ι → WittSubspaceNs46 p) {S : Finset (G.WittSubspaceNs122 dep)} {β : G.WittSubspaceNs122 dep} (hβ : β ∉ S) :
    Matrix.of (poly_tot_deg_mem_of_mvpoly_lem z (insert β S)) = (Matrix.of (poly_tot_deg_mem_of_mvpoly_lem z S)).updateRow (β, false)
      (Matrix.of (poly_tot_deg_mem_of_mvpoly_lem z S) (β, false) + ((p : WittSubspaceNs46 p) ^ 0 * z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) • Matrix.of (poly_tot_deg_mem_of_mvpoly_lem z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [poly_tot_deg_mem_of_mvpoly_lem, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [poly_tot_deg_mem_of_mvpoly_lem, this]
    · simp [poly_tot_deg_mem_of_mvpoly_lem]

variable [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

private theorem matrix_eq_of_zmod_lem_4 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (z : ι → WittSubspaceNs46 p) {s t : G.WittSubspaceNs122 dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.WittSubspaceNs122 dep)) :
    IsFrame (Matrix.of (poly_tot_deg_mem_of_mvpoly_lem z S)) ∧
      ξ E (Matrix.of (poly_tot_deg_mem_of_mvpoly_lem z S)) (G.wt dep s t) = ξ E (Matrix.of (zmodDef_304 dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [witt_subspace_eq_lem_2930]; exact ⟨matrix_coeff_eq_lem_16, rfl⟩
  | insert β S hβ ih =>
    rw [matrix_eq_lem_2358 z hβ]
    have ne : ((β, false) : G.MatrixLinearNs1586 dep) ≠ (β, true) := by simp
    refine ⟨witt_subspace_prop_of_matrix_prime_lem ih.1 ne _, ?_⟩
    rw [hξ.wittSubspaceDef_454 E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p}
  {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)}

private theorem witt_subspace_eq_lem_2050 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (σ : ℝ) (a b : G.WittSubspaceNs122 dep → ℝ≥0)
    (e : ℝ) : matrixDef_172 ξ E (zmodDef_304 dep p) σ ⟨0, a, b, e⟩ = G.primeZmodDef_38 ζ E σ ⟨0, a, b, e⟩ := by
  unfold matrixDef_172 G.primeZmodDef_38
  rw [abs_lt_lem_332, abs_lt_lem_332, matrix_zmod_eq_lem_30]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem witt_subspace_eq_lem_520 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (σ : ℝ) (z : ι → WittSubspaceNs46 p)
    {a b : G.WittSubspaceNs122 dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    matrixDef_172 ξ E (G.matrix_linear_exists_lem dep z (zmodDef_304 dep p)) σ ⟨0, a, b, e⟩ = matrixDef_172 ξ E (zmodDef_304 dep p) σ ⟨0, a, b, e⟩ := by
  unfold matrixDef_172
  rw [abs_lt_lem_332, abs_lt_lem_332, ← matrix_lt_lem_66]
  beta_reduce
  rw [(matrix_eq_of_zmod_lem_4 hξ hE z hab _).2]
end Values

theorem witt_subspace_eq_lem_3224 : PrimeZmodStruct2 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.IsAbsExistsPred204
  have hE := d.deriv_norm_eventually_lem
  have hB : Nonempty (G.WittSubspaceNs122 dep) := ⟨hT.choose⟩
  have h_step_hyp_61032 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.abelian_heights_eq_lem_1160]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.matrix_linear_mem_of_mvpoly_poly_lem_134] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have h_eq_hyp_6110 := ok.combinatorics_graph_lt_lem_578
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have artin_galois_lt_lem_414 : 0 < c := Real.sqrt_pos.2 hq
  have h_step_hyp_39928 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : CoreArithmeticNs3364 := ⟨c, P.ε, artin_galois_lt_lem_414, hε⟩
  set σ := P.A / c with hσ
  have h_ne_zero_hyp_300 : σ ≠ 0 := (div_pos h_eq_hyp_6110 artin_galois_lt_lem_414).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have h_supp_mem_hyp_60 : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, h_step_hyp_39928]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.abelian_heights_eq_lem_1160
  let x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → WittSubspaceNs46 p)) :=
    G.CoreArithmeticNs3364.M dep s ⊓ .atom ⟨0, polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T), 0, a / σ⟩ ⊔ G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s
  have MatrixLinearNs2462 : (G.CoreArithmeticNs3364.M dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) = d.polynomial_rings_eq_lem_2166.M P :=
    (witt_subspace_prop_lem_1032 s (matrixDef_172 ξ E (zmodDef_304 dep p) σ) (G.primeZmodDef_38 ζ E σ) (witt_subspace_eq_lem_2050 hξ hE σ)).trans (G.ConvexMeasureFiniteNs.zmod_eq_lem_286 d hB hA)
  have h_mem_hyp_836 : (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) = d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P :=
    (witt_subspace_prop_lem_680 s (matrixDef_172 ξ E (zmodDef_304 dep p) σ) (G.primeZmodDef_38 ζ E σ) (witt_subspace_eq_lem_2050 hξ hE σ)).trans (G.ConvexMeasureFiniteNs.measurable_abs_zmod_exists_lem d hB hA h_supp_mem_hyp_60 hΔ)
  have PolynomialRingsNs1530 : (G.CoreArithmeticNs3364.M dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (G.matrix_linear_exists_lem dep z (zmodDef_304 dep p)) σ) = d.polynomial_rings_eq_lem_2166.M P := by
    rw [← MatrixLinearNs2462]
    exact witt_subspace_eq_lem_1138 (ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact witt_subspace_eq_lem_520 hξ hE σ z hab e)
      (core_arithmetic_prop_lem_3962 s))
  have h_eq_hyp_5160 : (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (G.matrix_linear_exists_lem dep z (zmodDef_304 dep p)) σ) = d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
    rw [← h_mem_hyp_836]
    exact witt_subspace_eq_lem_1138 (ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact witt_subspace_eq_lem_520 hξ hE σ z hab e)
      (core_arithmetic_prop_lem_1902 s))
  have h_step_hyp_33452 : (matrixDef_172 ξ E (G.matrix_linear_exists_lem dep z (zmodDef_304 dep p)) σ) ⟨0, polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T), 0, a / σ⟩ = zmodDef_340 ξ E z T a := by
    simp only [matrixDef_172, zmodDef_340, abs_lt_lem_332, div_mul_cancel₀ a h_ne_zero_hyp_300, mul_one]
  have h_eq_hyp_9290 : (matrixDef_172 ξ E (zmodDef_304 dep p) σ) ⟨0, polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T), 0, a / σ⟩ = d.polynomial_rings_eq_lem_2166.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0 a := by
    rw [witt_subspace_eq_lem_2050 hξ hE σ, G.ConvexMeasureFiniteNs.convex_measure_eq_of_zmod_lem_106 d, div_mul_cancel₀ a h_ne_zero_hyp_300]
    congr 1
    funext β
    simp
  have frame : IsFrame (Matrix.of (G.matrix_linear_exists_lem dep z (zmodDef_304 dep p))) := by
    rw [← matrix_lt_lem_66]
    exact (matrix_eq_of_zmod_lem_4 hξ hE z (le_refl (0 : G.WittSubspaceNs122 dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (zmodDef_304 dep p) E (G.matrix_linear_exists_lem dep z (zmodDef_304 dep p)) x hC hE matrix_coeff_eq_lem_16 hE frame
  simp only [x, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, MatrixLinearNs2462, h_mem_hyp_836, PolynomialRingsNs1530, h_eq_hyp_5160, h_step_hyp_33452, h_eq_hyp_9290] at this
  rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.convex_measure_eq_lem_1920]
  exact this.symm

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
