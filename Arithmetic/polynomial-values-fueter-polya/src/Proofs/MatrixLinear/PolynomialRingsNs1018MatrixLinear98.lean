import Proofs.PolynomialRings.PolynomialRingsNs1018ArtinGaloisNs674
import Proofs.MatrixLinear.ConstantTupleMatrixLinearLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open MatrixLinearNs1690

variable [PolynomialRingsNs10]

section h_step_hyp_50568
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_lem_98 {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n} {x : ℝ} :
    IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n Q ∈ IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) _ 1 x ↔ Q ∈ IsSubmoduleAbsLePred p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = absDef_140 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => supp_iff_lem_50.2 fun a ha => ?_, fun hQ => WittSubspaceNs372.witt_subspace_mem_lem_462 h (ω := 1) hQ⟩
  have inj : Function.Injective (primeDef_138 (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : CombinatoricsGraphNs618 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (primeDef_138 (κ := κ) (φ := φ) (s := s) n v).1.2 = (primeDef_138 (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := supp_iff_lem_50.1 hQ (Finsupp.mapDomain (primeDef_138 n) a) (by
    rw [IsCoreArithmeticEqPred10, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (WittSubspaceNs372.matrix_linear_eq_lem_11036 h 1 a).symm.trans_le this

theorem matrix_linear_le_lem_2116 {i j : Fin s} (h : j ≤ i) (l : CombinatoricsGraphNs618 ι κ φ s) : wittSubspaceDef_564 (IsAbsLePred118 κ j) l ≤ wittSubspaceDef_564 (IsAbsLePred118 κ i) l := by
  have sub : l ∈ IsAbsLePred118 (ι := ι) (φ := φ) κ j → l ∈ IsAbsLePred118 (ι := ι) (φ := φ) κ i := by
    simp only [IsAbsLePred118, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold wittSubspaceDef_564
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem matrix_linear_le_lem_1458 {N : ℝ} {y : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ} (x : CoreArithmeticNs30 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y (polynomialRingsDef_194 κ n x j) ≤ IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y (absDef_298 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [absDef_298, dif_pos j.2, submodule_mem_lem_220]
    exact le_sup_right
  | succ i _ ih =>
    rw [absDef_298]
    split_ifs
    · rw [submodule_mem_lem_220]
      exact le_sup_of_le_left ih
    · exact ih
end h_step_hyp_50568

theorem MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

theorem matrix_linear_le_lem_2330 : IsPolynomialRingsEqPred836 := by
  intro h1f h_step_hyp_15842 h_step_hyp_10838 h_step_hyp_33198 h_step_hyp_33684 h_step_hyp_58970 ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 h_step_hyp_54720 z ρ u g τ γ x p _ N y' hA hρ hu _ hN _ hy
  have polynomial_rings_prop_lem_1164 := h_step_hyp_54720.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := matrix_linear_lt_lem_154 (s := s) hk
  have h_le_hyp_7372 : 3 ≤ artinGaloisDef_1422 k s * N := h_step_hyp_54720.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have val_fld_4070 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvpoly_poly_tot_deg_eq_lem_16 k = k * k + k := by rw [mvpoly_poly_tot_deg_eq_lem_16]; ring
  have h_le_hyp_916 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨matrix_linear_eq_lem_1834, mvpolyPolyDerivDef_18⟩ := h_step_hyp_10838 ι κ φ n s k ρ u p combinatoricsGraphDef_634 hρ hu
  obtain ⟨r, hr⟩ : ∃ r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n),
    r = fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n,
    U = fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := h_step_hyp_33198 h1f ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p N y' hρ hy
  have hπ := h_step_hyp_33684 h1f ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p N y' hu hy
  have hcp := h_step_hyp_58970 h1f ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 z ρ u p N y' hy
  have h_eq_hyp_4572 := h_step_hyp_15842 ι κ φ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 g τ γ x p N hA hN
  rw [← hr] at mvpolyPolyDerivDef_18 hY ⊢
  rw [← hU]
  have hm : ∀ j, (polynomialRingsDef_1172 k s (j + 1) N : ℝ) ≤ mvpoly_poly_coeff_le_lem_92 k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (matrix_linear_lt_lem_214 hk j) val_fld_4070).le
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (j : ℕ) (P : Fin (polynomialRingsDef_1172 k s (j + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n),
      (∀ a, P a ∈ submodulePrimeDef_4 p n k r τ γ U j) →
      ∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a) ∈ IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, matrix_linear_prop_lem_98]
    refine matrix_linear_le_lem_748 ?_ (submodule_abs_le_lem_14 (matrix_linear_le_lem_872 j) _ (submodule_abs_prod_le_lem hP))
    have h1 := mul_le_mul_of_nonneg_right (matrix_linear_le_lem_268 (s := s) hk (j + 1)) val_fld_4070.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvpoly_poly_tot_deg_eq_lem_16 k by linarith) (by linarith) (mul_pos (matrix_linear_lt_lem_214 hk j) val_fld_4070).le
    linarith
  have hI : submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k r ≤ IsSubmoduleAbsLePred p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r) fun a ha => matrix_linear_le_lem_748 ?_ (matrix_linear_prop_lem_98.1 (mvpolyPolyDerivDef_18 a))
    exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (polynomialRingsDef_1172 k s (i + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n, (∀ a, P a ∈ submodulePrimeDef_4 p n k r τ γ U i) →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
        R ∈ IsSubmoduleAbsLePred p _ _ 1 (sumDef_160 k s (i + 1) * N) →
        (∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_194 κ n x i) from
    fun i P hP R h1 h2 => matrix_linear_mem_lem_1196.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 h_le_hyp_668
  subst hij
  have hs : 0 < s := i.pos
  have val_fld_3136 := mul_le_mul_of_nonneg_right (mono_le_lem_54 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) val_fld_4070.le
  have h_lt_hyp_206 := mul_le_mul_of_nonneg_right (mono_le_lem_54 hk hs i.2.le) val_fld_4070.le
  have hqm : mvpoly_poly_tot_deg_eq_lem_16 k * polynomialRingsDef_1172 k s (i + 1) N + sumDef_160 k s (i + 1) * N ≤ sumDef_160 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (matrix_linear_lt_lem_420 hk).le
    rw [matrix_linear_eq_lem_7432 i.2]
    linarith
  have h_prod_mem_hyp_44 : (∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    WittSubspaceNs372.witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (mvpoly_poly_tot_deg_le_lem_206 i P hP) h_le_hyp_668) (by linarith)
  refine matrix_linear_mem_lem_602 (matrix_linear_mem_lem_1196.2 ⟨h_prod_mem_hyp_44, h_eq_hyp_4572 i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, matrix_linear_eq_lem_8968, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 matrix_linear_eq_lem_8968
  obtain ⟨h_le_hyp_10430, CoreArithmeticNs3954⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have IsPolynomialRingsEqPred380 : g i f ≤ k := h_le_hyp_10430 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have h_le_hyp_3940 : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 CoreArithmeticNs3954
  have h_le_hyp_11006 : (g i f : ℝ) ≤ k := Nat.cast_le.2 IsPolynomialRingsEqPred380
  show _ ∈ IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (((absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i) ⊓ absDef_304 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f) + artinGaloisDef_1422 k s)))
  rw [submodule_mem_lem_220, submodule_mem_lem_220, submodule_mem_lem_220, h_le_hyp_10430]
  obtain ⟨Z₀, h_le_hyp_14048⟩ : ∃ Z₀, Z₀ = IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (absDef_298 κ n x i) ⊔ IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_1168 κ n i) ⊔
    IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (absDef_304 κ n) ⊔ IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (polynomialRingsDef_214 k s (i + 1) (g i f) + artinGaloisDef_1422 k s))) := ⟨_, rfl⟩
  have wittSubspaceDef_942 : IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (absDef_298 κ n x i) ≤ Z₀ :=
    h_le_hyp_14048 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_step_hyp_29324 : IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_1168 κ n i) ≤ Z₀ := h_le_hyp_14048 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have h_step_hyp_57978 : IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y' (absDef_304 κ n) ≤ Z₀ := h_le_hyp_14048 ▸ le_sup_of_le_left le_sup_right
  have coeff_exists_lem_24 : IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (polynomialRingsDef_214 k s (i + 1) (g i f) + artinGaloisDef_1422 k s))) ≤ Z₀ := h_le_hyp_14048 ▸ le_sup_right
  rw [← h_le_hyp_14048]
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← IsConvexMeasureExistsPred82]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * artinGaloisDef_1422 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, polynomialRingsDef_1172 k s (a + 1) N := ⟨_, rfl⟩
  have mvpoly_poly_eq_lem_1986 : 3 * artinGaloisDef_1422 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have polynomial_rings_eq_lem_4406 : (b : ℝ) ≤ 3 * artinGaloisDef_1422 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * artinGaloisDef_1422 k s * N by positivity)]
  have h_le_hyp_13938 : (c : ℝ) ≤ 1 + 2 * mvpoly_poly_coeff_le_lem_92 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (abs_sum_le_lem_58 hk i.2.le) val_fld_4070.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvpoly_poly_coeff_le_lem_92 k s (i + 1) * N < polynomialRingsDef_1172 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := abs_le_lem_1030 hk i.2
  have s2 := convex_measure_le_lem_1936 hk i.2
  have h_eq_hyp_2256 := mul_le_mul_of_nonneg_right s1 val_fld_4070.le
  have h_eq_hyp_4690 := mul_le_mul_of_nonneg_right s2 val_fld_4070.le
  obtain ⟨E, hE⟩ : ∃ E, polynomialRingsDef_1172 k s (i + 1) N = E + b + c := by
    have : b + c ≤ polynomialRingsDef_1172 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ polynomialRingsDef_1172 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨polynomialRingsDef_1172 k s (i + 1) N - (b + c), by omega⟩
  have h_exp_le_hyp_114 : (polynomialRingsDef_1172 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have PolynomialRingsNs1206 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h_exp_le_hyp_114, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ submoduleAbsDef_20 p _ n k r ⊔ null p _ n k r τ γ U i) * IsSubmoduleAbsLePred p _ _ 1 k) ^
      polynomialRingsDef_1172 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine sum_exists_lem_8 (y := k * k) ?_ hI ((submodule_abs_sum_le_lem i).trans (matrix_linear_le_lem_748 h_le_hyp_916)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact matrix_linear_le_lem_748 (mul_le_mul_of_nonneg_right h_le_hyp_11006 (by linarith)) (abs_mem_lem_232 (matrix_linear_prop_lem_98.1 (matrix_linear_eq_lem_1834 i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((IsConvexMeasureExistsPred82 _).2 ?_)
      have hg : polynomialRingsDef_214 k s (i + 1) (g i f) = g i f * (mvpoly_poly_coeff_le_lem_92 k s (i + 1) - 2 * mvpoly_poly_coeff_le_lem_92 k s i - 4 * artinGaloisDef_1422 k s) - 4 * artinGaloisDef_1422 k s := by
        rw [polynomialRingsDef_214, polynomialRingsDef_228, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) - 2 * mvpoly_poly_coeff_le_lem_92 k s i - 4 * artinGaloisDef_1422 k s by linarith) h_le_hyp_3940
        linarith
      have := matrix_linear_mem_lem_1196.2 (hπ i f (polynomialRingsDef_214 k s (i + 1) (g i f)) (g i f * E) _ _ (le_max_left _ _) (by
        have h1 : (mvpoly_poly_coeff_le_lem_92 k s (i + 1) - 2 * mvpoly_poly_coeff_le_lem_92 k s i - 4 * artinGaloisDef_1422 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (witt_subspace_mem_lem_190 (matrix_linear_prop_lem_98.2 hC) h_le_hyp_668) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_11006 PolynomialRingsNs1206) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submodule_mem_lem_220] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_step_hyp_29324 coeff_exists_lem_24 this
    · rw [submoduleAbsDef_20, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (IsConvexMeasureExistsPred82 _).2 ?_
      have h1 := supp_iff_lem_72.1 (submodule_abs_le_lem_48 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 (submodule_abs_le_lem_14 inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := matrix_linear_mem_lem_1196.2 (hY i a _ _ (by linarith) (witt_subspace_mem_lem_190 (matrix_linear_prop_lem_98.2 hC) h_le_hyp_668) (by push_cast; linarith))
      rw [submodule_mem_lem_220] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_step_hyp_29324 h_step_hyp_57978 this
    · rw [hc]
      refine sum_le_of_submodule_lem_4 (fun a => polynomialRingsDef_1172 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine submodule_abs_le_of_prod_lem (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (IsConvexMeasureExistsPred82 _).2 ?_) ha
      have hC' : C ∈ IsSubmoduleAbsLePred p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine matrix_linear_le_lem_748 ?_ hC
        have := mul_le_mul_of_nonneg_left h_le_hyp_916 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (witt_subspace_mem_lem_190 (mvpoly_poly_tot_deg_le_lem_206 j P' hP') h_le_hyp_668) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (IsCoreArithmeticEqPred10 p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J matrix_eq_zero_lem_168 => ?_)).1 (h_step_hyp_29324 (matrix_linear_mem_lem_1196.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine wittSubspaceDef_942 (matrix_linear_le_lem_1458 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ (⟨j, hjs⟩ : Fin s))) (polynomialRingsDef_974 k s (i + 1) * N) := supp_iff_lem_50.2 fun a ha =>
          (sum_le_lem_1482 (matrix_linear_le_lem_2116 (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (supp_iff_lem_50.1 hR1 a ha)
        refine matrix_linear_le_lem_748 ?_ (witt_subspace_mem_lem_190 ((hS J matrix_eq_zero_lem_168).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (matrix_linear_le_lem_1042 hk (show j + 1 < i + 1 by omega) i.2) val_fld_4070.le
        show _ ≤ polynomialRingsDef_974 k s (j + 1) * N
        linarith
      · refine matrix_linear_le_lem_748 ?_ (witt_subspace_mem_lem_190 (hS J matrix_eq_zero_lem_168).2.1 h_le_hyp_668)
        have := mul_le_mul_of_nonneg_right (abs_le_lem_1924 hk (show j + 1 ≤ i from hj) i.2.le) val_fld_4070.le
        show _ ≤ sumDef_160 k s (j + 1) * N
        linarith
  exact hle (submodule_abs_prod_le_lem fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
