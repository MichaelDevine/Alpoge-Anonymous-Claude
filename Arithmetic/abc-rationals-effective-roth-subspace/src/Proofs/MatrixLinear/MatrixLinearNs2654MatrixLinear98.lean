import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.MatrixLinear.CoreArithmeticNs200DegreeWittSubspaceMem

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

variable [PolynomialRingsNs10]

section h_step_hyp_50568
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem matrix_linear_prop_lem_98 {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n} {x : ℝ} :
    CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n Q ∈ IsSubmoduleAbsLePred p (CoreArithmeticNs200.primeDef_182 ι κ φ n s)
        _ 1 x ↔ Q ∈ IsSubmoduleAbsLePred p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = CoreArithmeticNs200.primeDef_182 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => supp_iff_lem_50.2 fun a ha => ?_, fun hQ => WittSubspaceNs372.witt_subspace_mem_lem_462 h (ω := 1) hQ⟩
  have inj : Function.Injective (CoreArithmeticNs200.primeDef_228 (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (CoreArithmeticNs200.primeDef_228 (κ := κ) (φ := φ) (s := s) n v).1.2 = (CoreArithmeticNs200.primeDef_228 (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := supp_iff_lem_50.1 hQ (Finsupp.mapDomain (CoreArithmeticNs200.primeDef_228 n) a) (by
    rw [CoreArithmeticNs200.primeDef_264, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (WittSubspaceNs372.matrix_linear_eq_lem_11036 h 1 a).symm.trans_le this

private theorem matrix_linear_le_lem_2116 {i j : Fin s} (h : j ≤ i) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) : wittSubspaceDef_564
    (CoreArithmeticNs200.IsAbsLePred146 κ j) l ≤ wittSubspaceDef_564
    (CoreArithmeticNs200.IsAbsLePred146 κ i) l := by
  have sub : l ∈ CoreArithmeticNs200.IsAbsLePred146 (ι := ι) (φ := φ) κ j → l ∈ CoreArithmeticNs200.IsAbsLePred146 (ι := ι)
      (φ := φ) κ i := by
    simp only [CoreArithmeticNs200.IsAbsLePred146, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold wittSubspaceDef_564
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem matrix_linear_le_lem_1028 {N : ℝ} {y : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) →
    CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ}
    (x : PolynomialRingsStruct64 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y (polynomialRingsDef_1240 κ n x j)
        ≤ CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y
        (absDef_392 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [absDef_392, dif_pos j.2, CoreArithmeticNs200.matrix_linear_eq_lem_2986]
    exact le_sup_right
  | succ i _ ih =>
    rw [absDef_392]
    split_ifs
    · rw [CoreArithmeticNs200.matrix_linear_eq_lem_2986]
      exact le_sup_of_le_left ih
    · exact ih
end h_step_hyp_50568


theorem matrix_linear_eq_lem_6264 : IsPolynomialRingsEqPred984 := by
  intro h1f h_step_hyp_15842 h_step_hyp_10838 h_step_hyp_33198 h_step_hyp_33684 h_step_hyp_58970 ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 h_step_hyp_54720 z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have polynomial_rings_prop_lem_1164 := h_step_hyp_54720.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := CoreArithmeticNs200.core_arithmetic_lt_lem_780 (s := s) hk
  have h_le_hyp_7372 : 3 ≤ CoreArithmeticNs200.polynomialRingsDef_56 k s * N := h_step_hyp_54720.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have val_fld_4070 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : CoreArithmeticNs200.polynomialRingsDef_1106 k = k * k + k := by rw [CoreArithmeticNs200.polynomialRingsDef_1106]; ring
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
  have hm : ∀ j, (CoreArithmeticNs200.polynomialRingsDef_46 k s (j + 1) N : ℝ) ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (CoreArithmeticNs200.core_arithmetic_lt_lem_96 hk j) val_fld_4070).le
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (j : ℕ) (P : Fin (CoreArithmeticNs200.polynomialRingsDef_46 k s (j + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
      fun _ : ι => n),
      (∀ a, P a ∈ CoreArithmeticNs200.submodulePrimeDef_2 p n k r τ γ U j) →
      ∏ a, CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (P a) ∈ IsSubmoduleAbsLePred p (CoreArithmeticNs200.primeDef_182
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, matrix_linear_prop_lem_98]
    refine CoreArithmeticNs200.witt_subspace_mem_lem_538 ?_ (CoreArithmeticNs200.submodule_abs_le_lem_38 (CoreArithmeticNs200.matrix_linear_le_lem_436 j) _ (submodule_abs_prod_le_lem
        hP))
    have h1 := mul_le_mul_of_nonneg_right (CoreArithmeticNs200.core_arithmetic_le_lem_4782 (s := s) hk (j + 1))
        val_fld_4070.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ CoreArithmeticNs200.polynomialRingsDef_1106 k
            by linarith) (by linarith) (mul_pos (CoreArithmeticNs200.core_arithmetic_lt_lem_96 hk j) val_fld_4070).le
    linarith
  have hI : submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k r ≤ IsSubmoduleAbsLePred p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine matrix_linear_mem_of_mvpoly_poly_lem_168 (ev (MatrixLinearNs370.AlgClosureLoc6 p)
        (fun _ : κ => n) r) fun a ha => CoreArithmeticNs200.witt_subspace_mem_lem_538 ?_
        (matrix_linear_prop_lem_98.1 (mvpolyPolyDerivDef_18 a))
    exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n, (∀ a,
          P a ∈ CoreArithmeticNs200.submodulePrimeDef_2 p n k r τ γ U i) →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs200.primeDef_182 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564
          (CoreArithmeticNs200.IsAbsLePred146 κ i)) (CoreArithmeticNs200.polynomialRingsDef_1194 k s
          (i + 1) * N) →
        R ∈ IsSubmoduleAbsLePred p _ _ 1 (CoreArithmeticNs200.sumDef_214 k s (i + 1) * N) →
        (∏ a, CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ CoreArithmeticNs200.IsSubmoduleIffPred10
            p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y'
            (polynomialRingsDef_1240 κ n x i) from
    fun i P hP R h1 h2 => CoreArithmeticNs200.matrix_linear_mem_lem_2436.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 h_le_hyp_668
  subst hij
  have hs : 0 < s := i.pos
  have val_fld_3136 := mul_le_mul_of_nonneg_right (CoreArithmeticNs200.sum_le_lem_232 hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      val_fld_4070.le
  have h_lt_hyp_206 := mul_le_mul_of_nonneg_right (CoreArithmeticNs200.sum_le_lem_232 hk hs i.2.le) val_fld_4070.le
  have hqm : CoreArithmeticNs200.polynomialRingsDef_1106 k * CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N + CoreArithmeticNs200.sumDef_214 k s (i + 1)
      * N ≤ CoreArithmeticNs200.sumDef_214 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (CoreArithmeticNs200.core_arithmetic_lt_lem_278 hk).le
    rw [CoreArithmeticNs200.core_arithmetic_eq_lem_10896 i.2]
    linarith
  have h_prod_mem_hyp_44 : (∏ a, CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDef_258 p
      (CoreArithmeticNs200.primeDef_182 ι κ φ n s)
      (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    WittSubspaceNs372.witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (mvpoly_poly_tot_deg_le_lem_206 i P hP) h_le_hyp_668) (by linarith)
  refine CoreArithmeticNs200.matrix_linear_mem_lem_1856 (CoreArithmeticNs200.matrix_linear_mem_lem_2436.2 ⟨h_prod_mem_hyp_44, h_eq_hyp_4572 i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, matrix_linear_eq_lem_8968, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 matrix_linear_eq_lem_8968
  obtain ⟨h_le_hyp_10430, CoreArithmeticNs3954⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have IsPolynomialRingsEqPred380 : g i f ≤ k := h_le_hyp_10430 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have h_le_hyp_3940 : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 CoreArithmeticNs3954
  have h_le_hyp_11006 : (g i f : ℝ) ≤ k := Nat.cast_le.2 IsPolynomialRingsEqPred380
  show _ ∈ CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y' (((absDef_392 κ n x i ⊓
      polynomialRingsDef_216 κ n i) ⊓ CoreArithmeticNs200.mvpolyPolyAbsDef_40 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1) (x.2.2.1 i
        f) + CoreArithmeticNs200.polynomialRingsDef_56 k s)))
  rw [CoreArithmeticNs200.matrix_linear_eq_lem_2986, CoreArithmeticNs200.matrix_linear_eq_lem_2986, CoreArithmeticNs200.matrix_linear_eq_lem_2986, h_le_hyp_10430]
  obtain ⟨Z₀, h_le_hyp_14048⟩ : ∃ Z₀, Z₀ = CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y'
      (absDef_392 κ n x i) ⊔ CoreArithmeticNs200.IsSubmoduleIffPred10 p
      (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y' (polynomialRingsDef_216 κ n i) ⊔
    CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y' (CoreArithmeticNs200.mvpolyPolyAbsDef_40 κ n) ⊔
        CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1) (g i f) +
          CoreArithmeticNs200.polynomialRingsDef_56 k s))) := ⟨_,
          rfl⟩
  have wittSubspaceDef_942 : CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y' (absDef_392 κ n x i) ≤ Z₀ :=
    h_le_hyp_14048 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_step_hyp_29324 : CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y' (polynomialRingsDef_216 κ n i) ≤ Z₀ := h_le_hyp_14048 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have h_step_hyp_57978 : CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y' (CoreArithmeticNs200.mvpolyPolyAbsDef_40 κ n) ≤
      Z₀ := h_le_hyp_14048 ▸ le_sup_of_le_left le_sup_right
  have coeff_exists_lem_24 : CoreArithmeticNs200.IsSubmoduleIffPred10 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1)
          (g i f) + CoreArithmeticNs200.polynomialRingsDef_56 k s))) ≤ Z₀ := h_le_hyp_14048 ▸ le_sup_right
  rw [← h_le_hyp_14048]
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← IsConvexMeasureExistsPred82]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * CoreArithmeticNs200.polynomialRingsDef_56 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, CoreArithmeticNs200.polynomialRingsDef_46 k s (a + 1) N := ⟨_, rfl⟩
  have mvpoly_poly_eq_lem_1986 : 3 * CoreArithmeticNs200.polynomialRingsDef_56 k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have polynomial_rings_eq_lem_4406 : (b : ℝ) ≤ 3 * CoreArithmeticNs200.polynomialRingsDef_56 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * CoreArithmeticNs200.polynomialRingsDef_56 k s * N by positivity)]
  have h_le_hyp_13938 : (c : ℝ) ≤ 1 + 2 * CoreArithmeticNs200.polynomialRingsDef_958 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (CoreArithmeticNs200.sum_le_lem_298 hk i.2.le) val_fld_4070.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : CoreArithmeticNs200.polynomialRingsDef_958 k s (i + 1) * N < CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := CoreArithmeticNs200.abs_le_lem_1080 hk i.2
  have s2 := CoreArithmeticNs200.core_arithmetic_le_lem_1634 hk i.2
  have h_eq_hyp_2256 := mul_le_mul_of_nonneg_right s1 val_fld_4070.le
  have h_eq_hyp_4690 := mul_le_mul_of_nonneg_right s2 val_fld_4070.le
  obtain ⟨E, hE⟩ : ∃ E, CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N = E + b + c := by
    have : b + c ≤ CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N - (b + c), by omega⟩
  have h_exp_le_hyp_114 : (CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have PolynomialRingsNs1206 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h_exp_le_hyp_114, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ submoduleAbsDef_20 p _ n k r ⊔ null p _ n k r τ γ U i) * IsSubmoduleAbsLePred p _ _ 1 k) ^
      CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine CoreArithmeticNs200.matrix_linear_le_lem_1460 (y := k * k) ?_ hI ((CoreArithmeticNs200.submodule_abs_sum_le_lem_2 i).trans
        (CoreArithmeticNs200.witt_subspace_mem_lem_538 h_le_hyp_916)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact CoreArithmeticNs200.witt_subspace_mem_lem_538 (mul_le_mul_of_nonneg_right h_le_hyp_11006
          (by linarith)) (abs_mem_lem_232 (matrix_linear_prop_lem_98.1 (matrix_linear_eq_lem_1834 i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((IsConvexMeasureExistsPred82 _).2 ?_)
      have hg : CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1) (g i f) = g i f * (CoreArithmeticNs200.polynomialRingsDef_958 k s
          (i + 1) - 2 * CoreArithmeticNs200.polynomialRingsDef_958 k s i - 4 * CoreArithmeticNs200.polynomialRingsDef_56 k s) - 4 *
              CoreArithmeticNs200.polynomialRingsDef_56 k s := by
        rw [CoreArithmeticNs200.polynomialRingsDef_986, CoreArithmeticNs200.polynomialRingsDef_622, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s
            (i + 1) - 2 * CoreArithmeticNs200.polynomialRingsDef_958 k s i - 4 * CoreArithmeticNs200.polynomialRingsDef_56 k s by linarith) h_le_hyp_3940
        linarith
      have := CoreArithmeticNs200.matrix_linear_mem_lem_2436.2 (hπ i f (CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (CoreArithmeticNs200.polynomialRingsDef_958 k s (i + 1) - 2 * CoreArithmeticNs200.polynomialRingsDef_958 k s i - 4 *
            CoreArithmeticNs200.polynomialRingsDef_56 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (witt_subspace_mem_lem_190 (matrix_linear_prop_lem_98.2 hC) h_le_hyp_668) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_11006 PolynomialRingsNs1206)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [CoreArithmeticNs200.matrix_linear_eq_lem_2986] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_step_hyp_29324 coeff_exists_lem_24 this
    · rw [submoduleAbsDef_20, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine matrix_linear_mem_of_mvpoly_poly_lem_168 (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (IsConvexMeasureExistsPred82 _).2 ?_
      have h1 := supp_iff_lem_72.1 (CoreArithmeticNs200.submodule_abs_le_lem_24 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 (CoreArithmeticNs200.submodule_abs_le_lem_38 inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := CoreArithmeticNs200.matrix_linear_mem_lem_2436.2 (hY i a _ _
          (by linarith) (witt_subspace_mem_lem_190 (matrix_linear_prop_lem_98.2 hC) h_le_hyp_668) (by push_cast; linarith))
      rw [CoreArithmeticNs200.matrix_linear_eq_lem_2986] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_step_hyp_29324 h_step_hyp_57978 this
    · rw [hc]
      refine CoreArithmeticNs200.sum_le_of_submodule_lem_2
          (fun a => CoreArithmeticNs200.polynomialRingsDef_46 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine matrix_linear_le_of_prod_lem (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (IsConvexMeasureExistsPred82 _).2 ?_) ha
      have hC' : C ∈ IsSubmoduleAbsLePred p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine CoreArithmeticNs200.witt_subspace_mem_lem_538 ?_ hC
        have := mul_le_mul_of_nonneg_left h_le_hyp_916 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (witt_subspace_mem_lem_190 (mvpoly_poly_tot_deg_le_lem_206 j P' hP') h_le_hyp_668) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (CoreArithmeticNs200.primeDef_264 p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J matrix_eq_zero_lem_168 => ?_)).1 (h_step_hyp_29324 (CoreArithmeticNs200.matrix_linear_mem_lem_2436.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine wittSubspaceDef_942 (matrix_linear_le_lem_1028 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (CoreArithmeticNs200.IsAbsLePred146 κ (⟨j, hjs⟩ : Fin s))) (CoreArithmeticNs200.polynomialRingsDef_1194
          k s (i + 1) * N) :=
          supp_iff_lem_50.2 fun a ha =>
          (sum_le_lem_1482 (matrix_linear_le_lem_2116 (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (supp_iff_lem_50.1 hR1 a ha)
        refine CoreArithmeticNs200.witt_subspace_mem_lem_538 ?_ (witt_subspace_mem_lem_190 ((hS J matrix_eq_zero_lem_168).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (CoreArithmeticNs200.core_arithmetic_le_lem_2302 hk (show j + 1 < i + 1
            by omega) i.2) val_fld_4070.le
        show _ ≤ CoreArithmeticNs200.polynomialRingsDef_1194 k s (j + 1) * N
        linarith
      · refine CoreArithmeticNs200.witt_subspace_mem_lem_538 ?_ (witt_subspace_mem_lem_190 (hS J matrix_eq_zero_lem_168).2.1 h_le_hyp_668)
        have := mul_le_mul_of_nonneg_right (CoreArithmeticNs200.abs_le_lem_238 hk (show j + 1 ≤ i from hj)
            i.2.le) val_fld_4070.le
        show _ ≤ CoreArithmeticNs200.sumDef_214 k s (j + 1) * N
        linarith
  exact hle (submodule_abs_prod_le_lem fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end ExplicitBounds.MatrixLinearNs2654
