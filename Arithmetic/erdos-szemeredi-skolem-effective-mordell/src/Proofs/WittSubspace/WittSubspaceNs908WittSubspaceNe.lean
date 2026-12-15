import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe
import Proofs.PolynomialRings.WittSubspaceNs908LogAbsLe
import Proofs.MatrixLinear.ConstantTupleMatrixLinearMem

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple ConstantTuple.MatrixLinearNs1690

namespace WittSubspaceNs272
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_ne_zero_lem_262 {L : Type} (v : ConvexMeasureNs106 fun _ : L => m + 1) : val_iff_lem_160 p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [val_iff_lem_160]
  field_simp
  ring

theorem witt_subspace_eq_lem_1410 (a : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct44 ι φ s => m + 1) :
    deg_ne_lem p (absDef_130 (m + 1) k τ) a * (p : ℝ) ^ m = IsWittSubspaceLePred124 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem, IsWittSubspaceLePred124]
  | add a b ha hb => rw [witt_subspace_le_lem_1044, add_mul, ha, hb, IsWittSubspaceLePred124, IsWittSubspaceLePred124, IsWittSubspaceLePred124, map_add, Nat.cast_add]
  | single v c =>
    have e : absDef_130 (m + 1) k τ v.1.1 = absDef_346 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [absDef_130, absDef_346]
    rw [WittSubspaceNs372.polynomial_rings_eq_lem_1690, IsWittSubspaceLePred124, Finsupp.weight_single, mul_assoc, mul_assoc, witt_subspace_ne_zero_lem_262, e, smul_eq_mul]
    push_cast
    rfl

theorem witt_subspace_iff_lem_48 {N : ℕ} {F : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1} :
    F ∈ IsSubmoduleAbsLePred12 p K (m + 1) k τ N ↔ F ∈ IsSubmoduleAbsLePred p _ K (absDef_130 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show IsWittSubspaceLePred124 p (m + 1) k τ a ≤ N ↔ deg_ne_lem p _ a ≤ _
  rw [le_div_iff₀ hp, witt_subspace_eq_lem_1410, Nat.cast_le]

theorem witt_subspace_mem_lem_50 {N : ℕ} {T : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1} (h : T ∈ IsSubmoduleAbsLtPred p K (m + 1) k τ N) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos T ∈ IsSubmoduleAbsLePred12 p K (m + 1) k τ N := by
  classical
  have key := (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => m + 1) =>
      ((absDef_346 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvpoly_poly_supp_eq_lem (WittJetPolynomials.polynomial_rings_mem_lem_514 _)
    (fun v => ((absDef_346 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040, aeval_X]
      split_ifs
      · exact WittJetPolynomials.mono_mem_lem_14 _ (Int.natCast_nonneg _) (WittJetPolynomials.FilteredRingGrading.one _)
      · exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ v)
    fun a ha => by rw [WittJetPolynomials.supp_sum_mem_lem_52]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos (X v)) T = polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (e ▸ key) a ha
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def matrix_det_prod_exists_lem (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem witt_subspace_mem_lem_156 {x : ℝ} {B : CoreArithmeticNs16 K fun _ : κ => m + 1} (h : B ∈ IsSubmoduleAbsLePred4 p _ K 1 1 ⊓ IsSubmoduleAbsLePred p _ K 1 x) :
    ev K _ (fun i => threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      IsSubmoduleAbsLePred4 p _ K (wittSubspaceDef_564 (matrix_det_prod_exists_lem κ)) 1 ⊓ IsSubmoduleAbsLePred p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem _ fun a ha => ?_, WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (matrix_det_prod_exists_lem κ) (0 : ArtinGaloisNs1088 p _ K))
        (if y ∈ matrix_det_prod_exists_lem κ then -1 else 0) m (threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := witt_subspace_mem_lem_446 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (matrix_det_prod_exists_lem κ) (0 : ArtinGaloisNs1088 p _ K) y
        (Nat.lt_succ_self m)
      simpa [ArtinGaloisNs1088.map] using this
    have h1 := WittSubspaceNs372.witt_subspace_mem_lem_246 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).core_arithmetic_eq_lem_216 (by simp [matrix_det_prod_exists_lem])) a
    rw [matrix_linear_eq_zero_lem_934, AlgHom.id_apply] at h1
    exact supp_iff_lem_72.2 fun b hb => (supp_iff_lem_72.1 h.1 a ha).trans (supp_iff_lem_72.1 h1 b hb)
  · exact ((witt_subspace_mem_lem_172 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (witt_subspace_mem_lem_172 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).core_arithmetic_eq_lem_216 (by simp)

theorem factor_zeros_in_closed_ball {b : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1)}
    {r : ArtinGaloisNs1088 p (PolynomialRingsStruct392 κ φ s) (CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ IsSubmoduleAbsLePred12 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = coreArithmeticDef_1746 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ IsSubmoduleAbsLtPred p K (m + 1) k τ (e i * p ^ j))
    (a : CombinatoricsGraphNs4 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1) (a' : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct392 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ IsSubmoduleAbsLtPred p K (m + 1) k τ N ∧ deg_ne_lem p 1 a' = deg_ne_lem p (wittSubspaceDef_564 (matrix_det_prod_exists_lem κ)) a ∧
      (N : ℝ) ≤ c * deg_ne_lem p 1 a * (p : ℝ) ^ m ∧
      β ∈ IsSubmoduleAbsLePred p _ K (absDef_130 (m + 1) k τ) (m * deg_ne_lem p 1 a) ∧ β ∈ IsSubmoduleAbsLePred p _ K 1 (m * deg_ne_lem p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : PolynomialRingsStruct44 ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1) ∈ IsSubmoduleAbsLePred p _ K ω x :=
    fun ω x hx => matrix_linear_le_lem_748 hx (by simpa using abs_mem_lem_232 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : PolynomialRingsStruct392 κ φ s => m + 1) r (monomial 0 1) ∈ IsSubmoduleAbsLtPred p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : CombinatoricsGraphNs4 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [deg_ne_lem], by simp [deg_ne_lem], one _ (by simp [deg_ne_lem]), one _ (by simp [deg_ne_lem])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := hx
    obtain ⟨N', β', a'', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := supp_exists_lem_20 hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 core_arithmetic_eq_lem_15176))
    · rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, matrix_linear_eq_lem_9940, linear_recurrence_eq_lem_228]
    · rw [witt_subspace_le_lem_1044, Nat.cast_add]
      linarith
    · rw [witt_subspace_le_lem_1044, mul_add]
      exact witt_subspace_mem_lem_190 matrix_linear_eq_lem_8308 linear_recurrence_eq_lem_360
    · rw [witt_subspace_le_lem_1044, mul_add]
      exact witt_subspace_mem_lem_190 core_arithmetic_eq_lem_18972 linear_recurrence_iff_lem_14
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := witt_subspace_ne_zero_lem_262 (p := p) v
    have h0 := (witt_subspace_le_lem_354 (p := p) v).le
    simp only [WittSubspaceNs372.polynomial_rings_eq_lem_1690 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : CoreArithmeticNs16 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ideal_eq_lem_354]
    generalize core_arithmetic_eq_lem_15176 : val_iff_lem_160 p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := witt_subspace_iff_lem_48.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [deg_ne_lem, wittSubspaceDef_564, matrix_det_prod_exists_lem],
        by rw [Nat.cast_zero]; positivity, h1,
        supp_iff_lem_50.2 fun z hz => le_trans (le_of_eq ?_) (supp_iff_lem_50.1 h1 z hz)⟩
      simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : ConvexMeasureNs106 fun _ : PolynomialRingsStruct392 κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have primeSpectrumIdealPrimeSpectrumDef_10 : ev K (fun _ : PolynomialRingsStruct392 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct392 κ φ s => m + 1) = X w from rfl, ideal_eq_lem_354, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [primeSpectrumIdealPrimeSpectrumDef_10, mul_one]; rfl, primeSpectrumIdealPrimeSpectrumDef_10 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [WittSubspaceNs372.polynomial_rings_eq_lem_1690, ← core_arithmetic_eq_lem_15176]
        simp [wittSubspaceDef_564, matrix_det_prod_exists_lem, val_iff_lem_160, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end WittSubspaceNs272
open WittSubspaceNs272

theorem witt_subspace_exists_lem_130 (hH : WittSubspaceHomNs) (hΦ : PrimeStruct134) (hB : PrimeStruct24) (hP : WittMvpolyPolyStruct10) (hR : MvpolyPolyPrimeStruct44) : MvpolyPolyPrimeStruct48 := by
  classical
  intro ι κ φ _ _ _ n s k hn combinatoricsGraphDef_634 τ ρ u p _ hτ hρ
  rintro _ ⟨B, val_fld_3706, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p)
  have h_eq_hyp_7078 := fun l => PolynomialRingsNs398.artin_galois_le_lem_42 (m + 1) k τ l (hτ l).2
  obtain ⟨dA, h_step_hyp_19754⟩ := (hΦ ι φ (m + 1) s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (supp_iff_lem_50.2 fun a ha => (sum_le_lem_1482 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_eq_hyp_7078 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (Nat.cast_nonneg _))
        simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := factor_zeros_in_closed_ball (r := mvpolyPolyDef_494 (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (PolynomialRingsNs398.tot_deg_le_of_mvpoly_poly_lem_220 _ (ρ i) _ h_eq_hyp_7078).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolySuppDef_14 (ackermannBound (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have exp_eventually_lem_18 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ wittSubspaceDef_510 (m + 1) k := by
    have tensorPower : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := tensorPower 4 (by norm_num)
    have h3 := tensorPower 3 (by norm_num)
    have h4 := tensorPower 1 (by norm_num)
    rw [wittSubspaceDef_510, polynomialRingsDef_772]
    nlinarith
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 2 * k ≤ polynomialRingsDef_150 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [polynomialRingsDef_150]
    omega
  generalize wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k τ = Φ at dA h_step_hyp_19754 phi ⊢
  generalize hz : (Sum.elim (fun i => wittSumDef_2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1)
    (mvpolyPolySuppDef_14 (ackermannBound (m + 1) k τ) (ρ i))) fun i => WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) m.succ_pos).toRingHom
      (mvpolyPolyDef_494 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (mvpolyPolyMvpolyDef_216 p (m + 1) ρ) B) = ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl i) *
        threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr i)) B) := by
    rw [witt_eq_lem_238, witt_eq_lem_238]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) B
    have t := fun y => witt_eq_lem_228 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1)) (hom (s := s) (ackermannBound (m + 1) k τ) (mvpolyPolySuppDef_14 (ackermannBound (m + 1) k τ) (ρ i)) (ρ i))) :=
      WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [ArtinGaloisNs1088.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (wittSubspaceDef_510 (m + 1) k) ∧ wittDef p _ (m + 1) k hn τ (wittSubspaceDef_510 (m + 1) k) (X * Φ A) ∈
        submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p (m + 1) k τ ρ u) * IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 (m + 1) k : ℝ)) :=
    ⟨(IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (wittSubspaceDef_510 (m + 1) k) ⊓ (submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p (m + 1) k τ ρ u) *
      IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 (m + 1) k : ℝ))).comap ({
        toFun := wittDef p _ (m + 1) k hn τ (wittSubspaceDef_510 (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← IsConvexMeasureExistsPred82, e]
  refine MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem _ fun a ha => ?_
  have lo := supp_iff_lem_72.1 (witt_subspace_mem_lem_156 val_fld_3706).1 a ha
  have hi := supp_iff_lem_50.1 (witt_subspace_mem_lem_156 val_fld_3706).2 a ha
  obtain ⟨N, β, a', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 matrix_linear_eq_lem_662).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have polynomial_rings_not_lem_24 := mul_le_mul_of_nonneg_left hi m0
  have prop_fld_1942 := (Nat.cast_le (α := ℝ)).2 exp_eventually_lem_18
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 polynomial_rings_not_lem_24 prop_fld_1942 dA h_step_hyp_19754 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * wittSubspaceDef_510 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ wittSubspaceDef_510 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have convexMeasureDef_106 : (N' : ℝ) / (p : ℝ) ^ m = wittSubspaceDef_510 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have abelianHeightsDef_260 := witt_subspace_mem_lem_50 e2
  have complexAnalyticDef_38 : β * Φ A ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (N' / (p : ℝ) ^ m) := matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 matrix_linear_eq_lem_8308 dA)
  rw [IsConvexMeasureExistsPred82, e1, mul_assoc]
  refine ⟨matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 (witt_subspace_iff_lem_48.1 abelianHeightsDef_260) complexAnalyticDef_38), ?_⟩
  rw [wittDef, Nat.add_sub_cancel, hN', (law N N' _ _).1 abelianHeightsDef_260 (witt_subspace_iff_lem_48.2 complexAnalyticDef_38), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨supp_iff_lem_72.2 fun x hx => ?_, supp_iff_lem_50.2 fun x hx => ?_⟩, rfl⟩
    (matrix_linear_le_lem_748 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (witt_subspace_mem_lem_190 core_arithmetic_eq_lem_18972 h_step_hyp_19754)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940]
    refine ((sum_le_lem_1482 (fun l => ?_) a).trans hi).trans (by exact_mod_cast matrix_linear_mem_of_mvpoly_poly_lem_134)
    unfold wittSubspaceDef_564
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem witt_subspace_eq_lem_2166 : IsWittSubspaceEqPred482 := fun hH hΦ hB _ hP hR => witt_subspace_exists_lem_130 hH hΦ hB hP hR

end Arithmetic2.E.WittSubspaceNs908
