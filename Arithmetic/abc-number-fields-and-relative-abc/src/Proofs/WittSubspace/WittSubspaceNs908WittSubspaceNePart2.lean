import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130
import Proofs.PolynomialRings.WittSubspaceNs908PolynomialRingsStruct44Part2
import Proofs.MatrixLinear.ConstantTupleMatrixLinearMemPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple ConstantTuple.MatrixLinearNs1690

namespace WittSubspaceNs272
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_ne_zero_lem_262 {L : Type} (v : ConvexMeasureNs106 fun _ : L => m + 1) : val_iff_lem_160 p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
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
    rw [WittSubspaceNs372.polynomial_rings_eq_lem_1690, IsWittSubspaceLePred124, Finsupp.weight_single, mul_assoc, mul_assoc, witt_subspace_ne_zero_lem_262, e,
        smul_eq_mul]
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
    ev K _ (fun i => threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      IsSubmoduleAbsLePred4 p _ K (wittSubspaceDef_564 (matrix_det_prod_exists_lem κ)) 1 ⊓ IsSubmoduleAbsLePred p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem _ fun a ha => ?_, WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (matrix_det_prod_exists_lem κ)
        (0 : ArtinGaloisNs1088 p _ K))
        (if y ∈ matrix_det_prod_exists_lem κ then -1 else 0) m (threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := witt_subspace_mem_lem_446 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (matrix_det_prod_exists_lem κ)
          (0 : ArtinGaloisNs1088 p _ K) y
        (Nat.lt_succ_self m)
      simpa [ArtinGaloisNs1088.map] using this
    have h1 := WittSubspaceNs372.witt_subspace_mem_lem_246 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).core_arithmetic_eq_lem_216 (by simp [matrix_det_prod_exists_lem])) a
    rw [matrix_linear_eq_zero_lem_934, AlgHom.id_apply] at h1
    exact supp_iff_lem_72.2 fun b hb => (supp_iff_lem_72.1 h.1 a ha).trans (supp_iff_lem_72.1 h1 b hb)
  · exact ((witt_subspace_mem_lem_172 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (witt_subspace_mem_lem_172 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).core_arithmetic_eq_lem_216
          (by simp)

theorem factor_zeros_in_closed_ball {b : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1)}
    {r : ArtinGaloisNs1088 p (PolynomialRingsStruct392 κ φ s) (CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ IsSubmoduleAbsLePred12 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = coreArithmeticDef_1746 ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ IsSubmoduleAbsLtPred p K (m + 1) k τ (e i * p ^ j))
    (a : CombinatoricsGraphNs4 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1) (a' : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct392 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        polynomial_rings_eq_of_mvpoly_poly_lem_1040 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ IsSubmoduleAbsLtPred p K (m + 1) k τ N ∧ deg_ne_lem p 1 a' = deg_ne_lem p (wittSubspaceDef_564 (matrix_det_prod_exists_lem κ)) a ∧
      (N : ℝ) ≤ c * deg_ne_lem p 1 a * (p : ℝ) ^ m ∧
      β ∈ IsSubmoduleAbsLePred p _ K (absDef_130 (m + 1) k τ) (m * deg_ne_lem p 1 a) ∧ β ∈ IsSubmoduleAbsLePred p _ K 1 (m * deg_ne_lem p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : PolynomialRingsStruct44 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => m + 1) ∈ IsSubmoduleAbsLePred p _ K ω x :=
    fun ω x hx => matrix_linear_le_lem_748 hx (by simpa using abs_mem_lem_232 (Q := 0) (γ := x) (p := p) (ω := ω)
                                                     (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : PolynomialRingsStruct392 κ φ s => m + 1) r (monomial 0 1) ∈ IsSubmoduleAbsLtPred p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : CombinatoricsGraphNs4 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [deg_ne_lem], by simp [deg_ne_lem], one _ (by simp [deg_ne_lem]),
              one _ (by simp [deg_ne_lem])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := hx
    obtain ⟨N', β', a'', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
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
    · obtain ⟨w, hw⟩ : ∃ w : ConvexMeasureNs106 fun _ : PolynomialRingsStruct392 κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have primeSpectrumIdealPrimeSpectrumDef_10 : ev K (fun _ : PolynomialRingsStruct392 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct392 κ φ s => m + 1) = X w from rfl,
            ideal_eq_lem_354, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [primeSpectrumIdealPrimeSpectrumDef_10, mul_one]; rfl, primeSpectrumIdealPrimeSpectrumDef_10 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [WittSubspaceNs372.polynomial_rings_eq_lem_1690, ← core_arithmetic_eq_lem_15176]
        simp [wittSubspaceDef_564, matrix_det_prod_exists_lem, val_iff_lem_160, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end WittSubspaceNs272
open WittSubspaceNs272

end Arithmetic2.E.WittSubspaceNs908

end

end

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittJetPolynomials

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def IsAbsNeZeroPred50 (N : ℤ) : Set (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  {a | (IsWittSubspaceLePred124 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = coreArithmeticDef_1746 ∧ 0 < v.1.2}

def wittSubspaceDef_394 : FilteredRingGrading (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) where
  F N := (restrictSupport K (IsAbsNeZeroPred50 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [IsWittSubspaceLePred124], fun v core_arithmetic_eq_lem_15176 => absurd rfl core_arithmetic_eq_lem_15176⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := supp_exists_lem_20 hc
    obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := ha hd
    obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := hb he
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · have : IsWittSubspaceLePred124 p n k τ (d + e) = IsWittSubspaceLePred124 p n k τ d + IsWittSubspaceLePred124 p n k τ e := by
        unfold IsWittSubspaceLePred124; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add core_arithmetic_eq_lem_3242 he1
    · rw [Finsupp.add_apply] at core_arithmetic_eq_lem_15176
      by_cases h : d v = 0
      · exact matrix_linear_eq_lem_6442 v (by rw [h, zero_add] at core_arithmetic_eq_lem_15176; exact core_arithmetic_eq_lem_15176)
      · exact has_deriv_eq_lem_62 v h

variable {p K n k τ}

theorem supp_iff_lem_6 {N : ℤ} {x : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} :
    x ∈ (wittSubspaceDef_394 p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ IsAbsNeZeroPred50 (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem mono_eq_lem_96 : Monotone (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [supp_iff_lem_6] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem witt_subspace_prop_lem_972 (m : ℕ) (c : ℤ) :
    LinearRecurrenceNs54 (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
            (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))) := by
  have e : (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))) = IsAbelianHeightsLePred24 p ℤ _ (c : WittVector p ℤ) := by
    rw [WittJetPolynomials.IsAbelianHeightsLePred24, map_intCast]
  classical
  rw [e]
  refine LinearRecurrenceNs54.IsAbelianHeightsLePred24 (fun d => ?_) _
  rw [supp_iff_lem_6]
  intro a ha
  have hC : algebraMap ℤ (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [IsWittSubspaceLePred124], fun v core_arithmetic_eq_lem_15176 => absurd rfl core_arithmetic_eq_lem_15176⟩

theorem witt_coeff_eq_lem_50 (m : ℕ) : LinearRecurrenceNs54 (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (IsWittLtPred4 p K n) := by
  classical
  intro j _
  rw [IsWittLtPred4, WittVector.coeff_mk]
  split_ifs with h
  · rw [supp_iff_lem_6]
    intro a ha
    have ha' : Finsupp.single (⟨(coreArithmeticDef_1746, j), h.2⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n)) 1 = a := by
      by_contra coeff_ne_zero_of_val_lem
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg coeff_ne_zero_of_val_lem])
    subst ha'
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · unfold IsWittSubspaceLePred124
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [absDef_346, coreArithmeticDef_1746]
    · erw [Finsupp.single_apply] at core_arithmetic_eq_lem_15176
      split_ifs at core_arithmetic_eq_lem_15176 with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl core_arithmetic_eq_lem_15176
  · exact zero_mem _

theorem witt_subspace_prop_lem_876 (m IsCoreArithmeticLePred110 : ℕ) :
    LinearRecurrenceNs54 (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (wittSumDef_2 p K n IsCoreArithmeticLePred110) := by
  unfold wittSumDef_2
  refine LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have deriv_coeff_nat_deg_le_lem_6 := ((witt_coeff_eq_lem_50 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    mono_eq_lem_96 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((witt_subspace_prop_lem_972 m _).mul deriv_coeff_nat_deg_le_lem_6).core_arithmetic_eq_lem_216 (zero_add _)

end

theorem witt_subspace_eq_lem_314 : PrimeStruct24 := by
  intro ι φ _ _ n s k τ p _ K _ IsCoreArithmeticLePred110 j hj
  have h := witt_subspace_prop_lem_876 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j IsCoreArithmeticLePred110 j le_rfl
  rw [supp_iff_lem_6] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold IsSubmoduleAbsLePred12
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show IsWittSubspaceLePred124 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end Arithmetic2.E.WittSubspaceNs908

end

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def IsMvpolyPolyWeightedHomogLePred (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem weighted_homog_prop_of_mvpoly_poly_lem_2 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem weighted_homog_sum_mem_of_mvpoly_poly_lem_6 {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact weighted_homog_prop_of_mvpoly_poly_lem_2 p w (f i) e i n hi' (hf i hi')

theorem poly_weighted_homog_eq_lem (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := weighted_homog_sum_mem_of_mvpoly_poly_lem_6 p (IsMvpolyPolyWeightedHomogLePred p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (IsMvpolyPolyWeightedHomogLePred p b) (c, i) using 1
      simp only [IsMvpolyPolyWeightedHomogLePred]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem witt_weighted_homog_prop_lem (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h_step_hyp_2004 : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at h_step_hyp_2004
  have hA := poly_weighted_homog_eq_lem p b 0 n
  have hB := poly_weighted_homog_eq_lem p b 1 n
  have hAB : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := weighted_homog_prop_of_mvpoly_poly_lem_2 p (IsMvpolyPolyWeightedHomogLePred p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← h_step_hyp_2004]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem witt_subspace_ne_zero_lem_238 : IsWittPrimeSuppEqZeroPred := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have core_arithmetic_eq_lem_15176 : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j core_arithmetic_eq_lem_15176
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := witt_weighted_homog_prop_lem p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • IsMvpolyPolyWeightedHomogLePred p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [IsMvpolyPolyWeightedHomogLePred, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end Arithmetic2.E.WittSubspaceNs908

end
