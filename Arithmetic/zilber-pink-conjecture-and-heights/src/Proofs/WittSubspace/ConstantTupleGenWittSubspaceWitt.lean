import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMemPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace WittSubspaceGenNs4
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (matrix_linear_mem_lem_974 matrix_linear_mem_lem_2724 matrix_linear_mem_lem_2042 matrix_linear_le_lem_1962 witt_subspace_eq_lem_980 core_arithmetic_ne_zero_lem_34)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem witt_subspace_prop_of_witt_lem_80 {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {g : ℤ} {a b : WittVector p S}
    (ha : WittJetPolynomials.LinearRecurrenceNs54 Φ g m a) (hb : WittJetPolynomials.LinearRecurrenceNs54 Φ g m b) : WittJetPolynomials.LinearRecurrenceNs54 Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.mvpoly_poly_eq_lem_14

theorem sum_mem_of_mono_lem {S : Type} [CommRing S] [Algebra K S] {Φ : WittJetPolynomials.FilteredRingGrading S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : ArtinGaloisNs1088 p σ S} {g : ℤ} (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 Φ g m (z l))
    (I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (absDef_436 p I l : ℤ)) :=
  witt_subspace_mem_of_mono_supp_lem Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem sum_eq_lem_1932 (g : ℤ) (I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (absDef_436 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * deg_ne_lem p 1 I := by
  rw [sum_eq_lem_1924]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem witt_subspace_mem_lem_164 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K dep)} {g : ℤ}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) T) g m (z l)) (I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (g * deg_ne_lem p 1 I) := by
  rw [← sum_eq_lem_1932]
  exact matrix_linear_mem_lem_2724 hn (sum_mem_of_mono_lem (Φ := wittSubspaceDef_172 p dep K (m + 1) T) (WittJetPolynomials.mono_mem_lem_14 _)
    (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) hz I c)

theorem witt_subspace_mem_lem_170 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) T) g m (z l)) {A : CoreArithmeticNs16 K (fun _ : σ => m + 1)}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 γ) : ev K _ z A ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_lem_164 hn hz a _)
  exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (by exact_mod_cast hg)

theorem witt_subspace_mem_lem_46 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : ArtinGaloisNs1088 p ι K} {z : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K dep)}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 dep K (m + 1) T y) (-1) m (z l)) {I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)}
    (hI : γ < deg_ne_lem p 1 I) : ev K _ z (monomial I 1) ∈ submoduleDef_36 dep K y (wittSubspaceDef_564 T) γ := by
  have h := sum_mem_of_mono_lem (K := K) (Φ := wittSubspaceDef_78 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittJetPolynomials.mono_mem_lem_14 _ hxy hP)
    (fun c => by
      show mvpoly_poly_eq_lem_4 dep K y (algebraMap K _ c) ∈ (WittJetPolynomials.mvpolyPolyDef_300 K _).F 0
      rw [AlgHom.commutes]
      exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) hz I 1
  rw [neg_mul] at h
  have h' := matrix_linear_mem_lem_2042 hn h
  rw [sum_eq_lem_1932, Int.cast_one, one_mul] at h'
  exact matrix_linear_le_lem_1962 hI h'
end gen

private theorem witt_subspace_mem_of_prime_lem_42 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)))
    (h0 : q ∈ submoduleAbsDef_12 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleAbsDef_12 p dep N y w) : q ∈ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleAbsDef_12 p dep N y a ⊓ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section matrix_linear_nonempty_lem_12
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def wittSubspaceDef_1026 (i : Fin s) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) :=
  fun l => polynomialRingsDef_856 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def wittSubspaceDef_836 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) :=
  fun l => polynomialRingsDef_856 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem witt_subspace_eq_lem_1496 (i : Fin s) : wittSubspaceDef_1026 (ι := ι) (κ := κ) (φ := φ) (m := m) p i + polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i =
    wittSubspaceDef_836 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, wittSubspaceDef_1026, wittSubspaceDef_836, polynomialRingsDef_1062]
  abel

theorem witt_subspace_eq_lem_730 (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (wittSubspaceDef_836 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (wittSubspaceDef_836 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, IsCoreArithmeticEqPred10, rename_X]
    show (threeSiteGhzOrWittVar p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < absDef_140 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem witt_subspace_eq_lem_430 (i : Fin s) (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (wittSubspaceDef_1026 (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      polynomialRingsDef_544 (κ := κ) (φ := φ) p i C := by
  have : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (wittSubspaceDef_1026 (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      polynomialRingsDef_544 (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, polynomialRingsDef_544, rename_X]
    show (threeSiteGhzOrWittVar p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < absDef_140 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem witt_subspace_le_lem_984 : ∀ t, absDef_140 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold absDef_140
  split <;> omega

theorem witt_subspace_eq_lem_2724 (T : Finset (CombinatoricsGraphNs618 ι κ φ s)) (t : CombinatoricsGraphNs618 ι κ φ s) (ht : absDef_140 ι κ φ (m + 1) s t = m + 1) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (polynomialRingsDef_856 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_subspace_mem_lem_172 T t m).core_arithmetic_eq_lem_216 (by rw [ht, Nat.sub_self, pow_zero])

theorem witt_subspace_prop_lem_786 (T : Finset (CombinatoricsGraphNs618 ι κ φ s)) (t : CombinatoricsGraphNs618 ι κ φ s) (ht : absDef_140 ι κ φ (m + 1) s t = m + 1) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) T) 1 m
      (polynomialRingsDef_856 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_subspace_eq_lem_2724 T t ht).mono (WittJetPolynomials.mono_mem_lem_14 _) (by split_ifs <;> norm_num)

theorem witt_subspace_prop_lem_488 (T : Finset (CombinatoricsGraphNs618 ι κ φ s)) (i : Fin s) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) T) 1 m
      (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  witt_subspace_prop_of_witt_lem_80 (witt_subspace_prop_lem_786 T _ rfl) (witt_subspace_prop_lem_786 T _ rfl)

theorem witt_subspace_prop_lem_160 (i : Fin s) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) 1 m
      (wittSubspaceDef_1026 (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (witt_subspace_eq_lem_2724 Finset.univ _ rfl).core_arithmetic_eq_lem_216 (by simp)

theorem witt_subspace_prop_lem_632 {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred118 κ i')) 0 m
      (wittSubspaceDef_1026 (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : CombinatoricsGraphNs618 ι κ φ s) ∉ IsAbsLePred118 κ i' := by
    simp [IsAbsLePred118, not_le.2 hi]
  exact (witt_subspace_eq_lem_2724 (IsAbsLePred118 κ i') _ rfl).core_arithmetic_eq_lem_216 (by simp [h])

theorem witt_subspace_mem_lem_200 (i : Fin s) (l : ι) : (.inl l : CombinatoricsGraphNs618 ι κ φ s) ∈ IsAbsLePred118 κ i := by
  simp [IsAbsLePred118]

theorem witt_subspace_mem_lem_114 (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : CombinatoricsGraphNs618 ι κ φ s) ∈ IsAbsLePred118 κ i := by
  simp [IsAbsLePred118]

theorem witt_subspace_prop_lem_266 (i : Fin s) (y : CombinatoricsGraphNs618 ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred118 κ i) (wittDef_82 p _ y)) (-1) m
      (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := witt_subspace_mem_lem_446 (dep := absDef_140 ι κ φ (m + 1) s) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1) (IsAbsLePred118 κ i)
    (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) (.inl l : CombinatoricsGraphNs618 ι κ φ s) (show m < absDef_140 ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := witt_subspace_mem_lem_446 (dep := absDef_140 ι κ φ (m + 1) s) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1) (IsAbsLePred118 κ i)
    (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) (.inr (.inr (.inr (.inl (i, l)))) : CombinatoricsGraphNs618 ι κ φ s)
    (show m < absDef_140 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (witt_subspace_mem_lem_200 i l)] at hm
  rw [if_pos (witt_subspace_mem_lem_114 i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - absDef_140 ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - absDef_140 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [ArtinGaloisNs1088.witt_eq_lem_34] at hm hc
  have hE : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred118 κ i) (wittDef_82 p _ y)) (-1) m
      (wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inl l) -
        wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) (fun _ : CombinatoricsGraphNs618 ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      witt_eq_lem_16 (hy l)
    have ht : WittVector.truncate (m + 1)
        (wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inl l) -
          wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((threeSiteGhzOrWittVar p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl l) -
          wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inl l)) -
        (threeSiteGhzOrWittVar p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inl l) -
        wittDef_82 p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [polynomialRingsDef_1062, polynomialRingsDef_856]
    abel
  rw [key]
  exact (witt_subspace_prop_of_witt_lem_80 hm hc).add hE
end matrix_linear_nonempty_lem_12

end WittSubspaceGenNs4

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (matrix_linear_mem_lem_974 core_arithmetic_ne_zero_lem_34) in
theorem witt_subspace_exists_lem_120 : IsMvpolyPolyPrimeLePred56 := by
  intro h_step_hyp_51384 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_hyp_22448 : IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support,
        polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittSubspaceGenNs4.witt_subspace_eq_lem_730 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← WittSubspaceGenNs4.witt_subspace_eq_lem_1496 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430]
  have IsPolyCoeffNatDegLePred6 : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1),
      polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 := by
    intro J
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (WittSubspaceGenNs4.witt_subspace_le_lem_984 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (WittSubspaceGenNs4.witt_subspace_prop_lem_160 (p := p) i) (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (WittSubspaceGenNs4.witt_subspace_le_lem_984 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) Finset.univ i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hB
    rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hH
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (witt_subspace_mem_lem_190 hB hH)
  have hoff : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1), deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N → ∀ i' : Fin s, i' < i →
      polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i')) (2 * artinGaloisDef_1422 k s * N) := by
    intro J matrix_eq_zero_lem_168 i' hi'
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (WittSubspaceGenNs4.witt_subspace_le_lem_984 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (WittSubspaceGenNs4.witt_subspace_prop_lem_632 (p := p) hi') (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (WittSubspaceGenNs4.witt_subspace_le_lem_984 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) (IsAbsLePred118 κ i') i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430] at hB
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact matrix_eq_zero_lem_168)
      (witt_subspace_mem_lem_190 hB hH)
  refine ⟨(core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
    fun J matrix_eq_zero_lem_168 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
    exact ⟨hJ', IsPolyCoeffNatDegLePred6 J, hoff J hJ'⟩
  ·
    have hsplit : IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_step_hyp_22448, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_prod_mem_hyp_44 : ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDef_258 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
      Submodule.sum_mem _ fun J _ => supp_iff_lem_40.2 fun a ha => (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 (IsPolyCoeffNatDegLePred6 J) hA) a ha).trans_lt hN
    have matrix_linear_exists_lem_288 : ∀ g : ι → Fin (matrixLinearDef_164 ι (m + 1) s k + 1),
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p _ (y' (.inr (.inr (i, g))))) (wittSubspaceDef_564 (IsAbsLePred118 κ i))
          (2 * artinGaloisDef_1422 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : artinGaloisDef_864 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            artinGaloisDef_864 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [artinGaloisDef_864]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J matrix_eq_zero_lem_168 => ?_
      have hJ' : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 J := not_le.1 (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
      have hI := WittSubspaceGenNs4.witt_subspace_mem_lem_46 (WittSubspaceGenNs4.witt_subspace_le_lem_984 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (WittSubspaceGenNs4.witt_subspace_prop_lem_266 (p := p) i _ hy) hJ'
      have := witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) hI (polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_prod_mem_hyp_44, ?_⟩
    unfold polynomialRingsDef_1168
    refine WittSubspaceGenNs4.witt_subspace_mem_of_prime_lem_42 _ _ (matrix_linear_exists_lem_288 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact matrix_linear_exists_lem_288 g

end Arithmetic2.ConstantTuple
