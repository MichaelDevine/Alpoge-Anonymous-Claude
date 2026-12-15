import Proofs.PolynomialRings.ConstantTuplePolynomialRings454
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace WittSubspaceGenNs4
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940
  (matrix_linear_mem_lem_974 matrix_linear_mem_lem_2724 matrix_linear_mem_lem_2042 matrix_linear_le_lem_1962 witt_subspace_eq_lem_980 core_arithmetic_ne_zero_lem_34)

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
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) T) g m (z l)) (I : CombinatoricsGraphNs4 (fun _ : σ => m + 1))
    (c : K) :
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

theorem witt_subspace_mem_lem_46 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : ArtinGaloisNs1088 p ι K}
    {z : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K dep)}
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

section matrix_linear_nonempty_lem_12
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def wittSubspaceDef_1026 (i : Fin s) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) :=
  fun l => polynomialRingsDef_856 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def wittSubspaceDef_836 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) :=
  fun l => polynomialRingsDef_856 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem witt_subspace_eq_lem_1496 (i : Fin s) : wittSubspaceDef_1026 (ι := ι) (κ := κ) (φ := φ) (m := m) p i + polynomialRingsDef_1062 (κ := κ) (φ := φ)
    (n := m + 1) p i =
    wittSubspaceDef_836 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, wittSubspaceDef_1026, wittSubspaceDef_836, polynomialRingsDef_1062]
  abel

theorem witt_subspace_eq_lem_730 (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (wittSubspaceDef_836 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1)
      (wittSubspaceDef_836 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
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
    show (threeSiteGhzOrWittVar p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < absDef_140 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

theorem witt_subspace_eq_lem_2724 (T : Finset (CombinatoricsGraphNs618 ι κ φ s)) (t : CombinatoricsGraphNs618 ι κ φ s) (ht : absDef_140 ι κ φ (m + 1) s t = m + 1) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (polynomialRingsDef_856 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_subspace_mem_lem_172 T t m).core_arithmetic_eq_lem_216 (by rw [ht, Nat.sub_self, pow_zero])

theorem witt_subspace_prop_lem_786 (T : Finset (CombinatoricsGraphNs618 ι κ φ s)) (t : CombinatoricsGraphNs618 ι κ φ s)
    (ht : absDef_140 ι κ φ (m + 1) s t = m + 1) :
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

theorem witt_subspace_mem_lem_114 (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : CombinatoricsGraphNs618 ι κ φ s) ∈ IsAbsLePred118 κ i := by
  simp [IsAbsLePred118]

end matrix_linear_nonempty_lem_12

end WittSubspaceGenNs4

end Arithmetic2.ConstantTuple
