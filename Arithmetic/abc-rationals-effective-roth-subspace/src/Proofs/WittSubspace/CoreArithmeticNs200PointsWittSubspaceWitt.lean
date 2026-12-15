import Proofs.MatrixLinear.CoreArithmeticNs200PrimeStruct82
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem
import Proofs.CoreArithmetic.CoreArithmeticNs200CoreArithmeticNe

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (matrix_linear_mem_lem_974 matrix_linear_mem_lem_2724 matrix_linear_mem_lem_2042 matrix_linear_le_lem_1962
  witt_subspace_eq_lem_980 core_arithmetic_ne_zero_lem_34)

section coreArithmeticDef_1730
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem witt_subspace_prop_of_witt_lem_28 {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {g : ℤ} {a b : WittVector p S}
    (ha : WittJetPolynomials.LinearRecurrenceNs54 Φ g m a) (hb : WittJetPolynomials.LinearRecurrenceNs54 Φ g m b) : WittJetPolynomials.LinearRecurrenceNs54 Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.mvpoly_poly_eq_lem_14

private theorem sum_mem_of_mono_lem_8 [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : WittJetPolynomials.FilteredRingGrading S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : ArtinGaloisNs1088 p σ S} {g : ℤ} (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 Φ g m (z l)) (I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (absDef_436 p I l : ℤ)) :=
  witt_subspace_mem_of_mono_supp_lem Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem sum_eq_lem_1734 [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (absDef_436 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * deg_ne_lem p 1 I := by
  rw [sum_eq_lem_1924]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem witt_subspace_mem_of_coeff_lem_12 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K dep)} {g : ℤ} (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) T) g m (z l))
    (I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (g * deg_ne_lem p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← sum_eq_lem_1734]
  exact matrix_linear_mem_lem_2724 hn (sum_mem_of_mono_lem_8 (Φ := wittSubspaceDef_172 p dep K (m + 1) T)
    (WittJetPolynomials.mono_mem_lem_14 _) (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) hz I c)

theorem witt_subspace_mem_lem_478 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) T) g m (z l)) {A : CoreArithmeticNs16 K (fun _ : σ => m + 1)}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 γ) :
    ev K _ z A ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_
    (witt_subspace_mem_of_coeff_lem_12 hn hz a _)
  exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (by exact_mod_cast hg)

theorem witt_subspace_mem_lem_24 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : ArtinGaloisNs1088 p L K} {z : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K dep)}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 dep K (m + 1) T y) (-1) m (z l)) {I : CombinatoricsGraphNs4 (fun _ : σ => m + 1)}
    (hI : γ < deg_ne_lem p 1 I) :
    ev K _ z (monomial I 1) ∈ submoduleDef_36 dep K y (wittSubspaceDef_564 T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := sum_mem_of_mono_lem_8 (K := K) (Φ := wittSubspaceDef_78 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittJetPolynomials.mono_mem_lem_14 _ hxy hP)
    (fun c => by
      change mvpoly_poly_eq_lem_4 dep K y (algebraMap K _ c) ∈ (WittJetPolynomials.mvpolyPolyDef_300 K _).F 0
      rw [AlgHom.commutes]
      exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) hz I 1
  rw [neg_mul] at h
  have h' := matrix_linear_mem_lem_2042 hn h
  rw [sum_eq_lem_1734, Int.cast_one, one_mul] at h'
  exact matrix_linear_le_lem_1962 hI h'

end coreArithmeticDef_1730

private theorem witt_subspace_mem_lem_14 {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N}
    (x₀ : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 L V)) (l : List (ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 L V)))
    (h0 : q ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y w) :
    q ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def wittSubspaceDef_164 (i : Fin s) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s)) :=
  fun l => matrixLinearDef_824 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def wittSubspaceDef_494 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s)) :=
  fun l => matrixLinearDef_824 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem witt_subspace_prop_lem_578 (i : Fin s) :
    wittSubspaceDef_164 (κ := κ) (φ := φ) (m := m) p i + matrixLinearDef_386 (κ := κ) (φ := φ) (n := m + 1) p i =
      wittSubspaceDef_494 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, wittSubspaceDef_164, wittSubspaceDef_494, matrixLinearDef_386]
  abel

theorem witt_subspace_eq_lem_1314 :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (wittSubspaceDef_494 (κ := κ) (φ := φ) (m := m) (s := s) p) =
      primeDef_264 (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [ideal_eq_lem_354, primeDef_264, rename_X]
  change (threeSiteGhzOrWittVar p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk,
    show v.1.2 < primeDef_182 ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem witt_subspace_eq_lem_1206 (i : Fin s) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (wittSubspaceDef_164 (κ := κ) (φ := φ) (m := m) p i) =
      matrixLinearDef_74 (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [ideal_eq_lem_354, matrixLinearDef_74, rename_X]
  change (threeSiteGhzOrWittVar p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk,
    show v.1.2 < primeDef_182 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem witt_subspace_mem_lem_110 [Finite (PolynomialRingsNs2322 ι κ φ s)] (T : Finset (PolynomialRingsNs2322 ι κ φ s))
    (t : PolynomialRingsNs2322 ι κ φ s) (ht : primeDef_182 ι κ φ (m + 1) s t = m + 1) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (matrixLinearDef_824 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (PolynomialRingsNs2322 ι κ φ s)
  (witt_subspace_mem_lem_172 T t m).core_arithmetic_eq_lem_216 (by rw [ht, Nat.sub_self, pow_zero])

theorem witt_subspace_prop_lem_694 [Finite (PolynomialRingsNs2322 ι κ φ s)] (T : Finset (PolynomialRingsNs2322 ι κ φ s))
    (i : Fin s) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) T) 1 m
      (matrixLinearDef_386 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : primeDef_182 ι κ φ (m + 1) s t = m + 1) :=
    (witt_subspace_mem_lem_110 (p := p) T t ht).mono (WittJetPolynomials.mono_mem_lem_14 _) (by split_ifs <;> norm_num)
  witt_subspace_prop_of_witt_lem_28 (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem witt_subspace_prop_lem_1012 (i : Fin s) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) 1 m
      (wittSubspaceDef_164 (κ := κ) (φ := φ) (m := m) p i l) :=
  (witt_subspace_mem_lem_110 Finset.univ _ rfl).core_arithmetic_eq_lem_216 (by simp)

theorem witt_subspace_prop_lem_330 {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred146 κ i'))
      0 m (wittSubspaceDef_164 (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : PolynomialRingsNs2322 ι κ φ s) ∉ IsAbsLePred146 κ i' := by
    simp [IsAbsLePred146, not_le.2 hi]
  exact (witt_subspace_mem_lem_110 (IsAbsLePred146 κ i') _ rfl).core_arithmetic_eq_lem_216 (by simp [h])

theorem witt_subspace_prop_lem_788 (i : Fin s) (y : PolynomialRingsNs2322 ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred146 κ i)
      (wittDef_82 p _ y)) (-1) m (matrixLinearDef_386 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s)
  set Φ := wittSubspaceDef_78 (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred146 κ i)
    (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y)
  have hmem (t : PolynomialRingsNs2322 ι κ φ s) (ht : t ∈ IsAbsLePred146 κ i)
      (hd : primeDef_182 ι κ φ (m + 1) s t = m + 1) :
      WittJetPolynomials.LinearRecurrenceNs54 Φ (-1) m (threeSiteGhzOrWittVar p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) t - wittDef_82 p R y t) := by
    have h := witt_subspace_mem_lem_446 (dep := primeDef_182 ι κ φ (m + 1) s) (K := MatrixLinearNs370.AlgClosureLoc6 p)
      (n := m + 1) (IsAbsLePred146 κ i) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, ArtinGaloisNs1088.witt_eq_lem_34] at h
    exact h
  have hE :
      WittJetPolynomials.LinearRecurrenceNs54 Φ (-1) m (wittDef_82 p R y (.inl l) - wittDef_82 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (wittDef_82 p R y (.inl l) - wittDef_82 p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, witt_eq_lem_16 (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have h_eq_hyp_1326 := hmem (.inl l) (by simp [IsAbsLePred146]) rfl
  have h_step_hyp_19802 := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [IsAbsLePred146]) rfl
  have key : matrixLinearDef_386 (κ := κ) (φ := φ) (n := m + 1) p i l =
      (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (.inl l) - wittDef_82 p R y (.inl l) -
        (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittDef_82 p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittDef_82 p R y (.inl l) - wittDef_82 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold matrixLinearDef_386 matrixLinearDef_824
    abel
  rw [key]
  exact (witt_subspace_prop_of_witt_lem_28 h_eq_hyp_1326 h_step_hyp_19802).add hE

end points

theorem matrix_linear_eq_lem_5314 : IsMvpolyPolyPrimeLePred32 := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_lin_indep_not_hyp := core_arithmetic_le_lem_6654 (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set h_mem_hyp_2406 := 2 * polynomialRingsDef_56 k s * N
  set term : CombinatoricsGraphNs4 (fun _ : ι => m + 1) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s) := fun J =>
    matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (matrixLinearDef_386 (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with h_abs_hyp_36
  set S := (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support
  have h_step_hyp_22448 : primeDef_264 (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← witt_subspace_eq_lem_1314 (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← witt_subspace_prop_lem_578 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [witt_subspace_eq_lem_1206]
  have IsPolyCoeffNatDegLePred6 (J : CombinatoricsGraphNs4 (fun _ : ι => m + 1)) : term J ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 := by
    have hB := witt_subspace_mem_lem_478 h_lin_indep_not_hyp zero_le_one (witt_subspace_prop_lem_1012 (p := p) i) (witt_subspace_mem_lem_516 J hC)
    have hH := witt_subspace_mem_of_coeff_lem_12 h_lin_indep_not_hyp (witt_subspace_prop_lem_694 (p := p) Finset.univ i) J 1
    rw [witt_subspace_eq_lem_1206, witt_subspace_eq_lem_980] at hB
    rw [witt_subspace_eq_lem_980] at hH
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by simp) (witt_subspace_mem_lem_190 hB hH)
  have hoff (J : CombinatoricsGraphNs4 (fun _ : ι => m + 1)) (matrix_eq_zero_lem_168 : deg_ne_lem p 1 J ≤ h_mem_hyp_2406) (i' : Fin s) (hi' : i' < i) :
      term J ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred146 κ i')) h_mem_hyp_2406 := by
    have hB := witt_subspace_mem_lem_478 h_lin_indep_not_hyp le_rfl (witt_subspace_prop_lem_330 (p := p) hi') (witt_subspace_mem_lem_516 J hC)
    have hH := witt_subspace_mem_of_coeff_lem_12 h_lin_indep_not_hyp (witt_subspace_prop_lem_694 (p := p) (IsAbsLePred146 κ i') i) J 1
    rw [witt_subspace_eq_lem_1206] at hB
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by simpa using matrix_eq_zero_lem_168) (witt_subspace_mem_lem_190 hB hH)
  refine ⟨S.filter (fun J => deg_ne_lem p 1 J ≤ h_mem_hyp_2406), fun J matrix_eq_zero_lem_168 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
    exact ⟨hJ', IsPolyCoeffNatDegLePred6 J, hoff J hJ'⟩
  have hsplit : primeDef_264 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => deg_ne_lem p 1 J ≤ h_mem_hyp_2406), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ deg_ne_lem p 1 J ≤ h_mem_hyp_2406), term J * A := by
    rw [h_step_hyp_22448, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => deg_ne_lem p 1 J ≤ h_mem_hyp_2406)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have matrix_linear_exists_lem_288 (g : ι → Fin (wittSubspaceDef_388 ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ deg_ne_lem p 1 J ≤ h_mem_hyp_2406), term J * A ∈
        submoduleDef_36 (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p _ (y' (.inr (.inr (i, g)))))
          (wittSubspaceDef_564 (IsAbsLePred146 κ i)) h_mem_hyp_2406 := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [matrixDef_224, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J matrix_eq_zero_lem_168 => ?_
    have hI := witt_subspace_mem_lem_24 h_lin_indep_not_hyp (witt_subspace_prop_lem_788 (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 matrix_eq_zero_lem_168).2)
    have e : term J * A = ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1)
        (matrixLinearDef_386 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) * A) := by
      simp only [h_abs_hyp_36]
      ring
    rw [e]
    exact witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => supp_iff_lem_40.2 fun a ha =>
    (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 (IsPolyCoeffNatDegLePred6 J) hA) a ha).trans_lt hN, ?_⟩
  exact witt_subspace_mem_lem_14 _ _ (matrix_linear_exists_lem_288 _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact matrix_linear_exists_lem_288 g

end ExplicitBounds.CoreArithmeticNs200
