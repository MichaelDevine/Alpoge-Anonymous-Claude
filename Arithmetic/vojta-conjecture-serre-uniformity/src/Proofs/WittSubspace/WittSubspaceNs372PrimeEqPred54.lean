module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ} {K : Type} [CommRing K]

def IsPrimeEqPred54 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) (v : ConvexMeasureNs106 h_step_hyp_6540) : ConvexMeasureNs106 dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, h_step_hyp_6540 k = dep (φ k))

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_720 : ev K h_step_hyp_6540 (fun k => threeSiteGhzOrWittVar p dep K (φ k)) = rename (IsPrimeEqPred54 φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [ideal_eq_lem_354, rename_X, threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left core_arithmetic_eq_lem_15176]
  rfl

theorem witt_eq_lem_10 (k : κ) :
    WittVector.map (rename (IsPrimeEqPred54 φ h) : CoreArithmeticNs16 K h_step_hyp_6540 →ₐ[K] CoreArithmeticNs16 K dep).toRingHom (threeSiteGhzOrWittVar p h_step_hyp_6540 K k) = threeSiteGhzOrWittVar p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, threeSiteGhzOrWittVar, threeSiteGhzOrWittVar, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < h_step_hyp_6540 k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_11036 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 h_step_hyp_6540) :
    deg_ne_lem p ω (Finsupp.mapDomain (IsPrimeEqPred54 φ h) a) = deg_ne_lem p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [Finsupp.mapDomain_add, deg_ne_lem, deg_ne_lem, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, deg_ne_lem, deg_ne_lem, Finsupp.weight_single, Finsupp.weight_single]
    simp only [IsPrimeEqPred54, val_iff_lem_160, h]

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_462 {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K h_step_hyp_6540} (hQ : Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K (fun k => ω (φ k)) γ) :
    rename (IsPrimeEqPred54 φ h) Q ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show deg_ne_lem p ω _ ≤ γ
  rw [matrix_linear_eq_lem_11036]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep}

omit [Fact p.Prime] in
theorem polynomial_rings_eq_lem_1690 (v : ConvexMeasureNs106 dep) (k : ℕ) : deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]

theorem supp_mem_lem_30 (v : ConvexMeasureNs106 dep) (k : ℕ) : (X v ^ k : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (k * (ω v.1.1 * val_iff_lem_160 p v)) := by
  classical
  rw [supp_iff_lem_32, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), polynomial_rings_eq_lem_1690]

theorem matrix_linear_mem_lem_370 (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).le

theorem matrix_linear_lt_lem_114 (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ :=
  supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).ge

theorem matrix_linear_le_lem_1962 (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) (hγ : γ' < γ) : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω γ' :=
  supp_iff_lem_16.2 fun a ha => hγ.trans_le (supp_iff_lem_72.1 hQ a ha)

theorem witt_subspace_le_lem_714 (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (hγ : γ < γ') : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ' :=
  supp_iff_lem_40.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans_lt hγ

theorem witt_subspace_mem_lem_300 (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω γ) (R : CoreArithmeticNs16 K dep) : Q * R ∈ IsSubmoduleAbsLtPred6 p dep K ω γ := by
  simpa using witt_subspace_mem_lem_364 hQ (supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 hω a : R ∈ IsSubmoduleAbsLePred4 p dep K ω 0)

theorem witt_subspace_mem_lem_204 {v : ConvexMeasureNs106 dep} {k : ℕ} (hQ : X v ^ k * Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLtPred2 p dep K ω (γ - k * (ω v.1.1 * val_iff_lem_160 p v)) := by
  refine supp_iff_lem_40.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := supp_iff_lem_40.1 hQ _ hm
  rw [witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690] at this
  linarith

theorem witt_subspace_dvd_of_mvpoly_poly_lem_2 {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem core_arithmetic_ne_zero_lem_34 [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ wittSubspaceDef_564 T l := by
  unfold wittSubspaceDef_564; split_ifs <;> norm_num

theorem witt_subspace_eq_lem_980 [Fintype ι] [DecidableEq ι] : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [wittSubspaceDef_564]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem mono_mem_lem_16 : Monotone (wittSubspaceDef_172 p dep K n T).F := WittJetPolynomials.mono_mem_lem_14 _

omit [Fact p.Prime] in
theorem mono_mem_lem_4 (c : K) : algebraMap K (CoreArithmeticNs16 K dep) c ∈ (wittSubspaceDef_172 p dep K n T).F 0 := WittJetPolynomials.polynomial_rings_mem_lem_514 _ c

theorem mono_prop_lem_22 (y : ArtinGaloisNs1088 p ι K) : Monotone (wittSubspaceDef_78 dep K n T y).F :=
  fun _ _ hx _ hQ => WittJetPolynomials.mono_mem_lem_14 (R := K) (fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n T v : ℤ)) hx hQ

theorem witt_subspace_le_lem_1150 (y : ArtinGaloisNs1088 p ι K) (c : K) : algebraMap K (CoreArithmeticNs16 K dep) c ∈ (wittSubspaceDef_78 dep K n T y).F 0 := by
  show mvpoly_poly_eq_lem_4 dep K y (algebraMap K (CoreArithmeticNs16 K dep) c) ∈ (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c

theorem matrix_linear_mem_lem_2724 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (wittSubspaceDef_172 p dep K n T).F x) :
    Q ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hQ a ha
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h1
  have h2 : ((Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← witt_subspace_eq_lem_3468 hn]
  gcongr

theorem matrix_linear_mem_lem_2042 (hn : ∀ l, dep l ≤ n) {y : ArtinGaloisNs1088 p ι K} {s : ℕ} (hQ : Q ∈ (wittSubspaceDef_78 dep K n T y).F (-s)) :
    mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLePred4 p dep K (wittSubspaceDef_564 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine supp_iff_lem_72.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (IsWittSubspaceLePred124 p n T) a := WittJetPolynomials.polynomial_rings_iff_of_mvpoly_poly_lem_128.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← witt_subspace_eq_lem_3468 hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem witt_subspace_eq_lem_3048 (a : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    deg_ne_lem p 1 a = (∑ l, absDef_436 p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [sum_eq_lem_1924, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem witt_subspace_mem_of_coeff_lem_10 (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K dep)}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) Finset.univ) c m (z l)) {A : CoreArithmeticNs16 K fun _ : κ => m + 1}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 γ) : ev K _ z A ∈ IsSubmoduleAbsLePred p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := witt_subspace_mem_of_mono_supp_lem (Q := A) (wittSubspaceDef_172 p dep K (m + 1) Finset.univ) mono_mem_lem_16 mono_mem_lem_4 (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := supp_iff_lem_50.1 hA a ha
      rw [witt_subspace_eq_lem_3048, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := matrix_linear_mem_lem_2724 hn h1
  rw [witt_subspace_eq_lem_980] at h3
  refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem witt_subspace_mem_lem_246 (hn : ∀ l, dep l ≤ m + 1) {y : ArtinGaloisNs1088 p ι K} {η : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K dep)}
    (hη : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 dep K (m + 1) T y) (-1) m (η l)) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    mvpoly_poly_eq_lem_4 dep K y (ev K _ η (monomial I 1)) ∈ IsSubmoduleAbsLePred4 p dep K (wittSubspaceDef_564 T) (deg_ne_lem p 1 I) := by
  classical
  rw [witt_subspace_eq_lem_3048]
  refine matrix_linear_mem_lem_2042 hn (witt_subspace_mem_of_mono_supp_lem _ (mono_prop_lem_22 y) (witt_subspace_le_lem_1150 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
