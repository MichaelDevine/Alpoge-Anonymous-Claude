module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ} {K : Type} [CommRing K]

def IsPrimeEqPred54 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) (v : ConvexMeasureNs106 h_step_hyp_6540) : ConvexMeasureNs106 dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, h_step_hyp_6540 k = dep (φ k))

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_720 : ev K h_step_hyp_6540 (fun k => threeSiteGhzOrWittVar p dep K (φ k)) = rename (IsPrimeEqPred54 φ h) :=
  MvPolynomial.algHom_ext fun v => by rw [ideal_eq_lem_354, rename_X]; exact dite_eq_left (h v.1.1 ▸ v.2)

theorem witt_eq_lem_10 (k : κ) :
    WittVector.map (rename (IsPrimeEqPred54 φ h) : CoreArithmeticNs16 K h_step_hyp_6540 →ₐ[K] CoreArithmeticNs16 K dep).toRingHom (threeSiteGhzOrWittVar p h_step_hyp_6540 K k) =
      threeSiteGhzOrWittVar p dep K (φ k) := by
  ext1 j
  simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h1 h2 h2
  exacts [rename_X _ _, absurd (by rwa [h k] at h1) h2, absurd (by rwa [h k]) h1, map_zero _]

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_11036 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 h_step_hyp_6540) :
    deg_ne_lem p ω (Finsupp.mapDomain (IsPrimeEqPred54 φ h) a) = deg_ne_lem p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, deg_ne_lem, deg_ne_lem, map_zero, map_zero]
  | add a b ha hb => simp only [Finsupp.mapDomain_add, deg_ne_lem, map_add] at ha hb ⊢; rw [ha, hb]
  | single v c =>
    rw [Finsupp.mapDomain_single, deg_ne_lem, deg_ne_lem, Finsupp.weight_single, Finsupp.weight_single]
    simp only [IsPrimeEqPred54, val_iff_lem_160, h]

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_462 {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K h_step_hyp_6540} (hQ : Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K (fun k => ω (φ k)) γ) :
    rename (IsPrimeEqPred54 φ h) Q ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  exact (matrix_linear_eq_lem_11036 h ω b).trans_le (hQ (mem_support_iff.2 hb))

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep}

omit [Fact p.Prime] in
theorem polynomial_rings_eq_lem_1690 (v : ConvexMeasureNs106 dep) (k : ℕ) :
    deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]

theorem supp_mem_lem_30 (v : ConvexMeasureNs106 dep) (k : ℕ) :
    (X v ^ k : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (k * (ω v.1.1 * val_iff_lem_160 p v)) := by
  classical
  rw [supp_iff_lem_32, X_pow_eq_monomial]
  exact fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha), polynomial_rings_eq_lem_1690]

theorem matrix_linear_mem_lem_370 (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => le_of_eq (supp_iff_lem_32.1 hQ a ha)

theorem matrix_linear_lt_lem_114 (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ :=
  supp_iff_lem_72.2 fun a ha => ge_of_eq (supp_iff_lem_32.1 hQ a ha)

theorem matrix_linear_le_lem_1962 (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) (hγ : γ' < γ) : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω γ' :=
  supp_iff_lem_16.2 fun a ha => lt_of_lt_of_le hγ (supp_iff_lem_72.1 hQ a ha)

theorem witt_subspace_le_lem_714 (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (hγ : γ < γ') : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ' :=
  supp_iff_lem_40.2 fun a ha => lt_of_le_of_lt (supp_iff_lem_50.1 hQ a ha) hγ

theorem witt_subspace_mem_lem_300 (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω γ) (R : CoreArithmeticNs16 K dep) :
    Q * R ∈ IsSubmoduleAbsLtPred6 p dep K ω γ := by
  simpa only [add_zero] using witt_subspace_mem_lem_364 hQ (R := R) (supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 hω a)

theorem witt_subspace_mem_lem_204 {v : ConvexMeasureNs106 dep} {k : ℕ} (hQ : X v ^ k * Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLtPred2 p dep K ω (γ - k * (ω v.1.1 * val_iff_lem_160 p v)) := by
  refine supp_iff_lem_40.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := supp_iff_lem_40.1 hQ _ hm
  rw [witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690] at this
  linarith

theorem witt_subspace_dvd_of_mvpoly_poly_lem_2 {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ}
    (hA : ∀ a ∈ A.support, k ≤ a v) : X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  exact Finset.dvd_sum fun a ha =>
    monomial_dvd_monomial.2 ⟨Or.inr (Finsupp.single_le_iff.2 (hA a ha)), one_dvd _⟩

theorem core_arithmetic_ne_zero_lem_34 [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ wittSubspaceDef_564 T l :=
  ite_nonneg zero_le_one le_rfl

theorem witt_subspace_eq_lem_980 [Fintype ι] [DecidableEq ι] : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

private theorem prime_le_lem_12 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

private theorem witt_subspace_eq_lem_1548 (hn : ∀ l, dep l ≤ n) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (wittSubspaceDef_564 T) a = (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  rw [eq_div_iff (pow_pos prime_le_lem_12 n).ne', witt_subspace_eq_lem_3468 hn]

omit [Fact p.Prime] in
theorem mono_mem_lem_16 : Monotone (wittSubspaceDef_172 p dep K n T).F := WittJetPolynomials.mono_mem_lem_14 _

omit [Fact p.Prime] in
theorem mono_mem_lem_4 (c : K) : algebraMap K (CoreArithmeticNs16 K dep) c ∈ (wittSubspaceDef_172 p dep K n T).F 0 :=
  WittJetPolynomials.polynomial_rings_mem_lem_514 _ c

theorem mono_prop_lem_22 (y : ArtinGaloisNs1088 p ι K) : Monotone (wittSubspaceDef_78 dep K n T y).F :=
  fun _ _ hx _ hQ => WittJetPolynomials.mono_mem_lem_14 (R := K) (fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n T v : ℤ)) hx hQ

theorem witt_subspace_le_lem_1150 (y : ArtinGaloisNs1088 p ι K) (c : K) : algebraMap K (CoreArithmeticNs16 K dep) c ∈ (wittSubspaceDef_78 dep K n T y).F 0 := by
  change mvpoly_poly_eq_lem_4 dep K y (algebraMap K (CoreArithmeticNs16 K dep) c) ∈
    (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c

theorem matrix_linear_mem_lem_2724 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (wittSubspaceDef_172 p dep K n T).F x) :
    Q ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (x * p / (p : ℝ) ^ n) := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hQ a ha
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h1
  rw [witt_subspace_eq_lem_1548 hn, div_le_div_iff_of_pos_right (pow_pos prime_le_lem_12 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

theorem matrix_linear_mem_lem_2042 (hn : ∀ l, dep l ≤ n) {y : ArtinGaloisNs1088 p ι K} {s : ℕ}
    (hQ : Q ∈ (wittSubspaceDef_78 dep K n T y).F (-s)) :
    mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLePred4 p dep K (wittSubspaceDef_564 T) (s * p / (p : ℝ) ^ n) := by
  refine supp_iff_lem_72.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (IsWittSubspaceLePred124 p n T) a := WittJetPolynomials.polynomial_rings_iff_of_mvpoly_poly_lem_128.1 hQ a ha
  rw [witt_subspace_eq_lem_1548 hn, div_le_div_iff_of_pos_right (pow_pos prime_le_lem_12 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem witt_subspace_eq_lem_3048 (a : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    deg_ne_lem p 1 a = (∑ l, absDef_436 p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  simp only [sum_eq_lem_1924, Pi.one_apply, one_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]

theorem witt_subspace_mem_of_coeff_lem_10 (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K dep)}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) Finset.univ) c m (z l)) {A : CoreArithmeticNs16 K fun _ : κ => m + 1}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 γ) : ev K _ z A ∈ IsSubmoduleAbsLePred p dep K 1 (c * γ) := by
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos prime_le_lem_12 m
  have key : ∀ a ∈ A.support, ((∑ l, absDef_436 p a l : ℕ) : ℝ) ≤ γ * (p : ℝ) ^ m := fun a ha => by
    have h := supp_iff_lem_50.1 hA a ha
    rwa [witt_subspace_eq_lem_3048, pow_succ, mul_div_mul_right _ _ prime_le_lem_12.ne', div_le_iff₀ matrix_linear_eq_lem_7668] at h
  have h1 := witt_subspace_mem_of_mono_supp_lem (Q := A) (wittSubspaceDef_172 p dep K (m + 1) Finset.univ) mono_mem_lem_16 mono_mem_lem_4 (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor]
      push_cast
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast key a ha) (Nat.cast_nonneg c)
  have h2 := matrix_linear_mem_lem_2724 hn h1
  rw [witt_subspace_eq_lem_980] at h2
  refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h2 a ha).trans ?_
  rw [pow_succ, mul_div_mul_right _ _ prime_le_lem_12.ne', div_le_iff₀ matrix_linear_eq_lem_7668]
  exact Int.floor_le _

omit [Fintype ι] in
theorem witt_subspace_mem_lem_246 (hn : ∀ l, dep l ≤ m + 1) {y : ArtinGaloisNs1088 p ι K} {η : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K dep)}
    (hη : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 dep K (m + 1) T y) (-1) m (η l)) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    mvpoly_poly_eq_lem_4 dep K y (ev K _ η (monomial I 1)) ∈ IsSubmoduleAbsLePred4 p dep K (wittSubspaceDef_564 T) (deg_ne_lem p 1 I) := by
  classical
  rw [witt_subspace_eq_lem_3048]
  refine matrix_linear_mem_lem_2042 hn (witt_subspace_mem_of_mono_supp_lem _ (mono_prop_lem_22 y) (witt_subspace_le_lem_1150 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  simp

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
