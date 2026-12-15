module
public import Proofs.MatrixLinear.WittSubspaceNs1048CoreArithmeticEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : CoreArithmeticNs16 K dep}

theorem matrix_linear_mem_lem_974 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ IsSubmoduleAbsLePred p dep K ω' γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => ((sum_le_lem_1482 hω a).trans (supp_iff_lem_50.1 h a ha)).trans hγ

theorem matrix_linear_mem_lem_702 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω' γ) : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ' :=
  supp_iff_lem_40.2 fun a ha => ((sum_le_lem_1482 hω a).trans_lt (supp_iff_lem_40.1 h a ha)).trans_le hγ

theorem matrix_linear_mem_lem_746 (h : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_40.1 h a ha).le

theorem matrix_linear_mem_lem_370 (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h a ha).le

theorem matrix_linear_lt_lem_114 (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ :=
  supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 h a ha).ge

theorem matrix_linear_le_lem_1962 (hγ : γ' < γ) (h : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω γ' :=
  supp_iff_lem_16.2 fun a ha => hγ.trans_le (supp_iff_lem_72.1 h a ha)

theorem matrix_linear_mem_lem_2182 (hω : ∀ l, 0 ≤ ω l) (Q : CoreArithmeticNs16 K dep) : Q ∈ IsSubmoduleAbsLePred4 p dep K ω 0 :=
  supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 hω a

theorem mvpoly_poly_supp_mem_lem_18 (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (ω v.1.1 * val_iff_lem_160 p v) :=
  supp_iff_lem_32.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, deg_ne_lem, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem matrix_linear_le_lem_2118 (τ : ℝ) (a : CombinatoricsGraphNs4 dep) : deg_ne_lem p (fun _ => τ) a = τ * deg_ne_lem p 1 a := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem core_arithmetic_ne_zero_lem_34 (T : Finset ι) (l : ι) : 0 ≤ wittSubspaceDef_564 T l := by
  unfold wittSubspaceDef_564; split_ifs <;> norm_num

theorem matrix_linear_le_lem_280 (T : Finset ι) (l : ι) : wittSubspaceDef_564 T l ≤ (1 : ι → ℝ) l := by
  unfold wittSubspaceDef_564; split_ifs <;> norm_num

theorem witt_subspace_eq_lem_980 [Fintype ι] : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [wittSubspaceDef_564]

omit [Fact p.Prime] in
private theorem supp_sum_mem_lem_52 (n : ℕ) (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v => (IsWittSubspaceLePred124 p n T v : ℤ)) a = (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_404 (n : ℕ) (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v => -(IsWittSubspaceLePred124 p n T v : ℤ)) a = -(Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem matrix_linear_mem_lem_2724 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (wittSubspaceDef_172 p dep K n T).F k) :
    Q ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (k * p / (p : ℝ) ^ n) := supp_iff_lem_50.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  rw [supp_sum_mem_lem_52] at h1
  have h2 : ((Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← witt_subspace_eq_lem_3468 hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem matrix_linear_mem_lem_2042 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : ArtinGaloisNs1088 p ι K} {k : ℤ}
    (h : Q ∈ (wittSubspaceDef_78 dep K n T y).F (-k)) :
    mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLePred4 p dep K (wittSubspaceDef_564 T) (k * p / (p : ℝ) ^ n) := supp_iff_lem_72.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  rw [witt_subspace_eq_lem_404, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← witt_subspace_eq_lem_3468 hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem matrix_linear_mem_of_coeff_lem_12 {S : Type} [CommRing S] [Algebra K S] {Φ : WittJetPolynomials.FilteredRingGrading S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : ArtinGaloisNs1088 p (Fin d) S} {g : ℤ} (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 Φ g m (z l))
    (I : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (absDef_436 p I l : ℤ)) :=
  witt_subspace_mem_of_mono_supp_lem Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem sum_eq_lem_542 (g : ℤ) (I : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))) :
    ((g * ∑ l, (absDef_436 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * deg_ne_lem p 1 I := by
  rw [sum_eq_lem_1924]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem witt_subspace_mem_of_coeff_lem_14 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : ArtinGaloisNs1088 p (Fin d) (CoreArithmeticNs16 K dep)} {g : ℤ}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) T) g m (z l)) (I : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (g * deg_ne_lem p 1 I) := by
  rw [← sum_eq_lem_542]
  exact matrix_linear_mem_lem_2724 hn (matrix_linear_mem_of_coeff_lem_12 (Φ := wittSubspaceDef_172 p dep K (m + 1) T) (WittJetPolynomials.mono_mem_lem_14 _)
    (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) hz I c)

theorem witt_subspace_mem_of_coeff_lem_10 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : ArtinGaloisNs1088 p (Fin d) (CoreArithmeticNs16 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K (m + 1) T) g m (z l)) {A : CoreArithmeticNs16 K (primeDef_54 d (m + 1))}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 γ) : ev K _ z A ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (witt_subspace_mem_of_coeff_lem_14 hn hz a _)
  exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (by exact_mod_cast hg)

theorem matrix_linear_mem_lem_834 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : ArtinGaloisNs1088 p ι K} {z : ArtinGaloisNs1088 p (Fin d) (CoreArithmeticNs16 K dep)}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 dep K (m + 1) T y) (-1) m (z l)) {I : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))} (hI : γ < deg_ne_lem p 1 I) :
    ev K _ z (monomial I 1) ∈ submoduleDef_36 dep K y (wittSubspaceDef_564 T) γ := by
  have h := matrix_linear_mem_of_coeff_lem_12 (K := K) (Φ := wittSubspaceDef_78 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittJetPolynomials.mono_mem_lem_14 _ hxy hP)
    (fun c => by
      show mvpoly_poly_eq_lem_4 dep K y (algebraMap K _ c) ∈ (WittJetPolynomials.mvpolyPolyDef_300 K _).F 0
      rw [AlgHom.commutes]
      exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) hz I 1
  rw [neg_mul] at h
  have h' := matrix_linear_mem_lem_2042 hn h
  rw [sum_eq_lem_542, Int.cast_one, one_mul] at h'
  exact matrix_linear_le_lem_1962 hI h'
end point

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940
