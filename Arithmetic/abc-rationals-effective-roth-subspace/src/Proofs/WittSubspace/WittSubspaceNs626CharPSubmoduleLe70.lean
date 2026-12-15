import Proofs.WittSubspace.WittSubspaceNs626WittSubmoduleWitt
import Proofs.MatrixLinear.CoreArithmeticNs1146MvpolyPolyMem
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem submodule_le_lem_70 : Monotone (wittSubmoduleWittDef_2 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => supp_iff_lem_50.2 fun d hd => (supp_iff_lem_50.1 hQ d hd).trans hab

variable (p n x) in
theorem supp_coeff_mem_lem_12 (c : K) : algebraMap K S c ∈ wittSubmoduleWittDef_2 p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, supp_iff_lem_50.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [deg_ne_lem]

variable (p K n x) in
theorem witt_subspace_mem_lem_490 : (1 : S) ∈ wittSubmoduleWittDef_2 p K n x 0 := by
  simpa using supp_coeff_mem_lem_12 p n x (1 : K)

theorem witt_subspace_mem_lem_228 {a b : ℝ} {y z : S} (hy : y ∈ wittSubmoduleWittDef_2 p K n x a)
    (hz : z ∈ wittSubmoduleWittDef_2 p K n x b) : y * z ∈ wittSubmoduleWittDef_2 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, witt_subspace_mem_lem_190 hQ hR, by simp⟩

theorem witt_subspace_eq_of_witt_abs_lem {a : ℝ} {y : S} (hy : y ∈ wittSubmoduleWittDef_2 p K n x a) (e : ℕ) :
    y ^ e ∈ wittSubmoduleWittDef_2 p K n x (e * a) := by
  induction e with
  | zero => simpa using witt_subspace_mem_lem_490 p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact witt_subspace_mem_lem_228 ih hy

theorem witt_subspace_mem_lem_254 (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ wittSubmoduleWittDef_2 p K n x k) :
    (m : S) * y ∈ wittSubmoduleWittDef_2 p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem witt_subspace_mem_of_mvpoly_poly_lem_66 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ wittSubmoduleWittDef_2 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ wittSubmoduleWittDef_2 p K n x k :=
  ExplicitBounds.CoreArithmeticNs1146.mvpoly_poly_mem_lem_286 _ (submodule_le_lem_70 p K n x) (witt_subspace_mem_lem_490 p K n x)
    (fun _ _ _ _ => witt_subspace_mem_lem_228) u g hg P k hP

variable (p K) in
theorem supp_coeff_le_lem_12 (v : ConvexMeasureNs106 fun _ : η => n) :
    (MvPolynomial.X v : CoreArithmeticNs16 K fun _ : η => n) ∈ IsSubmoduleAbsLePred p (fun _ : η => n) K 1 (val_iff_lem_160 p v) :=
  supp_iff_lem_50.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, deg_ne_lem, Finsupp.weight_single]

variable (K x) in
theorem witt_subspace_prop_of_witt_mvpoly_lem_86 (v : ConvexMeasureNs106 fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ wittSubmoduleWittDef_2 p K n x (val_iff_lem_160 p v) :=
  ⟨MvPolynomial.X v, supp_coeff_le_lem_12 p K v, by simp [ev]⟩

variable (K n x) in
theorem witt_eq_lem_114 (l : η) : WittSubspaceCharPNs p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact witt_subspace_prop_of_witt_mvpoly_lem_86 K x ⟨(l, j), hj⟩

variable (K n x) in
theorem witt_eq_lem_200 (m : ℤ) : WittSubspaceCharPNs p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact supp_coeff_mem_lem_12 p n x _

variable (p K n x) in
private def wittSubspaceDef_602 : WittJetPolynomials.FilteredRingGrading S where
  F z := (wittSubmoduleWittDef_2 p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using witt_subspace_mem_lem_490 p K n x
  mul ha hb := by simpa [add_div] using witt_subspace_mem_lem_228 ha hb

private theorem witt_subspace_iff_of_witt_lem {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    WittSubspaceCharPNs p K n x c a ↔ WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_602 p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem WittSubspaceCharPNs.core_arithmetic_le_lem_112 {c : ℝ} {a : WittVector p S}
    (h : 0 < n → WittSubspaceCharPNs p K n x c a) : WittSubspaceCharPNs p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem WittSubspaceCharPNs.add {c : ℕ} {a b : WittVector p S} (ha : WittSubspaceCharPNs p K n x c a)
    (hb : WittSubspaceCharPNs p K n x c b) : WittSubspaceCharPNs p K n x c (a + b) :=
  .core_arithmetic_le_lem_112 fun hn => (witt_subspace_iff_of_witt_lem hn).2
    (((witt_subspace_iff_of_witt_lem hn).1 ha).add ((witt_subspace_iff_of_witt_lem hn).1 hb))

theorem WittSubspaceCharPNs.mvpoly_poly_eq_lem_14 {c : ℕ} {a : WittVector p S} (ha : WittSubspaceCharPNs p K n x c a) :
    WittSubspaceCharPNs p K n x c (-a) :=
  .core_arithmetic_le_lem_112 fun hn => (witt_subspace_iff_of_witt_lem hn).2 ((witt_subspace_iff_of_witt_lem hn).1 ha).mvpoly_poly_eq_lem_14

theorem WittSubspaceCharPNs.mul {c c' : ℕ} {a b : WittVector p S} (ha : WittSubspaceCharPNs p K n x c a)
    (hb : WittSubspaceCharPNs p K n x c' b) : WittSubspaceCharPNs p K n x (c + c' : ℕ) (a * b) :=
  .core_arithmetic_le_lem_112 fun hn => (witt_subspace_iff_of_witt_lem hn).2
    ((((witt_subspace_iff_of_witt_lem hn).1 ha).mul ((witt_subspace_iff_of_witt_lem hn).1 hb)).core_arithmetic_eq_lem_216 (by push_cast; rfl))

theorem witt_subspace_le_of_witt_lem_8 {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, WittSubspaceCharPNs p K n x c (y l)) (k : ℝ) :
    wittSubmoduleWittDef_2 p K n y k ≤ wittSubmoduleWittDef_2 p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine witt_subspace_mem_of_mvpoly_poly_lem_66 (fun v : ConvexMeasureNs106 fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * val_iff_lem_160 p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, val_iff_lem_160] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : η' => n => (c : ℝ) * val_iff_lem_160 p v) d =
        c * deg_ne_lem p 1 d := by
      simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ d hd) c.cast_nonneg

end CharP

theorem witt_subspace_eq_lem_476 : IsWittPrimeMonoMemPred2 := fun p _ K _ _ n _ _ _ _ x =>
  ⟨submodule_le_lem_70 p K n x, witt_subspace_mem_lem_490 p K n x, fun _ _ _ _ => witt_subspace_mem_lem_228,
    witt_eq_lem_114 K n x, witt_eq_lem_200 K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.mvpoly_poly_eq_lem_14⟩,
    fun _ _ _ _ => WittSubspaceCharPNs.mul, fun _ _ _ k hy => witt_subspace_le_of_witt_lem_8 hy k⟩

end ExplicitBounds.WittSubspaceNs626
