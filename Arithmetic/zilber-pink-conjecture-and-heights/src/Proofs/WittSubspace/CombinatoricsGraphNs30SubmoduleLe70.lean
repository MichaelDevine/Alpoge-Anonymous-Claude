module
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section witt_subspace_eq_of_mvpoly_poly_lem_350
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem submodule_le_lem_70 : Monotone (wittSubmoduleWittDef_2 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => supp_iff_lem_50.2 fun d hd => (supp_iff_lem_50.1 hQ d hd).trans hab

theorem supp_coeff_mem_lem_12 (c : K) : algebraMap K S c ∈ wittSubmoduleWittDef_2 p K n x 0 := by
  classical
  refine ⟨C c, supp_iff_lem_50.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [deg_ne_lem]
    · exact absurd rfl hd
  · simp

theorem witt_subspace_mem_lem_490 : (1 : S) ∈ wittSubmoduleWittDef_2 p K n x 0 := by
  simpa using supp_coeff_mem_lem_12 p K n x 1

theorem witt_subspace_mem_lem_228 {a b : ℝ} {y z : S} (hy : y ∈ wittSubmoduleWittDef_2 p K n x a) (hz : z ∈ wittSubmoduleWittDef_2 p K n x b) :
    y * z ∈ wittSubmoduleWittDef_2 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, witt_subspace_mem_lem_190 hQ hR, by simp⟩

theorem witt_subspace_eq_of_witt_abs_lem {a : ℝ} {y : S} (hy : y ∈ wittSubmoduleWittDef_2 p K n x a) (e : ℕ) :
    y ^ e ∈ wittSubmoduleWittDef_2 p K n x (e * a) := by
  induction e with
  | zero => simpa using witt_subspace_mem_lem_490 p K n x
  | succ e ih =>
    have h := witt_subspace_mem_lem_228 p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem witt_subspace_mem_of_mvpoly_poly_lem_66 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ wittSubmoduleWittDef_2 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ wittSubmoduleWittDef_2 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (submodule_le_lem_70 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ wittSubmoduleWittDef_2 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using witt_subspace_mem_lem_490 p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact witt_subspace_mem_lem_228 p K n x (witt_subspace_eq_of_witt_abs_lem p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem supp_coeff_le_lem_12 (v : ConvexMeasureNs106 fun _ : η => n) : (X v : CoreArithmeticNs16 K fun _ : η => n) ∈ IsSubmoduleAbsLePred p (fun _ : η => n) K 1 (val_iff_lem_160 p v) :=
  supp_iff_lem_50.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [deg_ne_lem, Finsupp.weight_single]

theorem witt_eq_lem_216 (l : η) : ArtinGaloisNs544 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, supp_coeff_le_lem_12 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem witt_prop_lem_40 (m : ℤ) : ArtinGaloisNs544 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact supp_coeff_mem_lem_12 p K n x _

def IsWittSubmoduleCoeffIffPred : WittJetPolynomials.FilteredRingGrading S where
  F z := (wittSubmoduleWittDef_2 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using witt_subspace_mem_lem_490 p K n x
  mul := fun ha hb => by
    have h := witt_subspace_mem_lem_228 p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem witt_subspace_iff_of_witt_lem_2 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    ArtinGaloisNs544 p K n x c a ↔ WittJetPolynomials.LinearRecurrenceNs54 (IsWittSubmoduleCoeffIffPred p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end witt_subspace_eq_of_mvpoly_poly_lem_350

theorem abs_eq_lem_1488 : IsWittPrimeMonoMemPred := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨submodule_le_lem_70 p K n x, witt_subspace_mem_lem_490 p K n x, fun a b y z => witt_subspace_mem_lem_228 p K n x,
    witt_eq_lem_216 p K n x, witt_prop_lem_40 p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (witt_subspace_iff_of_witt_lem_2 p K n x hn).1 ha
      have hb' := (witt_subspace_iff_of_witt_lem_2 p K n x hn).1 hb
      exact ⟨(witt_subspace_iff_of_witt_lem_2 p K n x hn).2 (ha'.add hb'), (witt_subspace_iff_of_witt_lem_2 p K n x hn).2 ha'.mvpoly_poly_eq_lem_14⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (witt_subspace_iff_of_witt_lem_2 p K n x hn).1 ha
      have hb' := (witt_subspace_iff_of_witt_lem_2 p K n x hn).1 hb
      exact (witt_subspace_iff_of_witt_lem_2 p K n x hn).2 ((ha'.mul hb').core_arithmetic_eq_lem_216 (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine witt_subspace_mem_of_mvpoly_poly_lem_66 p K n x (fun v : ConvexMeasureNs106 fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * val_iff_lem_160 p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : η' => n => (c : ℝ) * val_iff_lem_160 p v) d = c * deg_ne_lem p 1 d := by
        rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ d hd) (Nat.cast_nonneg c)

end Arithmetic2.V.CombinatoricsGraphNs30
