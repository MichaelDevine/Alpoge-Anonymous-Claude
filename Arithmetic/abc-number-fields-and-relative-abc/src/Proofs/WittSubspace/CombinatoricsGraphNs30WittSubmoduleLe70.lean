import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWittPart2
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
import Mathlib

section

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

theorem witt_subspace_mem_lem_228 {a b : ℝ} {y z : S} (hy : y ∈ wittSubmoduleWittDef_2 p K n x a)
    (hz : z ∈ wittSubmoduleWittDef_2 p K n x b) :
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
theorem supp_coeff_le_lem_12 (v : ConvexMeasureNs106 fun _ : η => n) :
    (X v : CoreArithmeticNs16 K fun _ : η => n) ∈ IsSubmoduleAbsLePred p (fun _ : η => n) K 1 (val_iff_lem_160 p v) :=
  supp_iff_lem_50.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [deg_ne_lem, Finsupp.weight_single]

theorem witt_eq_lem_216 (l : η) : ArtinGaloisNs544 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, supp_coeff_le_lem_12 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem witt_prop_lem_40 (m : ℤ) : ArtinGaloisNs544 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
      zero_div]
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
    witt_eq_lem_216 p K n x, witt_prop_lem_40 p K n x, fun c a b ha hb => ?_,
        fun c c' a b ha hb => ?_,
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
    · have hw : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : η' => n => (c : ℝ) * val_iff_lem_160 p v) d =
          c * deg_ne_lem p 1 d := by
        rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ d hd) (Nat.cast_nonneg c)

end Arithmetic2.V.CombinatoricsGraphNs30

end

end

section

namespace Arithmetic2.V.CombinatoricsGraphNs30
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_lt_lem_2 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem witt_coeff_eq_lem_74 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem witt_eq_lem_196 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius),
          Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem witt_coeff_eq_lem_120 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

def polynomialRingsDef_204 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def submodule_le_lem_30 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem witt_coeff_lt_lem (a : WittVector p S) (j : ℕ) : polynomialRingsDef_204 a j + submodule_le_lem_30 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [polynomialRingsDef_204, submodule_le_lem_30, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [polynomialRingsDef_204, submodule_le_lem_30, WittVector.coeff_mk]; split_ifs <;> simp

theorem witt_eq_lem_14 (a : WittVector p S) (j : ℕ) :
    submodule_le_lem_30 a j = (⇑WittVector.verschiebung)^[j] ((submodule_le_lem_30 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [submodule_le_lem_30, WittVector.coeff_mk, hi]

theorem witt_coeff_lt_of_prime_lem (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      polynomialRingsDef_204 y j + (⇑WittVector.verschiebung)^[j] ((submodule_le_lem_30 y j).shift j + e) := by
    rw [iterate_map_add, ← witt_eq_lem_14, ← add_assoc, witt_coeff_lt_lem]
  rw [hsum, WittVector.coeff_add_of_disjoint, witt_coeff_eq_lem_74,
      WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [polynomialRingsDef_204, submodule_le_lem_30, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (witt_lt_lem_2 _ hi)
    · exact Or.inl (by simp [polynomialRingsDef_204, WittVector.coeff_mk, hi])

theorem coeff_eq_of_witt_poly_lem (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero,
                     WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero,
                       WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero,
                      WittVector.mul_coeff_zero, hp]

theorem deriv_coeff_eq_of_witt_lem [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (polynomialRingsDef_204 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have prop_fld_1244 : (submodule_le_lem_30 θ j).coeff 0 = 0 := by simp [submodule_le_lem_30, WittVector.coeff_mk, hj]
  have hd : ((submodule_le_lem_30 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, submodule_le_lem_30, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (polynomialRingsDef_204 θ j) (submodule_le_lem_30 θ j)
  have key : g.eval θ = g.eval (polynomialRingsDef_204 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (polynomialRingsDef_204 θ j) + k * submodule_le_lem_30 θ j) *
        (submodule_le_lem_30 θ j).shift j) := by
    rw [← witt_eq_lem_196, ← witt_eq_lem_14]
    conv_lhs => rw [← witt_coeff_lt_lem θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (polynomialRingsDef_204 θ j) + k * submodule_le_lem_30 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, prop_fld_1244, mul_zero, add_zero]
    exact coeff_eq_of_witt_poly_lem _ (by simp [polynomialRingsDef_204, WittVector.coeff_mk, hj])
  rw [key, witt_coeff_lt_of_prime_lem, WittVector.mul_coeff_zero,
      witt_coeff_eq_lem_120, hd, hw]

end Witt

def polynomial_rings_eq_lem_3634 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * polynomial_rings_eq_lem_3634 G c j

theorem mono_le_lem_98 (G c : ℕ) : Monotone (polynomial_rings_eq_lem_3634 G c) :=
  monotone_nat_of_le_succ fun j => by
    show polynomial_rings_eq_lem_3634 G c j ≤ 2 * c + (G + 1) * polynomial_rings_eq_lem_3634 G c j
    nlinarith [Nat.zero_le (polynomial_rings_eq_lem_3634 G c j), Nat.zero_le G]

end Arithmetic2.V.CombinatoricsGraphNs30

end

section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open Polynomial

variable {S : Type} [CommRing S]

theorem prod_mem_lem_218 {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j)))
      (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring

theorem prod_mem_lem_164 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring

theorem combinatorics_graph_prop_of_nat_deg_sum_lem (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1),
        (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring

theorem coeff_prod_eq_lem_8 {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S)
    (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have h_prod_eq_hyp_8 : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [h_prod_eq_hyp_8] at hη
  have h_prod_ne_zero_hyp_6 : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have mvpoly_poly_tot_deg_le_lem_206 : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have artin_galois_eq_lem_6348 : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, mvpoly_poly_tot_deg_le_lem_206, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have core_arithmetic_eq_of_matrix_lem_356 : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, prod_mem_lem_164, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, artin_galois_eq_lem_6348, core_arithmetic_eq_of_matrix_lem_356⟩
  apply mul_left_cancel₀ h_prod_ne_zero_hyp_6
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη

theorem combinatorics_graph_eq_lem_28 : MatrixLinearNs46 := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => prod_mem_lem_218 Θ ϑ u i
  exact ⟨h1, fun j hj => coeff_prod_eq_lem_8 Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => combinatorics_graph_prop_of_nat_deg_sum_lem a M ha ϑ (Θ i) (ε i) η (h1 i)⟩

end Arithmetic2.V.CombinatoricsGraphNs30

end

end
