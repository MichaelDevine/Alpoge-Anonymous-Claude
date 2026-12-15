import Proofs.WittSubspace.WittSubspaceFieldNsObjectsSuppSumMem
import Proofs.ArtinGalois.WittSubspaceFieldNsWittEqPrime

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

variable {p : ℕ} [Fact p.Prime]
section convex_measure_prop_of_prime_lem
variable {K : Type} [Field K]

theorem witt_subspace_eq_zero_of_supp_lem {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : CombinatoricsGraphNs4 dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : absDef_436 p a l = 0 := by
  rw [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by rw [if_neg (h v core_arithmetic_eq_lem_15176), smul_zero]

theorem witt_subspace_prop_of_inj_supp_lem {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : CombinatoricsGraphNs4 fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (h_step_hyp_13926 : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e)
    (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y)
    (h1 : absDef_436 p a u + absDef_436 p a e = p ^ j)
    (h2 : absDef_436 p a u + ∑ k, absDef_436 p a (y k) = p ^ j) (ω : ι → ℝ) (ArtinGaloisNs2734 h_step_hyp_26136 : ℝ) (h_step_hyp_21588 : ∀ k, ω (y k) = h_step_hyp_26136)
    (hu : ω u ≤ ArtinGaloisNs2734) (he : ω e + h_step_hyp_26136 ≤ ArtinGaloisNs2734) : deg_ne_lem p ω a ≤ ArtinGaloisNs2734 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [sum_eq_lem_1924]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, absDef_436 p a l = 0 := fun l hl => witt_subspace_eq_zero_of_supp_lem fun v core_arithmetic_eq_lem_15176 h_step_hyp_914 => hl (by
    rcases hs v core_arithmetic_eq_lem_15176 with h | h | ⟨k, hk⟩
    · rw [← h_step_hyp_914, h]; exact Finset.mem_insert_self _ _
    · rw [← h_step_hyp_914, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← h_step_hyp_914, ← hk]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨h_step_hyp_13926, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have matrix_linear_eq_zero_lem_1192 : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert matrix_linear_eq_zero_lem_1192, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [h_step_hyp_21588]
  have hsum : (∑ k, (absDef_436 p a (y k) : ℝ)) = absDef_436 p a e := by
    have : ∑ k, absDef_436 p a (y k) = absDef_436 p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, h_step_hyp_26136 * ((absDef_436 p a (y k) : ℝ) * p / (p : ℝ) ^ n) =
      h_step_hyp_26136 * ((absDef_436 p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (absDef_436 p a u : ℝ) + absDef_436 p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_eq_hyp_6708 : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((absDef_436 p a u : ℝ) + absDef_436 p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [h_eq_hyp_6708]
  have hU : (0 : ℝ) ≤ absDef_436 p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ absDef_436 p a e := Nat.cast_nonneg _
  have linear_recurrence_eq_lem_486 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have linear_recurrence_eq_lem_500 := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((absDef_436 p a u : ℝ) * p / (p : ℝ) ^ n) =
      ω u * (absDef_436 p a u : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e2 : ω e * ((absDef_436 p a e : ℝ) * p / (p : ℝ) ^ n) =
      ω e * (absDef_436 p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have matrix_linear_eq_lem_9940 : h_step_hyp_26136 * ((absDef_436 p a e : ℝ) * p / (p : ℝ) ^ n) =
      h_step_hyp_26136 * (absDef_436 p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  rw [e1, e2, matrix_linear_eq_lem_9940]
  nlinarith

theorem witt_subspace_eq_lem_2142 {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ}
    {a : CombinatoricsGraphNs4 fun _ : Fin (N + 1) => m + 1}
    (h0 : absDef_436 p a 0 = m * p ^ j) (hk : absDef_436 p a k.succ = p ^ j)
    (ho : ∀ k', k' ≠ k → absDef_436 p a k'.succ = 0) :
    deg_ne_lem p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [sum_eq_lem_1924, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp)
      (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem sum_eq_lem_272 {n N : ℕ} (ω : Fin N → ℝ) (b : CombinatoricsGraphNs4 fun _ : Fin N => n) :
    deg_ne_lem p ω b = ∑ k, ω k * deg_ne_lem p (wittSubspaceDef_564 {k}) b := by
  rw [sum_eq_lem_1924]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_eq_lem_1924, Finset.sum_eq_single k (fun l _ hl => by simp [wittSubspaceDef_564, hl]) (by simp)]
  simp [wittSubspaceDef_564]

theorem supp_coeff_le_lem_12 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [X, supp_iff_lem_50]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_single, one_smul]

theorem witt_subspace_mem_lem_440 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) : CoreArithmeticNs16 K fun _ : ι => m + 1) ^ k ∈
      IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine witt_subspace_mem_lem_468 (le_of_eq ?_) (abs_mem_lem_232 (supp_coeff_le_lem_12 ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160]
  field_simp
  ring

theorem witt_subspace_mem_lem_296 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_960]
  refine witt_subspace_mem_lem_468 (le_of_eq ?_) (witt_subspace_mem_lem_440 m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end convex_measure_prop_of_prime_lem

section polynomial_rings_prop_of_finrank_lem
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem coeff_lt_of_witt_lem_2 (hL : IsWittPrimeSuppLtPred) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (ω : MatrixLinearNs966 N q d × Fin d → ℝ) (polynomial_rings_lt_lem_158 : ℝ) (wn : Fin N → ℝ) (h0 : ω (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) = polynomial_rings_lt_lem_158)
    (hn : ∀ k b, ω (MatrixLinearNs966.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < coreArithmeticDef_1244 N q t + 1, (wittDef_74 p N q d t i ρ a l).coeff j ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) ω ((Fin.cases polynomial_rings_lt_lem_158 wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)).coeff j =
        X ⟨((MatrixLinearNs966.tensor_liouville_eq_lem ρ, i), j), hj⟩ := by
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [wittDef_74, Fin.cases_zero]
    rw [hc]
    refine witt_subspace_mem_lem_468 (le_of_eq ?_) (supp_coeff_le_lem_12 ω _)
    simp only [val_iff_lem_160, h0]
  · simp only [wittDef_74, Fin.cases_succ]
    refine supp_iff_lem_50.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (MatrixLinearNs370.AlgClosureLoc6 p) _ (coreArithmeticDef_1244 N q t + 1) (Fin (N - 1)) a
        (fun b => (MatrixLinearNs966.n ρ k b, i)) j hj a' ha'
    rw [witt_subspace_eq_of_supp_lem_28 ω (wn k) a' (fun v
        core_arithmetic_eq_lem_15176 => by obtain ⟨b, hb⟩ := hs v core_arithmetic_eq_lem_15176; rw [← hb, hn]), hd]

theorem witt_subspace_prop_of_witt_matrix_lem_6 (hL : IsWittPrimeSuppLtPred) (hR : IsWittPrimeInjNePred)
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (ω : MatrixLinearNs966 N q d × Fin d → ℝ) (ArtinGaloisNs2734 h_step_hyp_26136 : ℝ) (hy : ∀ b j, ω (MatrixLinearNs966.y b j, i) = h_step_hyp_26136)
    (hu : ∀ k b, ω (MatrixLinearNs966.n ρ k b, i) ≤ ArtinGaloisNs2734) (he : ω (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) + h_step_hyp_26136 ≤ ArtinGaloisNs2734) :
    ∀ l : Fin (N + 1), ∀ j < coreArithmeticDef_1244 N q t + 1, (wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ a
        l).coeff j ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) ω ((Fin.cases 0 (fun _ => ArtinGaloisNs2734) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [wittMatrixDef_24, wittDef_56, ArtinGaloisNs1088.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [wittMatrixDef_24, ArtinGaloisNs1088.map, Fin.cases_succ, WittVector.map_coeff]
  refine witt_subspace_mem_of_supp_coeff_lem ω (fun _ => ArtinGaloisNs2734)
    {x | ∃ b, x = ((.inl (ρ, k, b) : MatrixLinearStruct120 N q d), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [witt_subspace_eq_of_witt_matrix_lem_22]
    refine supp_iff_lem_50.2 fun a' ha' => ?_
    have h_step_hyp_13926 : ((MatrixLinearNs966.n ρ k b : MatrixLinearNs966 N q d), i) ≠ (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((MatrixLinearNs966.y b j : MatrixLinearNs966 N q d), i) ≠ (MatrixLinearNs966.n ρ k b, i) ∧
        ((MatrixLinearNs966.y b j : MatrixLinearNs966 N q d), i) ≠ (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((MatrixLinearNs966.y b j : MatrixLinearNs966 N q d), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (MatrixLinearNs370.AlgClosureLoc6 p) _ (coreArithmeticDef_1244 N q t + 1) N (fun j => σ i (B (val_fld_3768 ρ) k j))
      (MatrixLinearNs966.n ρ k b, i) (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) (fun j => (MatrixLinearNs966.y b j, i)) h_step_hyp_13926 hy' hinj j' hj' a' ha'
    exact witt_subspace_prop_of_inj_supp_lem _ _ _ h_step_hyp_13926 hy' hinj hs h1 h2 ω ArtinGaloisNs2734 h_step_hyp_26136 (fun j => hy b j) (hu k b) he
  · refine supp_iff_lem_50.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (MatrixLinearNs370.AlgClosureLoc6 p) _ (coreArithmeticDef_1244 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : MatrixLinearStruct120 N q d), i)) j hj a' ha'
    rw [witt_subspace_eq_of_supp_lem_28 (fun _ => ArtinGaloisNs2734) ArtinGaloisNs2734 a' (fun _ _ => rfl), hd]
  · intro a' ha' v core_arithmetic_eq_lem_15176
    obtain ⟨hs, _⟩ := hL p (MatrixLinearNs370.AlgClosureLoc6 p) _ (coreArithmeticDef_1244 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : MatrixLinearStruct120 N q d), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v core_arithmetic_eq_lem_15176
    exact ⟨b, hb.symm⟩

theorem witt_subspace_mem_of_witt_matrix_lem_12 (hL : IsWittPrimeSuppLtPred) {m N : ℕ}
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P ∈ submoduleAbsDef_16 p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 D) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => m + 1) (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) m N MatrixLinearNs730) P ∈
      submoduleAbsDef_16 p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 D := by
  have h := witt_subspace_mem_of_coeff_lem_8 (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) m N MatrixLinearNs730) (c := 1) (fun l j hj => supp_iff_lem_32.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (MatrixLinearNs370.AlgClosureLoc6 p) (Fin N) (m + 1) (Fin N) (fun j => MatrixLinearNs730 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem witt_subspace_mem_lem_368 (hS : IsPrimeSuppCoeffEqZeroPred) {m N : ℕ}
    {P' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ submoduleAbsDef_16 p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 D) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => m + 1) (primeDef_104 p (MatrixLinearNs370.AlgClosureLoc6 p) m N) P' ∈
      submoduleAbsDef_16 p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((m + 1) * D) :=
  witt_subspace_mem_of_coeff_lem_8 (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1)
      (primeDef_104 p (MatrixLinearNs370.AlgClosureLoc6 p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => supp_iff_lem_32.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (MatrixLinearNs370.AlgClosureLoc6 p) m N k j hj a ha
      rw [witt_subspace_eq_lem_2142 1 k h0 hk ho]
      simp) hP

theorem witt_subspace_mem_lem_532 (hS : IsPrimeSuppCoeffEqZeroPred) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => m + 1} {constantZero : ℝ}
    (hP : P' ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) constantZero) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => m + 1) (primeDef_104 p (MatrixLinearNs370.AlgClosureLoc6 p) m N) P' ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) ω' constantZero :=
  witt_subspace_mem_of_coeff_lem_2 ω' _ (primeDef_104 p (MatrixLinearNs370.AlgClosureLoc6 p) m N) (fun k j hj => supp_iff_lem_50.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (MatrixLinearNs370.AlgClosureLoc6 p) m N k j hj a ha
    exact le_of_eq (witt_subspace_eq_lem_2142 ω' k h0 hk ho)) hP
end polynomial_rings_prop_of_finrank_lem

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem witt_subspace_prop_of_witt_matrix_lem_14 (hL : IsWittPrimeSuppLtPred) (hR : IsWittPrimeInjNePred)
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
    (ω : MatrixLinearNs966 N q d × Fin d → ℝ) (polynomial_rings_lt_lem_158 : ℝ) (wn : Fin N → ℝ) (ArtinGaloisNs2734 h_step_hyp_26136 h_step_hyp_1152 constantZero : ℝ)
    (h0 : ω (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) = polynomial_rings_lt_lem_158) (hn : ∀ k b, ω (MatrixLinearNs966.n ρ k b, i) = wn k)
    (hy : ∀ b j, ω (MatrixLinearNs966.y b j, i) = h_step_hyp_26136)
    (hu : ∀ k, wn k ≤ ArtinGaloisNs2734) (he : polynomial_rings_lt_lem_158 + h_step_hyp_26136 ≤ ArtinGaloisNs2734) (hWr : 0 ≤ ArtinGaloisNs2734)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ l, h_step_hyp_1152 ≤ (Fin.cases polynomial_rings_lt_lem_158 wn : Fin (N + 1) → ℝ) l) (val_fld_2332 : h_step_hyp_1152 ≤ ArtinGaloisNs2734)
    (hQ : wittMatrixDef_36 p N q d t σ B i (val_fld_3768 ρ) P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p)
        (Fin.cases polynomial_rings_lt_lem_158 wn : Fin (N + 1) → ℝ) constantZero) :
    coreArithmeticDef_2824 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ a P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) ω
        (constantZero + (ArtinGaloisNs2734 - h_step_hyp_1152)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := witt_subspace_mem_of_coeff_lem_2 ω _ (wittDef_74 p N q d t i ρ a)
    (coeff_lt_of_witt_lem_2 N q d t hL i ρ a ω polynomial_rings_lt_lem_158 wn h0 hn) (witt_subspace_mem_lem_516 I hQ)
  have hm : (monomial I 1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin (N + 1) => coreArithmeticDef_1244 N q t + 1) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (Fin.cases 0 (fun _ => ArtinGaloisNs2734) : Fin (N + 1) → ℝ)
        (deg_ne_lem p (Fin.cases 0 (fun _ => ArtinGaloisNs2734) : Fin (N + 1) → ℝ) I) :=
    supp_iff_lem_50.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := witt_subspace_mem_of_coeff_lem_2 ω _ (wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ a)
    (witt_subspace_prop_of_witt_matrix_lem_6 N q d t hL hR σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ a ω ArtinGaloisNs2734 h_step_hyp_26136 hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine witt_subspace_mem_lem_468 ?_ (witt_subspace_mem_lem_190 h1 h2)
  have hI0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hlo : h_step_hyp_1152 * deg_ne_lem p 1 I ≤ deg_ne_lem p (Fin.cases polynomial_rings_lt_lem_158 wn : Fin (N + 1) → ℝ) I := by
    rw [← witt_subspace_eq_of_supp_lem_28 (fun _ => h_step_hyp_1152) h_step_hyp_1152 I (fun _ _ => rfl)]
    exact sum_le_lem_1482 artin_galois_exists_of_submodule_matrix_lem I
  have hhi : deg_ne_lem p (Fin.cases 0 (fun _ => ArtinGaloisNs2734) : Fin (N + 1) → ℝ) I ≤ ArtinGaloisNs2734 * deg_ne_lem p 1 I := by
    rw [← witt_subspace_eq_of_supp_lem_28 (fun _ => ArtinGaloisNs2734) ArtinGaloisNs2734 I (fun _ _ => rfl)]
    refine sum_le_lem_1482 (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def wittMatrixDef_14 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) :
    WittSubspaceStruct62 p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
    X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ (p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W) *
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.n' ρ₀, i)) ^ coreArithmeticDef_2268 N q d t *
    coreArithmeticDef_2824 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ a P

theorem witt_subspace_eq_lem_1826 {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem witt_subspace_prop_of_witt_matrix_lem_8 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (ω : MatrixLinearNs966 N q d × Fin d → ℝ)
    (polynomial_rings_lt_lem_158 wn IsCoreArithmeticEqPred2670 : ℝ) (h0 : ∀ ρ, ω (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) = polynomial_rings_lt_lem_158) (hn : ω (MatrixLinearNs966.n' ρ₀, i) = wn)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : coreArithmeticDef_2824 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ a P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) ω IsCoreArithmeticEqPred2670)
    (hsum : ∑ ρ, cn ρ = coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t) :
    wittMatrixDef_14 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ cn W a P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) ω
      (((coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t : ℕ) - cn ρ₀ : ℝ) * polynomial_rings_lt_lem_158 +
        ((p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W : ℕ) :
            ℝ) * (polynomial_rings_lt_lem_158 / (p : ℝ) ^ coreArithmeticDef_1244 N q t) +
        coreArithmeticDef_2268 N q d t * wn + IsCoreArithmeticEqPred2670) := by
  have h1 := sum_prod_mem_lem_50 ω (Finset.univ.erase ρ₀)
    (fun ρ => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)))
    cn (fun ρ => ω (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) (fun ρ _ => witt_subspace_mem_lem_296 (coreArithmeticDef_1244 N q t) ω _)
  have h2 := witt_subspace_mem_lem_440 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t) ω
      (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)
    (p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W)
  have h3 := abs_mem_lem_232 (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d)
      (coreArithmeticDef_1244 N q t) ω (MatrixLinearNs966.n' ρ₀, i)) (coreArithmeticDef_2268 N q d t)
  refine witt_subspace_mem_lem_468 (le_of_eq ?_) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 h1 h2) h3) polynomial_rings_le_of_mvpoly_poly_lem_152)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
      ((coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
        ((coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section h_step_hyp_9472
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem witt_subspace_eq_lem_1456 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι =>
            m + 1) ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_960, Nat.add_sub_cancel]
  try rfl

theorem sum_eq_of_witt_matrix_lem_2 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.IsSuppAbsLePred, i)) -
            (∑ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i))) ^
              coreArithmeticDef_430 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                  (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
        (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) := by
  have h := artin_galois_eq_lem_9094 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inr (.inl 0))) i
      (witt_subspace_le_lem_570 N q d t u)
  simpa [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem witt_subspace_eq_of_witt_matrix_lem_2 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.n' ρ, i)) -
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) *
              IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
        (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) := by
  have h := artin_galois_eq_lem_9094 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inl ρ)) i
      (witt_subspace_le_lem_570 N q d t u)
  simpa [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, map_sub, map_mul, rename_X, map_X] using h
end h_step_hyp_9472

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
