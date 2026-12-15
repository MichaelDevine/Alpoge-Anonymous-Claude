module
public import Proofs.WittSubspace.WittSubspaceNs42MatrixLinearNs166
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
public import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.WittSubspaceNs828
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

theorem witt_subspace_exists_of_mvpoly_poly_lem_10 {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R] [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm

theorem witt_subspace_le_of_submodule_lem_16 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem witt_subspace_le_lem_214 (a : CombinatoricsGraphNs4 fun _ : ι => n) : 0 ≤ deg_ne_lem p 1 a :=
  witt_subspace_le_lem_98 (fun _ => zero_le_one) a

theorem witt_subspace_eq_lem_2238 (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring

theorem witt_subspace_le_lem_1172 (hn : 0 < n) {m : CombinatoricsGraphNs4 fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * deg_ne_lem p 1 m := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 core_arithmetic_eq_lem_15176)
  have hs : deg_ne_lem p 1 (Finsupp.single v 1 : CombinatoricsGraphNs4 fun _ : ι => n) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [deg_ne_lem, Finsupp.weight_single, val_iff_lem_160]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, witt_subspace_le_lem_1044, hs, mul_add, witt_subspace_eq_lem_2238 hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * deg_ne_lem p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (witt_subspace_le_lem_214 _)
  linarith

theorem witt_subspace_le_lem_882 [CharP K p] (hn : 0 < n) (Z : CoreArithmeticNs16 K fun _ : ι => n) {J : CombinatoricsGraphNs4 fun _ : ι => n}
    (matrix_eq_zero_lem_168 : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ deg_ne_lem p 1 J := by
  rw [coeff_eq_lem_280, map_pow] at h
  obtain ⟨m, rfl⟩ := witt_subspace_exists_of_mvpoly_poly_lem_10 (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact matrix_eq_zero_lem_168 (smul_zero _)
  have e : deg_ne_lem p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * deg_ne_lem p 1 m := by
    rw [deg_ne_lem, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact witt_subspace_le_lem_1172 hn hm

theorem submodule_le_lem_158 {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem tot_deg_mem_of_witt_mvpoly_lem_2 {σ : Type} (φ : WittVector p K →+* CoreArithmeticNs16 K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 0) (x : σ → CoreArithmeticNs16 K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hx i) (s i)) ih
  refine submodule_le_lem_158 ?_ (witt_subspace_mem_lem_190 (hφ (F.coeff s)) (mvpoly_poly_tot_deg_le_lem_206 s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

theorem coeff_mem_of_witt_mvpoly_lem_10 [CharP K p] (hn : 0 < n) (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine supp_iff_lem_50.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) = (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 from rfl,
      WittSubspaceNs882.witt_coeff_eq_lem_34 (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [deg_ne_lem, Finsupp.weight_single]
    simp [val_iff_lem_160, WittSubspaceNs882.wittSubspaceDef_22]
  have hφ : ∀ a, (WittVector.constantCoeff.comp (WittVector.map (algebraMap K (CoreArithmeticNs16 K fun _ : ι => n)))) a ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 0 := fun a => by
    refine supp_iff_lem_50.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (CoreArithmeticNs16 K fun _ : ι => n), WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [deg_ne_lem]
    · exact absurd rfl hm
  have hF' := tot_deg_mem_of_witt_mvpoly_lem_2 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine submodule_le_lem_158 ?_ (abs_mem_lem_232 hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, witt_subspace_eq_lem_2238 hn 0, pow_zero, mul_one]
  exact_mod_cast hF

variable [Fintype ι] [DecidableEq ι]

theorem matrix_linear_mem_of_submodule_lem_122 {N : Submodule K (CoreArithmeticNs16 K fun _ : ι => n)} {x y : CoreArithmeticNs16 K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ) (hy : y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact witt_subspace_le_of_submodule_lem_16 le_rfl (Submodule.mul_le.2 fun a ha b hb => witt_subspace_mem_lem_190 ha hb) h

theorem submodule_mem_lem_10 {s t x : CoreArithmeticNs16 K fun _ : ι => n} {M : Submodule K (CoreArithmeticNs16 K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h

theorem submodule_mem_lem_228 {y : CoreArithmeticNs16 K fun _ : ι => n} {γ : ℝ} (hy : y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : CoreArithmeticNs16 K fun _ : ι => n)} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : CoreArithmeticNs16 K fun _ : ι => n)) hy
  rwa [one_mul] at h

theorem submodule_le_lem_120 {s t : CoreArithmeticNs16 K fun _ : ι => n} {γ δ : ℝ} (ht : t ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact witt_subspace_le_of_submodule_lem_16 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    witt_subspace_mem_lem_190 ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)

variable {g : CoreArithmeticNs16 K fun _ : ι => n} {c : ℕ}

theorem submodule_le_lem_118 (hg : g ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : CombinatoricsGraphNs4 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ deg_ne_lem p 1 J) :
    ∀ (N k : ℕ) (I : CombinatoricsGraphNs4 fun _ : ι => n), k ≤ N → deg_ne_lem p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : CoreArithmeticNs16 K fun _ : ι => n) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 0 := by simpa using abs_mem_lem_232 hg 0
    exact submodule_mem_lem_228 (submodule_le_lem_158 (sub_le_self _ (witt_subspace_le_lem_214 I)) (witt_subspace_mem_lem_516 I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', sum_mem_lem_210]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 I = deg_ne_lem p 1 q.1 + deg_ne_lem p 1 q.2 := by rw [← hq, witt_subspace_le_lem_1044]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, witt_subspace_eq_lem_1384, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := submodule_mem_lem_10     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine submodule_mem_lem_228         (submodule_le_lem_158 ?_ (witt_subspace_mem_lem_190 hg (witt_subspace_mem_lem_516 I (abs_mem_lem_232 hg N))))
        have := witt_subspace_le_lem_214        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := witt_subspace_le_lem_214 (p := p) q.2
        have schemes_curves_mem_lem_272 : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : deg_ne_lem p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub schemes_curves_mem_lem_272, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := matrix_linear_mem_of_submodule_lem_122 h4 (witt_subspace_mem_lem_516 q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - deg_ne_lem p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub schemes_curves_mem_lem_272, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact witt_subspace_le_of_submodule_lem_16 le_rfl (submodule_le_lem_158 hle) h5

theorem submodule_mem_lem_412 (hg : g ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : CombinatoricsGraphNs4 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ deg_ne_lem p 1 J) (a e : ℕ) (b : ℝ)
    {A : CoreArithmeticNs16 K fun _ : ι => n} (hA : A ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 b) (I : CombinatoricsGraphNs4 fun _ : ι => n)
    (hI : deg_ne_lem p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (witt_subspace_le_lem_214 I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [sum_mem_lem_210]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 I = deg_ne_lem p 1 q.1 + deg_ne_lem p 1 q.2 := by rw [← hq, witt_subspace_le_lem_1044]
  have h0 := witt_subspace_le_lem_214 (p := p) q.2
  have polynomial_rings_eq_lem_774 : deg_ne_lem p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := submodule_le_lem_118 hg hD (a + (k + 1)) k q.1 (by omega) polynomial_rings_eq_lem_774
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := matrix_linear_mem_of_submodule_lem_122 (submodule_le_lem_120 hg h1) (witt_subspace_mem_lem_516 q.2 hA)
  refine witt_subspace_le_of_submodule_lem_16 le_rfl (submodule_le_lem_158 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]

theorem submodule_abs_exists_lem_18 (hg : g ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : CombinatoricsGraphNs4 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ deg_ne_lem p 1 J) (A : CoreArithmeticNs16 K fun _ : ι => n) :
    ∀ (e : ℕ) (I : CombinatoricsGraphNs4 fun _ : ι => n), deg_ne_lem p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 I ∧ x = D p K I' (g * A)} *
        IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact witt_subspace_le_lem_214 (p := p) I))
  | succ e ih =>
    intro I hI
    have key := sum_mem_lem_210 (p := p) I g A
    have hmem : ((0 : CombinatoricsGraphNs4 fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [witt_subspace_eq_lem_1384, Module.End.one_apply] at key
    have h_prod_mem_hyp_4 := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, h_prod_mem_hyp_4, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩)) (submodule_le_lem_158 ?_ (abs_mem_lem_232 hg e))
      push_cast
      nlinarith
    · obtain ⟨coeff_ne_zero_of_val_lem, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 I = deg_ne_lem p 1 q.1 + deg_ne_lem p 1 q.2 := by rw [← hq, witt_subspace_le_lem_1044]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply coeff_ne_zero_of_val_lem
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine witt_subspace_le_of_submodule_lem_16 le_rfl (submodule_le_lem_158 ?_)
          (matrix_linear_mem_of_submodule_lem_122 (witt_subspace_le_of_submodule_lem_16 h5 le_rfl h4) (witt_subspace_mem_lem_516 q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]

end
end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.WittSubspaceNs828

open Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.WittSubspaceNs828 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 in
theorem Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.prime_prop_lem_20 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.WittMvpolyPolyStruct20 p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 c := coeff_mem_of_witt_mvpoly_lem_10 hn F hF
  have hD : ∀ J : CombinatoricsGraphNs4 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ deg_ne_lem p 1 J :=
    fun J matrix_eq_zero_lem_168 h => witt_subspace_le_lem_882 hn _ matrix_eq_zero_lem_168 h
  refine ⟨?_, fun a b hA => submodule_mem_lem_412 hg hD a e b hA I hI⟩
  have h := submodule_abs_exists_lem_18 hg hD A e I hI
  rwa [← Nat.cast_mul] at h
