import Proofs.ArtinGalois.WittSubspaceFieldNsWittMatrix28
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs.MatrixLinearDegreesNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem matrix_linear_mem_lem_974 {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_394 {x y : ℝ} (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y :=
  fun _ hQ => matrix_linear_mem_lem_974 hQ h

theorem witt_subspace_mem_lem_580 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

theorem supp_coeff_sum_mem_lem_50 {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω x := by
  rw [← mul_one (C c : CoreArithmeticNs16 K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (matrix_linear_mem_lem_974 witt_subspace_mem_lem_580 hx)

theorem witt_subspace_le_lem_880 (x y : ℝ) : IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y ≤ IsSubmoduleAbsLePred p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => witt_subspace_mem_lem_190 ha hb

theorem witt_subspace_mem_of_submodule_lem_22 {M M' N N' : Submodule K (CoreArithmeticNs16 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem witt_subspace_mem_of_submodule_lem_30 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω y) :
        P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_le_lem_880 x y) h1

theorem witt_subspace_mem_of_submodule_lem_4 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ M * IsSubmoduleAbsLePred p dep K ω y) :
        P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact witt_subspace_mem_of_submodule_lem_30 M hQ hP

theorem witt_subspace_mem_of_submodule_lem_28 (A B : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ A * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ B * IsSubmoduleAbsLePred p dep K ω y) :
        P * Q ∈ (A * B) * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * IsSubmoduleAbsLePred p dep K ω x * (B * IsSubmoduleAbsLePred p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_le_lem_880 x y) h1

theorem matrix_linear_mem_of_submodule_lem_132 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x)
    (h : x ≤ y) : P ∈ M * IsSubmoduleAbsLePred p dep K ω y :=
  witt_subspace_mem_of_submodule_lem_22 le_rfl (witt_subspace_mem_lem_394 h) hP

theorem matrix_linear_mem_of_submodule_lem_104 (M : Submodule K (CoreArithmeticNs16 K dep)) {x : ℝ} (hx : 0 ≤ x) {P : CoreArithmeticNs16 K dep}
    (hP : P ∈ M) :
    P ∈ M * IsSubmoduleAbsLePred p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (matrix_linear_mem_lem_974 (witt_subspace_mem_lem_580 (p := p) (ω := ω)) hx)

theorem sum_prod_mem_lem_224 {α : Type} (S : Finset α) (f : α → CoreArithmeticNs16 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (c i)) : ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem card_prod_le_of_submodule_lem {α : Type} [DecidableEq α] (M : Submodule K (CoreArithmeticNs16 K dep))
    (A : α → Submodule K (CoreArithmeticNs16 K dep))
    (y : α → CoreArithmeticNs16 K dep) {a b c e β : ℝ} (h_le_hyp_2972 : e + a ≤ β) (h_le_hyp_1730 : b ≤ β) (h_le_hyp_13660 : c ≤ β)
    (hA : ∀ i, A i ≤ IsSubmoduleAbsLePred p dep K ω e)
    (hy : ∀ i, y i ∈ A i * IsSubmoduleAbsLePred p dep K ω a ⊔ M * IsSubmoduleAbsLePred p dep K ω b) (hc : ∀ i, y i ∈ IsSubmoduleAbsLePred p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ IsSubmoduleAbsLePred p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * IsSubmoduleAbsLePred p dep K ω (S.card * a) ⊔ M * IsSubmoduleAbsLePred p dep K ω
        (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact witt_subspace_mem_lem_580
    · have h1 : (1 : CoreArithmeticNs16 K dep) ∈ (1 : Submodule K (CoreArithmeticNs16 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (witt_subspace_mem_lem_580 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨h_step_hyp_39254, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
        matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 (hA j hx) (h_step_hyp_39254 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, core_arithmetic_le_lem_5742, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, h_step_hyp_19990⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_hyp_1960 : x1 ∈ IsSubmoduleAbsLePred p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v core_arithmetic_eq_lem_15176 => witt_subspace_mem_lem_190 (h_step_hyp_39254 hu) core_arithmetic_eq_lem_15176) hx1
    have e1 : y j * (x1 + core_arithmetic_le_lem_5742) = core_arithmetic_le_lem_1694 * x1 + y2 * x1 + y j * core_arithmetic_le_lem_5742 := by rw [← h_step_hyp_19990]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
        (Submodule.mem_sup_right ?_)
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_28 _ _ hy1 hx1) (by push_cast; linarith)
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_30 M hy2 h_mem_hyp_1960)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2972 hn])
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_4 M (hc j) hx2) (by push_cast; nlinarith)

theorem sum_prod_mem_of_mvpoly_poly_lem_10 {α : Type} [DecidableEq α] (M : Submodule K (CoreArithmeticNs16 K dep)) (x y : α → CoreArithmeticNs16 K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * IsSubmoduleAbsLePred p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ IsSubmoduleAbsLePred p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ IsSubmoduleAbsLePred p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * IsSubmoduleAbsLePred p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have h_mem_hyp_3684 : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi))
        (fun i hi => hx i (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_4 M (hx j h_mem_hyp_3684) ih') (by linarith)
    · exact matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_30 M (hxy j h_mem_hyp_3684)
        (sum_prod_mem_lem_224 S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem matrix_linear_mem_of_mvpoly_poly_lem_128 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : CoreArithmeticNs16 K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * IsSubmoduleAbsLePred p dep K ω b) (hx : x ∈ IsSubmoduleAbsLePred p dep K ω c) (hy : y ∈ IsSubmoduleAbsLePred p dep K ω c)
    (n : ℕ) :
    x ^ n - y ^ n ∈ M * IsSubmoduleAbsLePred p dep K ω (b + n * c) := by
  have key := sum_prod_mem_of_mvpoly_poly_lem_10 M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => matrix_linear_mem_of_submodule_lem_132 M hxy (by linarith)) (fun _ _ => hx)
        (fun _ _ => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section forms
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem matrix_linear_mem_of_ideal_lem_70 (M : Submodule K (CoreArithmeticNs16 K dep)) (x y : Fin 2 → CoreArithmeticNs16 K dep) {b c : ℝ}
    (hc : 0 ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * IsSubmoduleAbsLePred p dep K ω b) (hx : ∀ j, x j ∈ IsSubmoduleAbsLePred p dep K ω c)
    (hy : ∀ j, y j ∈ IsSubmoduleAbsLePred p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : h.totalDegree ≤ δ) :
    aeval x h - aeval y h ∈ M * IsSubmoduleAbsLePred p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := sum_prod_mem_of_mvpoly_poly_lem_10 M (fun j => x j ^ s j) (fun j => y j ^ s j) b
      (fun j => (s j : ℝ) * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => matrix_linear_mem_of_mvpoly_poly_lem_128 M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => abs_mem_lem_232 (hx j) (s j))
    (fun j _ => abs_mem_lem_232 (hy j) (s j))
  refine matrix_linear_mem_of_submodule_lem_132 M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {S : Type} [CommRing S] [Algebra K S]
    {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v j) h =
        g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def mvpolyPolyMvpolyDef_28 (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem matrix_linear_eq_of_mvpoly_poly_lem_72 {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2) K)
    (v : Fin 2 → S) :
    aeval v (mvpolyPolyMvpolyDef_28 j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [mvpolyPolyMvpolyDef_28, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_24 (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) :
    mvpolyPolyMvpolyDef_28 j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [matrix_linear_eq_of_mvpoly_poly_lem_72, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K)
            j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem matrix_linear_prop_of_mvpoly_poly_lem_208 (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) :
    (mvpolyPolyMvpolyDef_28 j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [mvpolyPolyMvpolyDef_28, aeval_def]
  exact this

end forms

section card_eq_lem_300
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem witt_subspace_mem_lem_518 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    IsPolynomialRingsExistsPred102 p (fun _ : κ => n + 1) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : κ => n + 1) K 1 1 := by
  simpa using WittSubspaceNs372.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem matrix_linear_mem_lem_530 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (l : κ)
    (e : ℕ) : IsPolynomialRingsExistsPred102 p (fun _ : κ => n + 1) K (X l) ^ e ∈ IsSubmoduleAbsLePred p (fun _ : κ => n + 1) K 1 e := by
  simpa using abs_mem_lem_232 (witt_subspace_mem_lem_518 (p := p) (K := K) n l) e

theorem matrix_linear_mem_of_witt_lem_2 (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1} {γ : ℝ} (hP : P ∈ submoduleAbsDef_16 p _ _ 1 γ) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
  have hz : ∀ j, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (coreArithmeticDef_1244 N q t + 1) Finset.univ) 1 (coreArithmeticDef_1244 N q t) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a j) := by
    intro j
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun b _ => ?_
    have h1 : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (coreArithmeticDef_1244 N q t + 1) Finset.univ) 0 (coreArithmeticDef_1244 N q t)
        (WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
          fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittSubspaceNs372.mono_mem_lem_4 _
    have h2 := witt_subspace_mem_lem_172 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p)
      (dep := fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (n := coreArithmeticDef_1244 N q t + 1) Finset.univ
      (MatrixLinearNs966.y b j, i) (coreArithmeticDef_1244 N q t)
    exact (h1.mul h2).core_arithmetic_eq_lem_216 (by simp)
  simpa using WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hz (WittSubspaceNs372.matrix_linear_mem_lem_370 hP)

theorem matrix_linear_mem_of_witt_lem_6 (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1} {γ : ℝ} (hP : P ∈ submoduleAbsDef_16 p _ _ 1 γ) :
    wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i a P ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (coreArithmeticDef_2268 N q d t + γ) :=
  witt_subspace_mem_lem_190 (matrix_linear_mem_lem_530 (coreArithmeticDef_1244 N q t) _ _) (matrix_linear_mem_of_witt_lem_2 i a hP)

end card_eq_lem_300

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem matrix_linear_prop_of_witt_matrix_lem_2 (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {CoreArithmeticNs3580 : ℝ} (hDs : 0 ≤ CoreArithmeticNs3580)
    (schemes_curves_mem_lem_272 : (d : ℝ) * artinGaloisDef_1394 N q d t ≤ polynomialRingsDef_92 N q d t u)
    (core_arithmetic_eq_lem_1694 : (d : ℝ) * (coreArithmeticDef_2268 N q d t + artinGaloisDef_1394 N q d t) ≤ polynomialRingsDef_92 N q d t u)
    (x r : Fin d → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
    (hr1 : ∀ i, r i ∈ IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t))
    (norm_le_lem_480 : ∀ i, r i ∈ IsSubmoduleAbsLePred p _ _ (fun x => absSumDef_10 N q d t c h' x.1) (IsAbsLePred74 N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
        {IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.val_exists_lem, i)) ^ coreArithmeticDef_2268 N q d t} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t))
    (hxg : ∀ i, x i ∈ IsSubmoduleAbsLePred p _ _ 1 (coreArithmeticDef_2268 N q d t + CoreArithmeticNs3580)) :
    ∏ i, x i ∈ (submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u) (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h') (absDef_64 N q d t u) 1 ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) *
        IsSubmoduleAbsLePred p _ _ 1 (d * (coreArithmeticDef_2268 N q d t + CoreArithmeticNs3580 + artinGaloisDef_1394 N q d t)) := by
  classical
  have val_fld_2864 : (0 : ℝ) ≤ coreArithmeticDef_2268 N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ artinGaloisDef_1394 N q d t := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.val_exists_lem, i)) ^ coreArithmeticDef_2268 N q d t} ≤
        IsSubmoduleAbsLePred p _ _ 1 (coreArithmeticDef_2268 N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact matrix_linear_mem_lem_530 (coreArithmeticDef_1244 N q t) _ (coreArithmeticDef_2268 N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.val_exists_lem, i)) ^ coreArithmeticDef_2268 N q d t} *
        IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t : ℝ) ⊔ (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
                (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) * IsSubmoduleAbsLePred p _ _ 1
                (artinGaloisDef_1394 N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (card_prod_le_of_submodule_lem (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
      (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) _ r (a := (artinGaloisDef_1394 N q d t : ℝ))
          (b := (artinGaloisDef_1394 N q d t : ℝ)) (c := (artinGaloisDef_1394 N q d t : ℝ)) (e := (coreArithmeticDef_2268 N q d t : ℝ))
              (β := (coreArithmeticDef_2268 N q d t : ℝ) + (artinGaloisDef_1394 N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have IsConvexMeasureExistsPred82 : ∏ i, r i ∈ submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
      (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h') (absDef_64 N q d t u) 1 := by
    simp only [submoduleWittMvpolyDef_4, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact matrix_linear_mem_lem_974 (sum_prod_mem_lem_224 _ _ (fun _ => (artinGaloisDef_1394 N q d t : ℝ)) fun i _ => hr1 i)
          (by simpa using schemes_curves_mem_lem_272)
    · refine matrix_linear_mem_lem_974 (sum_prod_mem_lem_224 _ _ (fun _ => IsAbsLePred74 N q d t u h' 0 / d) fun i _ => norm_le_lem_480 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (witt_subspace_mem_lem_394 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_15176))
        (Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (witt_subspace_mem_lem_394 core_arithmetic_eq_lem_1694 core_arithmetic_eq_lem_15176))) key
  have hdiff := sum_prod_mem_of_mvpoly_poly_lem_10 (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
      (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) x r 0
          (fun _ => (coreArithmeticDef_2268 N q d t : ℝ) + CoreArithmeticNs3580 + (artinGaloisDef_1394 N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => matrix_linear_mem_of_submodule_lem_132 _ (hxr i) (by linarith))
        (fun i _ => matrix_linear_mem_lem_974 (hxg i) (by linarith))
    (fun i _ => matrix_linear_mem_lem_974 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact matrix_linear_mem_of_submodule_lem_104 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Submodule.mem_sup_left IsConvexMeasureExistsPred82)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_298 {CoreArithmeticNs812 : Type} (V : Submodule K (CoreArithmeticNs16 K dep)) (adm : CoreArithmeticNs812 → Prop)
    (ψ : Fin d → CoreArithmeticNs16 K dep)
    (x : Fin d → CoreArithmeticNs812 → CoreArithmeticNs16 K dep) (CoreArithmeticNs3170 : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → CoreArithmeticNs16 K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → CoreArithmeticNs812, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * IsSubmoduleAbsLePred p dep K 1 δ₀)
    (coeff_ne_zero_of_val_lem : ∃ c, adm c) (h_step_hyp_27254 : ∀ i (PolynomialRingsNs1822 : Submodule K (CoreArithmeticNs16 K dep)), (∀ c, adm c → x i c ∈ PolynomialRingsNs1822) →
      ∃ h ∈ CoreArithmeticNs3170 i, form i h ∈ PolynomialRingsNs1822 * IsSubmoduleAbsLePred p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ CoreArithmeticNs3170 i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * IsSubmoduleAbsLePred p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ CoreArithmeticNs3170 i) ∧
      ∀ ch : Fin d → CoreArithmeticNs812, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * IsSubmoduleAbsLePred p dep K 1
            (δ₀ + s.card * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → CoreArithmeticNs812) → Fin d → CoreArithmeticNs16 K dep :=
          fun ch i => if i ∈ s then form i (h i) else x i (ch i)
      let coef : (Fin d → CoreArithmeticNs812) → CoreArithmeticNs16 K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → CoreArithmeticNs812) (z : CoreArithmeticNs16 K dep) (g : Fin d → CoreArithmeticNs16 K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi h_ne_zero_hyp_298
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h_ne_zero_hyp_298]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let PolynomialRingsNs1822 : Submodule K (CoreArithmeticNs16 K dep) := ⨅ (ch : Fin d → CoreArithmeticNs812) (_ : ∀ i, adm (ch i)),
        (V * IsSubmoduleAbsLePred p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ PolynomialRingsNs1822 := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i
            (Function.update ch j c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨core_arithmetic_lt_lem_364, h_mem_hyp_4124, hjm⟩ := h_step_hyp_27254 j PolynomialRingsNs1822 hNN
      refine ⟨Function.update h j core_arithmetic_lt_lem_364, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using h_mem_hyp_4124
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j core_arithmetic_lt_lem_364) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : PolynomialRingsNs1822 * IsSubmoduleAbsLePred p dep K 1 b ≤
            (V * IsSubmoduleAbsLePred p dep K 1 (δ₀ + (insert j s).card * b)).comap
                (LinearMap.mulLeft K (coef ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine matrix_linear_mem_of_submodule_lem_132 _ (witt_subspace_mem_of_submodule_lem_30 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := coeff_ne_zero_of_val_lem
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 (x : Fin 2 → CoreArithmeticNs16 K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ IsSubmoduleAbsLePred p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
        aeval x h ∈ IsSubmoduleAbsLePred p dep K ω (δ * c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (matrix_linear_mem_lem_974 (sum_prod_mem_lem_224 _ _ (fun j => (s j : ℝ) * c)
    fun j _ => abs_mem_lem_232 (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem matrix_linear_mem_lem_1508 [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (j : Fin N) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j) ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1
            ((N - 1 : ℕ) : ℝ) := by
  have e : IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K
          (X (y b (IsMatrixLinearLtPred40 j i)))).det := by
    simp only [mvpolyPolyMatrixDef_100, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : CoreArithmeticNs16 K fun _ : ι => m + 1) ∈ IsSubmoduleAbsLePred p _ K 1 0 := by
    simpa using abs_mem_lem_232 (neg_mem (witt_subspace_mem_lem_580 (p := p) (ω := (1 : ι → ℝ))
        (dep := fun _ : ι => m + 1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) =>
      IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X (y b (IsMatrixLinearLtPred40 j i)))).det ∈
      IsSubmoduleAbsLePred p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := sum_prod_mem_lem_224 (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X (y b (IsMatrixLinearLtPred40 j i)))) (s i) i) (fun _ => 1)
      (fun i _ => witt_subspace_mem_lem_518 (p := p) (K := K) m _)
    simpa using this
  simpa using witt_subspace_mem_lem_190 h1 h2

end pair

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs.MatrixLinearDegreesNs
