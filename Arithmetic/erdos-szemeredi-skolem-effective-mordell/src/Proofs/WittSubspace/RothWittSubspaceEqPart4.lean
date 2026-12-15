module
public import Proofs.WittSubspace.RothWittPrime20
public import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_subspace_eq_of_witt_prime_lem_4 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (CoreArithmeticNs16 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    idealWittPrimeDef p K dep n f t = idealWittPrimeDef p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold idealWittPrimeDef
  rw [he]

private theorem witt_subspace_le_of_witt_prime_lem_2 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    (f : WittVector p (CoreArithmeticNs16 K dep)) {t t' : ℝ} (h : t ≤ t') : idealWittPrimeDef p K dep n f t' ≤ idealWittPrimeDef p K dep n f t := by
  unfold idealWittPrimeDef
  exact Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ =>
    supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha)))

theorem witt_subspace_eq_of_mvpoly_poly_lem_74 {p : ℕ} [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) :
    mvpolyPolyPrimeDef_8 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f) =
      IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename Fin.castSucc f) := by
  have he : (mvpolyPolyPrimeDef_8 p n).comp (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)).comp (rename Fin.castSucc) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hn : 0 < n
    · simp only [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, rename_X, threeSiteGhzOrWittVar, WittVector.coeff_mk, wittPrimeDef_20, dif_pos hn, map_pow, mvpolyPolyPrimeDef_8]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    · simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, WittVector.coeff_mk, wittPrimeDef_20, hn]
  exact DFunLike.congr_fun he f

theorem witt_subspace_mem_of_prime_lem_36 {p : ℕ} [Fact p.Prime] {n : ℕ} {ω : Fin 3 → ℝ} {γ : ℝ} {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)}
    (h : P ∈ IsSubmoduleAbsLePred p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun i => ω (Fin.castSucc i)) γ) :
    mvpolyPolyPrimeDef_8 p n P ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ := by
  exact WittSubspaceNs372.witt_subspace_mem_lem_462 (φ := Fin.castSucc) (fun _ => rfl) h

theorem witt_subspace_mem_of_prime_lem_26 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : IsPolynomialRingsExistsPred102 p dep K (X l) ∈ submoduleAbsDef_16 p dep K ω (ω l) := by
  have core_arithmetic_eq_lem_15176 : 0 < dep l := hl
  have hb : IsPolynomialRingsExistsPred102 p dep K (X l) = X (⟨(l, 0), core_arithmetic_eq_lem_15176⟩ : ConvexMeasureNs106 dep) ^ p ^ (dep l - 1) := by
    rw [IsPolynomialRingsExistsPred102, aeval_X]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos core_arithmetic_eq_lem_15176]
    rfl
  have hX := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := K) (ω := ω) (⟨(l, 0), core_arithmetic_eq_lem_15176⟩ : ConvexMeasureNs106 dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX

theorem matrix_linear_mem_of_mvpoly_poly_lem_12 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : IsPolynomialRingsExistsPred102 p dep K f ∈ IsSubmoduleAbsLePred p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'

theorem artin_galois_le_of_prime_lem_20 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
  unfold submoduleAbsDef_20
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans ?_)
  exact_mod_cast h

theorem matrix_linear_mem_of_submodule_lem_122 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (CoreArithmeticNs16 K dep)} {a b : ℝ} {N c : CoreArithmeticNs16 K dep} (hN : N ∈ M * IsSubmoduleAbsLePred p dep K 1 a) (hc : c ∈ IsSubmoduleAbsLePred p dep K 1 b) :
    N * c ∈ M * IsSubmoduleAbsLePred p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * IsSubmoduleAbsLePred p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (witt_subspace_mem_lem_190 hy hc)
  · rw [add_mul]
    exact add_mem hx hy

end Arithmetic2.Roth
