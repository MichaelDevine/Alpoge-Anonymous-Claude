import Proofs.PolynomialRings.OverWittSubspaceGen
import Proofs.ArtinGalois.ConstantTuplePrimeCoeffLt

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32 ConstantTuple.Place ConstantTuple.MatrixLinearNs1690
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section IsCombinatoricsGraphIffPred16
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittSubspaceNs46 p}

variable (p dep N y) in
private def IsSubmoduleIffPred26 (w : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)) : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) :=
  (submoduleAbsDef_22 p dep N y w).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype

private theorem witt_subspace_iff_lem_118 {w : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep} :
    Q ∈ IsSubmoduleIffPred26 p dep N y w ↔ IsMvpolyPolyPrimeExistsPred58 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem witt_subspace_eq_lem_1668 (w w' : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)) :
    IsSubmoduleIffPred26 p dep N y (w ⊓ w') = IsSubmoduleIffPred26 p dep N y w ⊔ IsSubmoduleIffPred26 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem witt_subspace_mem_lem_14 {w : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)} {l : List (PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V))}
    {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep} (h : Q ∈ IsSubmoduleIffPred26 p dep N y w) (hl : ∀ x ∈ l, Q ∈ IsSubmoduleIffPred26 p dep N y x) :
    Q ∈ IsSubmoduleIffPred26 p dep N y (.coreArithmeticDef_30 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := witt_subspace_iff_lem_118.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := witt_subspace_iff_lem_118.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact witt_subspace_iff_lem_118.2 ⟨h1, h2, h3⟩

private theorem witt_subspace_mem_lem_62 {v : V} {T : Finset L} {θ : ℝ} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep}
    (h : Q ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) (hQ : Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (y v) (wittSubspaceDef_564 T) (θ * N)) :
    Q ∈ IsSubmoduleIffPred26 p dep N y (.atom (.t v T θ)) :=
  witt_subspace_iff_lem_118.2 ⟨h, hQ⟩
end IsCombinatoricsGraphIffPred16

private theorem coeff_eq_of_prime_lem_4 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : ArtinGaloisNs1088 p L (MatrixLinearNs370.AlgClosureLoc6 p)) (l : L)
    (h : 0 < dep l) : mvpoly_poly_eq_lem_4 dep (MatrixLinearNs370.AlgClosureLoc6 p) y (X (IsPrimeCoeffLtPred l h)) = C ((y l).coeff 0) + X (IsPrimeCoeffLtPred l h) := by
  rw [mvpoly_poly_eq_lem_4, ev, aeval_X]
  show ((ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) y + threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) : ArtinGaloisNs1088 p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_eq_lem_426 l h]
  rfl

private theorem coeff_eq_of_witt_prime_lem_10 {p : ℕ} [Fact p.Prime] {w : WittSubspaceNs46 p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem witt_subspace_exists_lem_94 [PolynomialRingsNs10] : MatrixLinearNs348 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A complex_analytic_eq_lem_248 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < absDef_140 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < absDef_140 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have combinatoricsGraphDef_120 : IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p (m + 1) (IsPolynomialRingsExistsPred102 p _ _ (X (pl i))) = X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m := by
    rw [IsPolynomialRingsExistsPred102, aeval_X, map_pow, coeff_eq_lem_426 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [combinatoricsGraphDef_120]
  have matrix_linear_eq_lem_1834 := fun ω j => matrix_linear_mem_lem_1114 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := ω) hm0 rfl j
  have h_eq_zero_hyp_74 := fun ω j => matrix_linear_mem_lem_1114 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_eq_zero_hyp_74
  have h_step_hyp_9896 : (X (IsPrimeCoeffLtPred _ h0) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) ∈ IsSubmoduleAbsLePred p _ _ 1 k := by
    have := WittSubspaceNs372.matrix_linear_mem_lem_370 (h_eq_zero_hyp_74 1 1)
    rw [pow_one] at this
    exact matrix_linear_le_lem_748 (by simpa using hk) this
  have h_step_hyp_14952 : (X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) ∈ IsSubmoduleAbsLePred p _ _ 1 k := by
    have := WittSubspaceNs372.matrix_linear_mem_lem_370 (matrix_linear_eq_lem_1834 1 1)
    rw [pow_one] at this
    exact matrix_linear_le_lem_748 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (matrixLinearDef_164 ι (m + 1) s k + 1), mvpoly_poly_eq_lem_4 (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p)
      (mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m - X (IsPrimeCoeffLtPred _ h0)) ∈ IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1 := fun g => by
    have primeDef_66 : mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : WittSubspaceNs46 p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have mvpolyPolyIdealDef_200 : mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : WittSubspaceNs46 p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : WittSubspaceNs46 p) = ((g (pl i) : ℕ) : WittSubspaceNs46 p) := map_natCast _ _
    rw [map_sub, map_pow, coeff_eq_of_prime_lem_4, coeff_eq_of_prime_lem_4, primeDef_66, mvpolyPolyIdealDef_200, add_pow_char_pow, ← map_pow, coeff_eq_of_witt_prime_lem_10 hw,
      add_sub_add_left_eq_sub]
    have h1 := WittSubspaceNs372.matrix_linear_lt_lem_114 (matrix_linear_eq_lem_1834 (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1)
    have h2 := WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, wittSubspaceDef_564, ite_eq_left (by simp [IsAbsLePred118])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have sumDef_200 : mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) = U at h_step_hyp_14952 iU ⊢
  generalize (X (IsPrimeCoeffLtPred _ h0) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) = π at h_eq_zero_hyp_74 h_step_hyp_9896 iU ⊢
  refine witt_subspace_iff_lem_118.1 ?_
  have combinatoricsGraphDef_120 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [witt_subspace_eq_lem_1668, combinatoricsGraphDef_120, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_hyp_9772 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_prod_mem_hyp_44 : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_258 p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    WittSubspaceNs372.witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_9896 j) (abs_mem_lem_232 (Submodule.sub_mem _ h_step_hyp_14952 h_step_hyp_9896) _)) hA) (by
      rw [Nat.cast_sub h_le_hyp_9772]
      linarith)
  by_cases hj' : (gg + artinGaloisDef_1422 k s) * N < j
  · refine Submodule.mem_sup_right (witt_subspace_mem_lem_62 h_prod_mem_hyp_44 ?_)
    rw [sumDef_200, witt_subspace_le_lem_392, mul_assoc]
    refine WittSubspaceNs372.witt_subspace_mem_lem_300 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _)
      (WittSubspaceNs372.matrix_linear_le_lem_1962 (WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 _ j)) ?_) _
    rwa [wittSubspaceDef_564, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have measurableDef_6 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ IsSubmoduleIffPred26 p _ N (mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (IsAbsLePred118 κ i) (2 * artinGaloisDef_1422 k s))) := fun g =>
      witt_subspace_mem_lem_62 h_prod_mem_hyp_44 (artin_galois_mem_lem_384 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _) (iU g) (by
        rw [Nat.cast_sub h_le_hyp_9772]
        linarith) _ _)
    refine Submodule.mem_sup_left (witt_subspace_mem_lem_14 (measurableDef_6 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact measurableDef_6 _

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
