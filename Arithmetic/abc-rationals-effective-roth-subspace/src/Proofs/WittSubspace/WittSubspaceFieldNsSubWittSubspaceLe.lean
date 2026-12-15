import Proofs.WittSubspace.WittSubspaceFieldNsWitt22
import Proofs.ArtinGalois.WittSubspaceFieldNsWittEqPrime
import Proofs.WittSubspace.WittSubspaceFieldNsPointsWittEq194
import Proofs.WittSubspace.WittSubspaceNs696DegreesSuppSumMem
import Proofs.MatrixLinear.WittSubspaceFieldNsMatrixLinearLePart2

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem witt_subspace_le_of_prime_lem_4 {a b : ℝ} (h : a ≤ b) : IsSubmoduleAbsLePred p dep K 1 a ≤ IsSubmoduleAbsLePred p dep K 1 b :=
  fun _ hQ => supp_iff_lem_50.2 fun c hc => (supp_iff_lem_50.1 hQ c hc).trans h

private theorem submodule_le_lem_140 (a b : ℝ) : IsSubmoduleAbsLePred p dep K 1 a * IsSubmoduleAbsLePred p dep K 1 b ≤
    IsSubmoduleAbsLePred p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => witt_subspace_mem_lem_190 hx hy

private theorem submodule_le_lem_194 (v : CoreArithmeticNs16 K dep) (J : Submodule K (CoreArithmeticNs16 K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * IsSubmoduleAbsLePred p dep K 1 D ⊔ J * IsSubmoduleAbsLePred p dep K 1 D ≤
      Submodule.span K {v} * IsSubmoduleAbsLePred p dep K 1 D' ⊔ J * IsSubmoduleAbsLePred p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p h)) (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p h))

private theorem witt_subspace_eq_lem_88 (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X (coeffDef_42 m l) ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem witt_subspace_mem_lem_518 (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  rw [witt_subspace_eq_lem_88, X_pow_eq_monomial, supp_iff_lem_50]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), artin_galois_eq_of_prime_lem_40]
end sub

section num
private theorem witt_subspace_le_lem_908 (N q d t : ℕ) :
    (prod_eq_lem_196 N q t + 1) * (coreArithmeticDef_1994 N q d t + 1) + (coreArithmeticDef_166 N q t + 1) * coreArithmeticDef_2268 N q d
             t * (1 + coreArithmeticDef_166 N q t * coreArithmeticDef_1526 N q t) +
      coreArithmeticDef_2268 N q d t ≤ artinGaloisDef_1394 N q d t := by
  unfold artinGaloisDef_1394
  have hr : prod_eq_lem_196 N q t + 1 ≤ coreArithmeticDef_2268 N q d t := by
    unfold coreArithmeticDef_2268
    nlinarith [Nat.zero_le ((4 * coreArithmeticDef_1244 N q t + 3) * (coreArithmeticDef_1244 N q t + 1) * (prod_eq_lem_196 N q t + 1)),
        Nat.zero_le (coreArithmeticDef_1244 N q t)]
  set T := coreArithmeticDef_2268 N q d t
  set core_arithmetic_eq_lem_10620 := coreArithmeticDef_1994 N q d t
  set subsetLogPrice := coreArithmeticDef_1526 N q t
  set x := coreArithmeticDef_166 N q t
  set e := coreArithmeticDef_430 N q d t
  set B := T * (e + 1) + core_arithmetic_eq_lem_10620 + subsetLogPrice + x + 4 with hB
  have h_step_hyp_44922 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : subsetLogPrice + 1 ≤ B := by omega
  have h_step_hyp_38314 : core_arithmetic_eq_lem_10620 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have val_fld_5392 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (prod_eq_lem_196 N q t + 1) * (core_arithmetic_eq_lem_10620 + 1) ≤ B ^ 3 * (core_arithmetic_eq_lem_10620 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_step_hyp_44922).trans val_fld_5392)
  have h2 : (x + 1) * T * (1 + x * subsetLogPrice) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * subsetLogPrice ≤ (x + 1) * (subsetLogPrice + 1) := by nlinarith
    have e2 : T * ((x + 1) * (subsetLogPrice + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_step_hyp_44922 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * subsetLogPrice) ≤ (x + 1) * (T * ((x + 1) * (subsetLogPrice + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_step_hyp_44922.trans val_fld_5392
  calc (prod_eq_lem_196 N q t + 1) * (core_arithmetic_eq_lem_10620 + 1) + (x + 1) * T * (1 + x * subsetLogPrice) + T
      ≤ B ^ 3 * (core_arithmetic_eq_lem_10620 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (core_arithmetic_eq_lem_10620 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h_step_hyp_38314
    _ = B ^ 4 := by ring

private theorem witt_subspace_le_lem_970 (N q d t u : ℕ) : coreArithmeticDef_1994 N q d t ≤ polynomialRingsDef_92 N q d t u := by
  unfold polynomialRingsDef_92
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem witt_subspace_le_lem_1200 (N q d t u : ℕ) : 1 ≤ polynomialRingsDef_92 N q d t u := by
  unfold polynomialRingsDef_92
  exact Nat.one_le_pow _ _ (by omega)

end num


def primeDef_28 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1 :=
  ∏ k, IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.u g k, i)) ^ coreArithmeticDef_2922 N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem witt_subspace_mem_of_prod_lem :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.val_exists_lem, i)) -
            IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.IsSuppAbsLePred, i)) *
              ∏ g, primeDef_28 p N q d t i g ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
        (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) := by
  have h := artin_galois_eq_lem_9094 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inr (.inl 1))) i
      (witt_subspace_le_lem_1200 N q d t u)
  convert h using 1
  simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, mvpolyPolyProdDef_20, primeDef_28, map_sub, map_mul, map_prod, map_pow]

private theorem sum_prod_mem_lem_232 :
    (∑ g : Fin q, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.A g, i)) * ∏ g' ∈ Finset.univ.erase g, primeDef_28 p N q d t i g') -
        C ((M : MatrixLinearNs370.AlgClosureLoc6 p) ^ coreArithmeticDef_1526 N q t) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
        (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) := by
  have h := artin_galois_eq_lem_9094 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (witt_subspace_le_lem_1200 N q d t u)
  convert h using 1
  simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, mvpolyPolyProdDef_20, primeDef_28, mvpolyPolyMatrixDef_38, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem submodule_mem_lem_94 (J : Submodule K (CoreArithmeticNs16 K dep)) {φ' ψ' V : CoreArithmeticNs16 K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ IsSubmoduleAbsLePred p dep K 1 1) (hψ : ψ' ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : CoreArithmeticNs16 K dep}
    (IsConvexMeasureExistsPred82 : Z ∈ Submodule.span K {V ^ T} * IsSubmoduleAbsLePred p dep K 1 D ⊔ J * IsSubmoduleAbsLePred p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * IsSubmoduleAbsLePred p dep K 1 (D + T * (1 + S)) ⊔
      J * IsSubmoduleAbsLePred p dep K 1 (D + T * (1 + S)) := by
  have val_fld_2864 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h_step_hyp_6410 : ψ' ^ T ∈ IsSubmoduleAbsLePred p dep K 1 T := by simpa using abs_mem_lem_232 hψ T
  have h_eq_hyp_9550 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ IsSubmoduleAbsLePred p dep K 1
      (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := witt_subspace_mem_lem_190 (abs_mem_lem_232 hφ j) (abs_mem_lem_232 (witt_subspace_mem_lem_190 hψ hV) (T - 1 - j))
    refine witt_subspace_le_of_prime_lem_4 p ?_ h1
    have h_step_hyp_26426 : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * IsSubmoduleAbsLePred p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel h_eq_hyp_9550
  have h_mem_hyp_2074 : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * IsSubmoduleAbsLePred p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * IsSubmoduleAbsLePred p dep K 1 D ⊔ J * IsSubmoduleAbsLePred p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * IsSubmoduleAbsLePred p dep K 1 (D + T * (1 + S)) ⊔ J * IsSubmoduleAbsLePred p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * IsSubmoduleAbsLePred p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * IsSubmoduleAbsLePred p dep K 1 (T * (1 + S))) * IsSubmoduleAbsLePred p dep K 1 D :=
            mul_le_mul' h_mem_hyp_2074 le_rfl
        _ = Submodule.span K {φ' ^ T} * IsSubmoduleAbsLePred p dep K 1 D ⊔
              J * (IsSubmoduleAbsLePred p dep K 1 (T * (1 + S)) * IsSubmoduleAbsLePred p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (submodule_le_lem_140 p _ _).trans (witt_subspace_le_of_prime_lem_4 p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * IsSubmoduleAbsLePred p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * IsSubmoduleAbsLePred p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * IsSubmoduleAbsLePred p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (submodule_le_lem_140 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h_step_hyp_6410
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) IsConvexMeasureExistsPred82)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)

private theorem witt_subspace_eq_of_witt_lem_58 (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_18 p N q d t σ B M i g a) Q =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
          (fun k => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t * wittDef_8 p N q d t M i g a k)
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N (wittMatrixWittDef_2 p N q d σ B i g))
            Q) := by
  rw [wittMatrixDef_18]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← witt_eq_lem_238]

private theorem sum_prod_mem_lem_224 {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1}
    (h : ∀ x, f x ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 c) :
    ∏ x ∈ s, f x ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (abs_mem_lem_232 (witt_subspace_mem_lem_518 p (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t)
        (MatrixLinearNs966.IsSuppAbsLePred, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact witt_subspace_mem_lem_190 (h g) ih

private theorem witt_subspace_mem_lem_450 (i : Fin d) (g : Fin q) :
    primeDef_28 p N q d t i g ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (coreArithmeticDef_1526 N q t) := by
  refine witt_subspace_le_of_prime_lem_4 p ?_ (sum_prod_mem_lem_224 p N q d t i _ fun k => abs_mem_lem_232 (witt_subspace_mem_lem_518 p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold coreArithmeticDef_1526; ring)

private theorem witt_subspace_prop_of_witt_det_lem (artin_galois_eq_lem_7100 : LinIndepMatrixDetStruct2) (h_finite_hyp_38 : IsWittMatrixDetNeZeroPred10) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (γ : ℝ) (hP : P ∈ submoduleAbsDef_16 p _ _ 1 γ)
    (h_le_hyp_8336 : 0 ≤ γ) (hγ : γ ≤ polynomialRingsDef_92 N q d t u)
    (h_step_hyp_30152 : ∀ f j, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N
        (wittMatrixWittDef_2 p N q d σ B i f)) P ∈
      IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 {j}) (kappa9 N q t * coreArithmeticDef_2268 N q d t + 1)) (g : Fin q) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P ∈
      Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {primeDef_28 p N q d t i g ^ coreArithmeticDef_2268 N q d t} * IsSubmoduleAbsLePred p _ _ 1
          ((prod_eq_lem_196 N q t + 1) * (γ + 1)) ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) * IsSubmoduleAbsLePred p _ _ 1
              ((prod_eq_lem_196 N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  have hr0 : (0 : ℝ) ≤ (prod_eq_lem_196 N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (prod_eq_lem_196 N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_18 p N q d t σ B M i g a + wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun j => witt_eq_of_matrix_lem_12 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ hM diff_det_eq_of_matrix_lem_6
        i g a j) P
  have hsplit := witt_subspace_prop_of_witt_coeff_lem_14 (k := polynomialRingsDef_92 N q d t u) P hP hγ hr0
    (wittMatrixDef_18 p N q d t σ B M i g a) (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a)
    (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) (wittMatrixDef_2 p N q d t σ B M i g a)
    (fun j l hl => coeff_mem_of_witt_matrix_lem_2 p N q d t σ B M i g a j hl)
    (fun j l hl => coeff_mem_of_witt_matrix_lem p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_18 p N q d t σ B M i g a +
    wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) P)
        (∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p _ (MatrixLinearNs370.AlgClosureLoc6 p) P).support with deg_ne_lem p 1 I < 1,
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_18 p N q d t σ B M i g a) (D p (MatrixLinearNs370.AlgClosureLoc6 p) I P) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : deg_ne_lem p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have h_le_hyp_10594 : coreArithmeticDef_1244 N q t ≤ prod_eq_lem_196 N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have h_step_hyp_24324 := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
      (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using coeff_mem_of_witt_matrix_lem_20 p N (wittMatrixWittDef_2 p N q d σ B i g) k hl)
    (supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 (witt_subspace_mem_lem_86 I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', h_step_hyp_60360, hQ'⟩ := artin_galois_eq_lem_7100 p (MatrixLinearNs370.AlgClosureLoc6 p) _ N _ _ (kappa9 N q t * coreArithmeticDef_2268 N q d t)
      (fun k => (MatrixLinearNs966.u g k, i)) _ _ _ h_le_hyp_10594
    (fun k l hl => coeff_mem_of_witt_lem_12 p N q d t M i g a k hl) h_step_hyp_24324 fun k => by
      simpa using h_finite_hyp_38 p (MatrixLinearNs370.AlgClosureLoc6 p) N _ _ P _ 1
        (det_coeff_ne_zero_of_witt_matrix_lem (p := p) (N := N) (q := q) (d := d) σ B diff_det_eq_of_matrix_lem_6 i g)
            (h_step_hyp_30152 g) I hI1.le k
  have hbase : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_18 p N q d t σ B M i g a) (D p (MatrixLinearNs370.AlgClosureLoc6 p) I P) =
      primeDef_28 p N q d t i g ^ coreArithmeticDef_2268 N q d t * Q' := by
    rw [witt_subspace_eq_of_witt_lem_58, hQ', primeDef_28, ← Finset.prod_pow]
    simp only [← pow_mul, coreArithmeticDef_2922, mul_assoc]
  have h_step_hyp_43844 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) (monomial I 1) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (prod_eq_lem_196 N q t + 1) := by
    have h_step_hyp_18768 : (monomial I (1 : MatrixLinearNs370.AlgClosureLoc6 p)) ∈ IsSubmoduleAbsLePred p (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
        (MatrixLinearNs370.AlgClosureLoc6 p) 1
        (deg_ne_lem p 1 I) := supp_iff_lem_50.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) hr0
      (fun j l hl => coeff_mem_of_witt_matrix_lem_14 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j hl) h_step_hyp_18768
    exact witt_subspace_le_of_prime_lem_4 p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact witt_subspace_le_of_prime_lem_4 p (by nlinarith) (witt_subspace_mem_lem_190 h_step_hyp_60360 h_step_hyp_43844)
end frame


section top

theorem witt_subspace_eq_lem_3492 : IsWittMatrixDetNeZeroPred20 := by
  intro artin_galois_eq_lem_7100 h_finite_hyp_38 N q d t u hN hd p _ hkp R _ σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ hM diff_det_eq_of_matrix_lem_6 i a P γ hP hγ h_step_hyp_30152
  classical
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, wittDef_66, map_zero, mul_zero]
    exact zero_mem _
  have h_le_hyp_8336 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← supp_iff_lem_32.1 hP b (mem_support_iff.2 hb)]
    exact witt_subspace_le_lem_98 (fun _ => zero_le_one) b
  have h_le_hyp_5806 : γ ≤ polynomialRingsDef_92 N q d t u := hγ.trans (by exact_mod_cast witt_subspace_le_lem_970 N q d t u)
  have hr0 : (0 : ℝ) ≤ (prod_eq_lem_196 N q t : ℝ) := Nat.cast_nonneg _
  set J := submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
    (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) with matrix_eq_zero_lem_168
  set D : ℝ := ((prod_eq_lem_196 N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P ∈ IsSubmoduleAbsLePred p _
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 D := by
    have h_abs_le_hyp_186 : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 hP b hb).le
    have h := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
      (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_of_witt_lem_10 p N q d t i a j hl) h_abs_le_hyp_186
    refine witt_subspace_le_of_prime_lem_4 p ?_ h
    nlinarith
  have hc : ((M : MatrixLinearNs370.AlgClosureLoc6 p) ^ coreArithmeticDef_1526 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p M).1 h)
  have h4 := submodule_mem_of_sum_lem_6 p J (primeDef_28 p N q d t i)
    (fun g => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.A g, i)))
    (fun _ => coreArithmeticDef_1526 N q t) (coreArithmeticDef_2268 N q d t) _ hc (witt_subspace_mem_lem_450 p N q d t i) (fun g => witt_subspace_mem_lem_518 p _ _)
    (sum_prod_mem_lem_232 p N q d t u σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i) hPx
    (fun g => witt_subspace_prop_of_witt_det_lem p N q d t u σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ artin_galois_eq_lem_7100 h_finite_hyp_38
        (by omega) hM diff_det_eq_of_matrix_lem_6 i a P γ hP h_le_hyp_8336 h_le_hyp_5806 h_step_hyp_30152 g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * coreArithmeticDef_1526 N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_step_hyp_608 : (0 : ℝ) ≤ D + q * coreArithmeticDef_2268 N q d t * (1 + q * coreArithmeticDef_1526 N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := submodule_mem_lem_94 p J (coreArithmeticDef_2268 N q d t) hS0 h_step_hyp_608 (witt_subspace_mem_lem_518 p _ _)
      (witt_subspace_mem_lem_518 p _ _)
    (by simpa using sum_prod_mem_lem_224 p N q d t i Finset.univ (witt_subspace_mem_lem_450 p N q d t i))
    (witt_subspace_mem_of_prod_lem p N q d t u σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine submodule_le_lem_194 p _ _ ?_ h5
  have hq : (q : ℝ) ≤ coreArithmeticDef_166 N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have h_le_hyp_13786 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (coreArithmeticDef_1526 N q t))
  have h_eq_hyp_4600 : (((prod_eq_lem_196 N q t + 1) * (coreArithmeticDef_1994 N q d t + 1) + (coreArithmeticDef_166 N q t + 1) * coreArithmeticDef_2268 N q d t *
      (1 + coreArithmeticDef_166 N q t * coreArithmeticDef_1526 N q t) + coreArithmeticDef_2268 N q d t : ℕ) : ℝ) ≤ artinGaloisDef_1394 N q d t := by
    exact_mod_cast witt_subspace_le_lem_908 N q d t
  push_cast at h_eq_hyp_4600
  rw [hD]
  have hT : (0 : ℝ) ≤ coreArithmeticDef_2268 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ coreArithmeticDef_166 N q t := Nat.cast_nonneg _
  have h1 : ((prod_eq_lem_196 N q t : ℝ) + 1) * (γ + 1) ≤ ((prod_eq_lem_196 N q t : ℝ) + 1) * (coreArithmeticDef_1994 N q d t + 1) := by
    have : γ ≤ coreArithmeticDef_1994 N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * coreArithmeticDef_2268 N q d t * (1 + q * coreArithmeticDef_1526 N q t) ≤
      coreArithmeticDef_166 N q t * coreArithmeticDef_2268 N q d t * (1 + coreArithmeticDef_166 N q t * coreArithmeticDef_1526 N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (coreArithmeticDef_2268 N q d t : ℝ) * (1 + q * coreArithmeticDef_1526 N q t) ≤
      coreArithmeticDef_2268 N q d t * (1 + coreArithmeticDef_166 N q t * coreArithmeticDef_1526 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
