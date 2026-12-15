import Proofs.WittSubspace.WittSubspaceNs696Witt76
import Proofs.ArtinGalois.WittSubspaceNs696WittEqPrime
import Proofs.WittSubspace.WittSubspaceNs696H1WittSubspaceMem
import Proofs.WittSubspace.WittSubspaceNs696DegreesSuppSumMem
import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearLe
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section artin_galois_eq_lem_7100
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem witt_subspace_mem_lem_456 (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ IsSubmoduleAbsLePred8 p K m N s) (hγ : Q ∈ IsSubmoduleAbsLePred p _ K 1 γ) :
    ∃ Q' : CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ IsSubmoduleAbsLePred p _ K 1 (γ - G) := by
  classical
  set v₀ : ConvexMeasureNs106 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : CombinatoricsGraphNs4 fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = v₀
    · subst core_arithmetic_eq_lem_15176
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ matrix_linear_eq_lem_7668] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => core_arithmetic_eq_lem_15176 h.symm)]
      exact Nat.zero_le _
  have h_le_hyp_922 : deg_ne_lem p 1 s₀ = G := by
    simp only [s₀, deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, val_iff_lem_160]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [supp_iff_lem_50]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (supp_iff_lem_50.1 hγ) a ha
    rw [hsum, witt_subspace_le_lem_1044, h_le_hyp_922] at this
    linarith
end artin_galois_eq_lem_7100


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem witt_subspace_le_of_prime_lem_4 {a b : ℝ} (h : a ≤ b) : IsSubmoduleAbsLePred p dep K 1 a ≤ IsSubmoduleAbsLePred p dep K 1 b :=
  fun _ hQ => supp_iff_lem_50.2 fun c hc => (supp_iff_lem_50.1 hQ c hc).trans h

private theorem submodule_le_lem_140 (a b : ℝ) : IsSubmoduleAbsLePred p dep K 1 a * IsSubmoduleAbsLePred p dep K 1 b ≤ IsSubmoduleAbsLePred p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => witt_subspace_mem_lem_190 hx hy

private theorem submodule_le_lem_194 (v : CoreArithmeticNs16 K dep) (J : Submodule K (CoreArithmeticNs16 K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * IsSubmoduleAbsLePred p dep K 1 D ⊔ J * IsSubmoduleAbsLePred p dep K 1 D ≤
      Submodule.span K {v} * IsSubmoduleAbsLePred p dep K 1 D' ⊔ J * IsSubmoduleAbsLePred p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p h)) (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p h))

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_88 (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X (coeffDef_42 m l) ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem witt_subspace_mem_lem_518 (m : ℕ) (l : ι) : IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X
    l) ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  rw [witt_subspace_eq_lem_88, X_pow_eq_monomial, supp_iff_lem_50]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), artin_galois_eq_of_prime_lem_40]
end sub

section num
private theorem witt_subspace_le_lem_766 (N q d t : ℕ) :
    (kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t * (1 + kappa20 N q t *
        kappa15 N q t) +
      kappa12 N q d t ≤ artinGaloisDef_1582 N q d t := by
  unfold artinGaloisDef_1582
  have hr : kappa5 N t + 1 ≤ kappa12 N q d t := by
    unfold kappa12
    nlinarith [Nat.zero_le ((4 * kappa10 N q t + 3) * (kappa10 N q t + 1) * (kappa5 N t + 1)), Nat.zero_le
        (kappa10
        N q t)]
  set T := kappa12 N q d t
  set core_arithmetic_eq_lem_10620 := kappa14 N q d t
  set subsetLogPrice := kappa15 N q t
  set x := kappa20 N q t
  set e := kappa13 N q d t
  set B := T * (e + 1) + core_arithmetic_eq_lem_10620 + subsetLogPrice + x + 4 with hB
  have h_step_hyp_44922 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : subsetLogPrice + 1 ≤ B := by omega
  have h_step_hyp_38314 : core_arithmetic_eq_lem_10620 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have val_fld_5392 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (kappa5 N t + 1) * (core_arithmetic_eq_lem_10620 + 1) ≤ B ^ 3 * (core_arithmetic_eq_lem_10620 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_step_hyp_44922).trans val_fld_5392)
  have h2 : (x + 1) * T * (1 + x * subsetLogPrice) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * subsetLogPrice ≤ (x + 1) * (subsetLogPrice + 1) := by nlinarith
    have e2 : T * ((x + 1) * (subsetLogPrice + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_step_hyp_44922 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * subsetLogPrice) ≤ (x + 1) * (T * ((x + 1) * (subsetLogPrice + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_step_hyp_44922.trans val_fld_5392
  calc (kappa5 N t + 1) * (core_arithmetic_eq_lem_10620 + 1) + (x + 1) * T * (1 + x * subsetLogPrice) + T
      ≤ B ^ 3 * (core_arithmetic_eq_lem_10620 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (core_arithmetic_eq_lem_10620 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h_step_hyp_38314
    _ = B ^ 4 := by ring

private theorem witt_subspace_le_lem_210 (N q d t u : ℕ) : kappa14 N q d t ≤ kappa22 N q d t u := by
  unfold kappa22
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem witt_subspace_le_lem_322 (N q d t u : ℕ) : 1 ≤ kappa22 N q d t u := by
  unfold kappa22
  exact Nat.one_le_pow _ _ (by omega)

private theorem sum_le_lem_196 (N q t : ℕ) (g : MatrixLinearStruct60 N q (kappa5 N t)) : sumDef_402 N q t g ≤ kappa15 N
    q t := by
  unfold sumDef_402 kappa15
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * kappa5 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by simp
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = kappa9 N q t * N * kappa5 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem witt_subspace_mem_of_prod_lem :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.val_exists_lem,
            i)) -
            IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) *
              ∏ g : MatrixLinearStruct60 N q (kappa5 N t), IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.u g,
                  i)) ^ sumDef_402 N q t g ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) := by
  have h := artin_galois_eq_lem_564 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inr (.inl
      1))) i (witt_subspace_le_lem_322 N q d t u)
  convert h using 1
  simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, map_sub, map_mul, map_prod, map_pow]

private theorem sum_prod_mem_lem_232 :
    (∑ g : MatrixLinearStruct60 N q (kappa5 N t), IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs1618.A g, i)) * ∏ g' ∈ Finset.univ.erase g, IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.u g',
            i)) ^ sumDef_402 N q t g') -
        C ((M : MatrixLinearNs370.AlgClosureLoc6 p) ^ kappa15 N q t) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) := by
  have h := artin_galois_eq_lem_564 N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (witt_subspace_le_lem_322 N q d t u)
  convert h using 1
  simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, mvpolyPolyMatrixDef_30, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem submodule_mem_lem_94 (J : Submodule K (CoreArithmeticNs16 K dep)) {φ' ψ' V : CoreArithmeticNs16 K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (h_step_hyp_33726 : 0 ≤ D) (hφ : φ' ∈ IsSubmoduleAbsLePred p dep K 1 1) (hψ : ψ' ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : CoreArithmeticNs16 K dep}
    (IsConvexMeasureExistsPred82 : Z ∈ Submodule.span K {V ^ T} * IsSubmoduleAbsLePred p dep K 1 D ⊔ J * IsSubmoduleAbsLePred p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * IsSubmoduleAbsLePred p dep K 1 (D + T * (1 + S)) ⊔
      J * IsSubmoduleAbsLePred p dep K 1 (D + T * (1 + S)) := by
  have val_fld_2864 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h_step_hyp_6410 : ψ' ^ T ∈ IsSubmoduleAbsLePred p dep K 1 T := by simpa using abs_mem_lem_232 hψ T
  have h_eq_hyp_9550 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ IsSubmoduleAbsLePred p dep K 1 (T * (1 +
      S)) := by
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
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * IsSubmoduleAbsLePred p dep K 1 D ⊔ J * IsSubmoduleAbsLePred p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * IsSubmoduleAbsLePred p dep K 1 (D + T * (1 + S)) ⊔ J * IsSubmoduleAbsLePred p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * IsSubmoduleAbsLePred p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * IsSubmoduleAbsLePred p dep K 1 (T * (1 + S))) * IsSubmoduleAbsLePred p dep K 1 D :=
            mul_le_mul' h_mem_hyp_2074 le_rfl
        _ = Submodule.span K {φ' ^ T} * IsSubmoduleAbsLePred p dep K 1 D ⊔
              J * (IsSubmoduleAbsLePred p dep K 1 (T * (1 + S)) * IsSubmoduleAbsLePred p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (submodule_le_lem_140 p _ _).trans (witt_subspace_le_of_prime_lem_4 p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * IsSubmoduleAbsLePred p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        IsSubmoduleAbsLePred p dep K 1 D) := by
                rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * IsSubmoduleAbsLePred p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (submodule_le_lem_140 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h_step_hyp_6410
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) IsConvexMeasureExistsPred82)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)

private theorem witt_subspace_eq_of_witt_lem_4 (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t)) (a : Fin (N - 1) →
    WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => kappa10 N q t + 1) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_4 p N q d t σ B M i g a) Q =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_86 p N q d t M i g a)
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i
              g.1)) Q)) := by
  rw [wittMatrixDef_4]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← witt_eq_lem_238, ← witt_eq_lem_238]

private theorem witt_subspace_eq_of_witt_lem_32 (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (wittDef_86 p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (kappa10 N q t)⟩) = X (coeffDef_42 (kappa10 N q t) (MatrixLinearNs1618.u g, i)) := by
  refine (ideal_eq_lem_354 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Fin (N + 1) => kappa10 N q t + 1) _ _).trans ?_
  simp [wittDef_86, threeSiteGhzOrWittVar, coeffDef_42]

private theorem sum_prod_mem_lem_66 (i : Fin d) (s : Finset (MatrixLinearStruct60 N q (kappa5 N t))) :
    (∏ g ∈ s, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
        (MatrixLinearNs1618.u g, i)) ^
        sumDef_402 N q t g) ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (∑ g ∈ s, (sumDef_402 N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (abs_mem_lem_232 (witt_subspace_mem_lem_518 p (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs1618 N q d (kappa5 N t) × Fin
        d) (kappa10 N q t)
      (MatrixLinearNs1618.IsSuppAbsLePred, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := abs_mem_lem_232 (witt_subspace_mem_lem_518 p (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs1618 N q d (kappa5 N t) × Fin d)
        (kappa10 N q t)
      (MatrixLinearNs1618.u g, i)) (sumDef_402 N q t g)
    rw [mul_one] at h
    exact witt_subspace_mem_lem_190 h ih

private theorem witt_subspace_prop_of_witt_det_lem_2 (h_le_hyp_942 : IsWittMatrixDetNeZeroPred18) (hM : ¬ (p : ℤ) ∣ M)
    (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => kappa10 N q t + 1) (γ : ℝ) (hP : P ∈ submoduleAbsDef_16 p _ _ 1 γ)
    (h_le_hyp_8336 : 0 ≤ γ) (hγ : γ ≤ kappa22 N q d t u)
    (h_step_hyp_30152 : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N e)
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i
              f)) P) ∈
        IsSubmoduleAbsLePred8 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) *
            kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)))
    (g : MatrixLinearStruct60 N q (kappa5 N t)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_84 p N q d t (kappa10 N q t + 1) i a) P ∈
      Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
              (MatrixLinearNs1618.u g, i)) ^
            (sumDef_402 N q t g * kappa12 N q d t)} * IsSubmoduleAbsLePred p _ _ 1 ((kappa5 N t + 1) * (γ + 1)) ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) * IsSubmoduleAbsLePred p _ _ 1 ((kappa5 N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  have h_abs_le_hyp_186 : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 hP b hb).le
  have hPx : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_84 p N q d t (kappa10 N q t + 1) i
      a) P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
    have h := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (wittDef_84 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_of_witt_lem_32 p N q d t i a j hl) h_abs_le_hyp_186
    simpa using h
  by_cases hG : sumDef_402 N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_84 p N q d t (kappa10 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (witt_subspace_le_of_prime_lem_4 p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with h_step_hyp_55846
  have h_le_hyp_10852 : ∀ k, e k ≤ kappa5 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have h_step_hyp_26470 : sumDef_402 N q t g = kappa9 N q t * ((∑ k, e k) - 1) - kappa8 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [h_step_hyp_26470, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have h_le_hyp_13608 : kappa8 N q ≤ kappa9 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [h_step_hyp_26470]; omega)
  have h_eq_hyp_1638 : ((sumDef_402 N q t g * kappa12 N q d t : ℕ) : ℝ) =
      (kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t := by
    rw [h_step_hyp_26470, Nat.cast_mul, Nat.cast_sub h_le_hyp_13608, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_84 p N q d t (kappa10 N q t + 1) i a) P =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_4 p N q d t σ B M i g a + wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun j => witt_eq_of_matrix_lem_4 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ hM
        diff_det_eq_of_matrix_lem_6 i g a j) P
  have hsplit := witt_subspace_prop_of_witt_coeff_lem_14 (k := kappa22 N q d t u) P hP hγ hr0
    (wittMatrixDef_4 p N q d t σ B M i g a) (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a)
    (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) (wittMatrixDef_32 p N q d t σ B M i g a)
    (fun j l hl => coeff_mem_of_witt_matrix_lem_4 p N q d t σ B M i g a j hl)
    (fun j l hl => coeff_mem_of_witt_matrix_lem_10 p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_4 p N q d t σ B M i g a +
    wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) P) (∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p _ (MatrixLinearNs370.AlgClosureLoc6 p) P).support
        with deg_ne_lem p 1 I < 1,
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_4 p N q d t σ B M i g a) (D p (MatrixLinearNs370.AlgClosureLoc6 p) I P) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (witt_subspace_le_of_prime_lem_4 p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : deg_ne_lem p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have h_eq_hyp_464 := h_le_hyp_942 p (MatrixLinearNs370.AlgClosureLoc6 p) N (kappa5 N t) (kappa10 N q t) 1 (wittMatrixWittDef_6 p N q d σ B i g.1) e P _
    (det_coeff_ne_zero_of_witt_matrix_lem_6 (p := p) (N := N) (q := q) (d := d) σ B diff_det_eq_of_matrix_lem_6 i g.1) h_le_hyp_10852 (h_step_hyp_30152 g.1
        e he0 h_le_hyp_10852) I
    (by exact_mod_cast hI1.le)
  have h_le_hyp_14824 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N e)
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i g.1))
        (D p (MatrixLinearNs370.AlgClosureLoc6 p) I P)) ∈
      IsSubmoduleAbsLePred8 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N ((sumDef_402 N q t g * kappa12 N q d t : ℕ) : ℝ) := by
    rw [h_eq_hyp_1638]
    convert h_eq_hyp_464 using 2
    push_cast
    ring
  have h_step_hyp_24324 := witt_subspace_mem_of_witt_matrix_lem_2 (p := p) (N := N) (t := t) (kappa10 N q t) e h_le_hyp_10852 (wittMatrixWittDef_6 p N q d
      σ B i g.1)
    (supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 (witt_subspace_mem_lem_86 I hP) b hb).le)
  obtain ⟨Q', hQ', h_deriv_nat_deg_le_hyp_4⟩ := witt_subspace_mem_lem_456 p (kappa10 N q t) N (sumDef_402 N q t g *
      kappa12 N q d t)
    le_rfl h_le_hyp_14824 h_step_hyp_24324
  have hbase : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_4 p N q d t σ B M i g a) (D p (MatrixLinearNs370.AlgClosureLoc6 p) I P) =
      IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.u
              g, i)) ^
              (sumDef_402 N q t g * kappa12 N q d t) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_86 p N q d t M i g a) Q' := by
    rw [witt_subspace_eq_of_witt_lem_4, hQ', map_mul, map_pow, witt_subspace_eq_of_witt_lem_32, witt_subspace_eq_lem_88, ← pow_mul]
  have h_step_hyp_60360 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_86 p N q d t M i g a) Q' ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((kappa5 N t + 1) * γ) := by
    have h := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin (N + 1) => kappa10 N q t + 1)
      (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_86 p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using coeff_mem_of_witt_lem_28 p N q d t M i g a k hl) h_deriv_nat_deg_le_hyp_4
    refine witt_subspace_le_of_prime_lem_4 p ?_ h
    have : (0 : ℝ) ≤ ((sumDef_402 N q t g * kappa12 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h_step_hyp_43844 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) (monomial I 1) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (kappa5 N t + 1) := by
    have h_step_hyp_18768 : (monomial I (1 : MatrixLinearNs370.AlgClosureLoc6 p)) ∈ IsSubmoduleAbsLePred p (fun _ : Fin N => kappa10 N q t +
        1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        (deg_ne_lem p 1 I) := supp_iff_lem_50.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306
          j₁ j₂ i g a) hr0
      (fun j l hl => coeff_mem_of_witt_matrix_lem_6 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j hl) h_step_hyp_18768
    exact witt_subspace_le_of_prime_lem_4 p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact witt_subspace_le_of_prime_lem_4 p (by nlinarith) (witt_subspace_mem_lem_190 h_step_hyp_60360 h_step_hyp_43844)
end type


section top

theorem witt_subspace_eq_lem_2942 : IsWittMatrixDetNeZeroPred12 := by
  intro h_le_hyp_942 N q d t u hN hd p _ hkp R _ σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ hM diff_det_eq_of_matrix_lem_6 i a P γ hP hγ h_step_hyp_30152
  classical
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, wittDef_80, map_zero, mul_zero]
    exact zero_mem _
  have h_le_hyp_8336 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← supp_iff_lem_32.1 hP b (mem_support_iff.2 hb)]
    exact witt_subspace_le_lem_98 (fun _ => zero_le_one) b
  have h_le_hyp_5806 : γ ≤ kappa22 N q d t u := hγ.trans (by exact_mod_cast witt_subspace_le_lem_210 N q d t u)
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  set J := submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
    (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) with matrix_eq_zero_lem_168
  set D : ℝ := ((kappa5 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_84 p N q d t (kappa10 N q t + 1) i
      a) P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 D := by
    have h_abs_le_hyp_186 : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 hP b hb).le
    have h := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (wittDef_84 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_of_witt_lem_32 p N q d t i a j hl) h_abs_le_hyp_186
    refine witt_subspace_le_of_prime_lem_4 p ?_ h
    nlinarith
  have hc : ((M : MatrixLinearNs370.AlgClosureLoc6 p) ^ kappa15 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p M).1 h)
  have h4 := submodule_mem_of_sum_lem_4 p J
    (fun g => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
        (MatrixLinearNs1618.u g, i)))
    (fun g => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X
        (MatrixLinearNs1618.A g, i)))
    (sumDef_402 N q t) (kappa12 N q d t) _ hc (fun g => witt_subspace_mem_lem_518 p _ _) (fun g => witt_subspace_mem_lem_518 p _ _)
    (sum_prod_mem_lem_232 p N q d t u σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i) hPx
    (fun g => witt_subspace_prop_of_witt_det_lem_2 p N q d t u σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ h_le_hyp_942 hM diff_det_eq_of_matrix_lem_6 i a P γ hP h_le_hyp_8336
        h_le_hyp_5806 h_step_hyp_30152 g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : MatrixLinearStruct60 N q (kappa5 N t), (sumDef_402 N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have h_step_hyp_608 : (0 : ℝ) ≤ D + Fintype.card (MatrixLinearStruct60 N q (kappa5 N t)) * kappa12 N q d t *
      (1 + ∑ g : MatrixLinearStruct60 N q (kappa5 N t), (sumDef_402 N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := submodule_mem_lem_94 p J (kappa12 N q d t) hS0 h_step_hyp_608 (witt_subspace_mem_lem_518
      p _ _) (witt_subspace_mem_lem_518 p _ _)
    (sum_prod_mem_lem_66 p N q d t i Finset.univ) (witt_subspace_mem_of_prod_lem p N q d t u σ B val_fld_3768 M M₀
        combinatoricsGraphDef_306 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine submodule_le_lem_194 p _ _ ?_ h5
  have hcard : (Fintype.card (MatrixLinearStruct60 N q (kappa5 N t)) : ℝ) = kappa20 N q t := by
    simp [MatrixLinearStruct60, kappa20, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h_le_hyp_13786 : ∑ g : MatrixLinearStruct60 N q (kappa5 N t), (sumDef_402 N q t g : ℝ) ≤ kappa20 N q t * kappa15 N q t := by
    calc ∑ g : MatrixLinearStruct60 N q (kappa5 N t), (sumDef_402 N q t g : ℝ) ≤ ∑ _g : MatrixLinearStruct60 N q (kappa5 N t), (kappa15
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast sum_le_lem_196 N q t g
      _ = kappa20 N q t * kappa15 N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have h_eq_hyp_4600 : (((kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t *
      (1 + kappa20 N q t * kappa15 N q t) + kappa12 N q d t : ℕ) : ℝ) ≤ artinGaloisDef_1582 N q d t := by
    exact_mod_cast witt_subspace_le_lem_766 N q d t
  push_cast at h_eq_hyp_4600
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have h1 : ((kappa5 N t : ℝ) + 1) * (γ + 1) ≤ ((kappa5 N t : ℝ) + 1) * (kappa14 N q d t + 1) := by
    have : γ ≤ kappa14 N q d t := hγ
    nlinarith
  have h2 : (kappa20 N q t : ℝ) * kappa12 N q d t * (1 + ∑ g : MatrixLinearStruct60 N q (kappa5 N t), (sumDef_402 N q t g
      : ℝ)) ≤
      kappa20 N q t * kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (kappa12 N q d t : ℝ) * (1 + ∑ g : MatrixLinearStruct60 N q (kappa5 N t), (sumDef_402 N q t g : ℝ)) ≤
      kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds.WittSubspaceNs696
