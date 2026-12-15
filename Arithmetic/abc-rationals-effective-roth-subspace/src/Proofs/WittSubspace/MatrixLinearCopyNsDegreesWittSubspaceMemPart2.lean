import Proofs.MatrixLinear.WittSubspaceNs696SubmodulePrime14

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.MatrixLinearCopyNs
open Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem witt_subspace_mem_lem_182 {Q : CoreArithmeticNs16 K dep} {a b : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω a) (h : a ≤ b) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω b :=
  supp_iff_lem_50.2 fun x hx => (supp_iff_lem_50.1 hQ x hx).trans h

theorem witt_subspace_mem_of_prime_lem_20 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, map_zero]

theorem witt_subspace_mem_lem_152 {Q : CoreArithmeticNs16 K dep} {a : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω a) (n : ℕ) :
    Q ^ n ∈ IsSubmoduleAbsLePred p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact witt_subspace_mem_of_prime_lem_20
  | succ n ih =>
    rw [pow_succ]
    exact witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ih hQ) (le_of_eq (by push_cast; ring))

theorem sum_prod_mem_lem_224 {ι : Type} (s : Finset ι) (f : ι → CoreArithmeticNs16 K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (a i)) : ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact witt_subspace_mem_of_prime_lem_20
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_190 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {τ : Type} (y : τ → CoreArithmeticNs16 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ IsSubmoduleAbsLePred p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ IsSubmoduleAbsLePred p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    sum_prod_mem_lem_224 _ _ _ fun i _ => witt_subspace_mem_lem_152 (hy i) (a i)
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have h_eq_hyp_8490 : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left h_eq_hyp_8490 hw

end degrees

section primePrimeDef_18
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem witt_subspace_mem_lem_518 (l : σ) :
    IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [IsPolynomialRingsExistsPred102, aeval_X, ← X_pow_eq_monomial]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : ConvexMeasureNs106 (fun _ : σ => m + 1) => ω v.1.1 * val_iff_lem_160 p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem witt_subspace_eq_lem_2554 :
    IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K = aeval fun l => IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem prime_coeff_eq_lem_2 (c : K) : IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_linear_mem_of_mvpoly_poly_lem_12 {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K f ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [witt_subspace_eq_lem_2554]
  exact witt_subspace_mem_of_mvpoly_poly_lem_32 _ hw (fun v => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_518 v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
theorem tot_deg_mem_of_mvpoly_poly_lem_28 {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K (rename f P) ∈
      IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [witt_subspace_eq_lem_2554, aeval_rename]
  exact witt_subspace_mem_of_mvpoly_poly_lem_32 _ hw (fun v => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_518 (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
theorem tot_deg_mem_of_mvpoly_poly_lem_24 (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K f ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine witt_subspace_mem_lem_182 (matrix_linear_mem_of_mvpoly_poly_lem_12 zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end primePrimeDef_18

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n}

theorem matrix_linear_le_of_submodule_lem_62 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
theorem witt_subspace_mem_of_submodule_lem_24 {j : ℕ} {x : CoreArithmeticNs16 K fun _ : ι => n} (h1 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U j) *
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem witt_subspace_prop_of_submodule_lem_4 {d IsCoreArithmeticLePred110 : ℕ} (F : ℕ → CoreArithmeticNs16 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * IsCoreArithmeticLePred110 ≤ k)
    (h0 : F 0 ∈
      (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔
      Submodule.span K {F j}) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ))
    (IsPolyCoeffNatDegLePred6 : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic2.null p K n k rr τ γ U (d + 1) := by
  have h_le_hyp_916 : (IsCoreArithmeticLePred110 : ℝ) ≤ k := by exact_mod_cast (by omega : IsCoreArithmeticLePred110 ≤ k)
  have h2 : (IsCoreArithmeticLePred110 : ℝ) + IsCoreArithmeticLePred110 ≤ k := by exact_mod_cast (by omega : IsCoreArithmeticLePred110 + IsCoreArithmeticLePred110 ≤ k)
  have hD : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => witt_subspace_mem_lem_182 hx h_le_hyp_916
  have h_eq_hyp_594 : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) ≤
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_lt_hyp_170
      obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := IsPolyCoeffNatDegLePred6 (j + 1) (by omega) h_lt_hyp_170
      refine witt_subspace_mem_of_submodule_lem_24 core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : submoduleAbsDef_20 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic2.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1)) *
            IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) *
                IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ)
              ≤ (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) *
                  IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) :=
                matrix_linear_le_of_submodule_lem_62 hs0 le_rfl
            _ = (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) *
                  (IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := matrix_linear_le_of_submodule_lem_62 (sup_le hC hB) h_eq_hyp_594
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔
                Arithmetic2.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact matrix_linear_le_of_submodule_lem_62 hs1 hD
      have core_arithmetic_eq_lem_7230 : (Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Submodule.span K {F j}) *
          IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1)) *
            IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (matrix_linear_le_of_submodule_lem_62 hA hD) (matrix_linear_le_of_submodule_lem_62 hB hD)) hF
      exact core_arithmetic_eq_lem_7230 (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end ExplicitBounds.WittSubspaceNs696.MatrixLinearCopyNs
