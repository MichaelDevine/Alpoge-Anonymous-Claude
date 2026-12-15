import Proofs.MatrixLinear.AMatrixLinearLePart2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n}

theorem matrix_linear_le_lem_738 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K ω a ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact supp_iff_lem_50.2 fun x hx => (supp_iff_lem_50.1 hQ x hx).trans h

theorem matrix_linear_le_lem_1892 {ω : ι → ℝ} {a b : ℝ} :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K ω a * IsSubmoduleAbsLePred p (fun _ : ι => n) K ω b ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => witt_subspace_mem_lem_190 hQ hR

theorem matrix_linear_le_of_submodule_lem_84 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem matrix_linear_mem_of_submodule_lem_244 {j : ℕ} {x : CoreArithmeticNs16 K fun _ : ι => n} (h1 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U j) *
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem matrix_linear_prop_of_submodule_lem_28 {d IsCoreArithmeticLePred110 : ℕ} (F : ℕ → CoreArithmeticNs16 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * IsCoreArithmeticLePred110 ≤ k)
    (h0 : F 0 ∈ (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔
      Submodule.span K {F j}) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ))
    (IsPolyCoeffNatDegLePred6 : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic2.null p K n k rr τ γ U (d + 1) := by
  have h_le_hyp_916 : (IsCoreArithmeticLePred110 : ℝ) ≤ k := by exact_mod_cast (by omega : IsCoreArithmeticLePred110 ≤ k)
  have h2 : (IsCoreArithmeticLePred110 : ℝ) + IsCoreArithmeticLePred110 ≤ k := by exact_mod_cast (by omega : IsCoreArithmeticLePred110 + IsCoreArithmeticLePred110 ≤ k)
  have hD : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) := matrix_linear_le_lem_738 h_le_hyp_916
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_lt_hyp_170
      obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := IsPolyCoeffNatDegLePred6 (j + 1) (by omega) h_lt_hyp_170
      refine matrix_linear_mem_of_submodule_lem_244 core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 fun f => ?_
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
              (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ)
              ≤ (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) *
                  IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) := matrix_linear_le_of_submodule_lem_84 hs0 le_rfl
            _ = (Arithmetic2.null p K n k rr τ γ U 1 ⊔ submoduleAbsDef_20 p K n k rr) * (IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) *
                  IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := matrix_linear_le_of_submodule_lem_84 (sup_le hC hB) (matrix_linear_le_lem_1892.trans (matrix_linear_le_lem_738 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact matrix_linear_le_of_submodule_lem_84 hs1 hD
      have core_arithmetic_eq_lem_7230 : (Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Submodule.span K {F j}) *
          IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1)) *
            IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (matrix_linear_le_of_submodule_lem_84 hA hD) (matrix_linear_le_of_submodule_lem_84 hB hD)) hF
      exact core_arithmetic_eq_lem_7230 (hs j (by omega) f)
  exact key d hd le_rfl
end

theorem matrix_linear_eq_lem_13152 : IsSubmodulePrimeProdLePred := by
  intro p _ d r m k IsCoreArithmeticLePred110 τ γ g F hd hk h0 hs IsPolyCoeffNatDegLePred6
  exact matrix_linear_prop_of_submodule_lem_28 (rr := submoduleDef_308 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (X (norm_lt_of_prime_lem r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) IsPolyCoeffNatDegLePred6

end Arithmetic2.A
