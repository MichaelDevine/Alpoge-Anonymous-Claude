import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section generic
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem witt_subspace_mem_lem_182 {Q : CoreArithmeticNs16 K dep} {γ γ' : ℝ} (h : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p dep K 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

private theorem witt_subspace_mem_of_prime_lem_20 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  simpa using abs_mem_lem_232 (p := p) (ω := 1) (γ := 0) (Q := (0 : CoreArithmeticNs16 K dep)) (zero_mem _) 0

private theorem witt_subspace_mem_lem_106 {S T C V : CoreArithmeticNs16 K dep} (hS : S ∈ IsSubmoduleAbsLePred p dep K 1 1) (hT : T ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hC : C ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : CoreArithmeticNs16 K dep, α ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ IsSubmoduleAbsLePred p dep K 1 2 := witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hT) (by norm_num)
  have h_step_hyp_40454 : C * V ∈ IsSubmoduleAbsLePred p dep K 1 2 := witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ IsSubmoduleAbsLePred p dep K 1 2 := Submodule.add_mem _ hST h_step_hyp_40454
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, witt_subspace_mem_lem_182 (abs_mem_lem_232 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        witt_subspace_mem_lem_182 (abs_mem_lem_232 hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G h_eq_hyp_9832 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_step_hyp_50378, e₂⟩ := h_eq_hyp_9832
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hα₁) ?_) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 h_step_hyp_40454 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hST hβ₁) ?_) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC h_step_hyp_50378) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem witt_subspace_mem_lem_34 {B : CoreArithmeticNs16 K dep} (hB : B ∈ IsSubmoduleAbsLePred p dep K 1 2) (N : ℕ) :
    ∃ γ : CoreArithmeticNs16 K dep, γ ∈ IsSubmoduleAbsLePred p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ IsSubmoduleAbsLePred p dep K 1 2 :=
    Submodule.add_mem _ (witt_subspace_mem_lem_182 witt_subspace_mem_of_prime_lem_20 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (witt_subspace_mem_lem_182 hγ (by push_cast; linarith))
      (witt_subspace_mem_lem_182 (abs_mem_lem_232 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem witt_subspace_mem_lem_314 {S T C V B : CoreArithmeticNs16 K dep} (hS : S ∈ IsSubmoduleAbsLePred p dep K 1 1) (hT : T ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hC : C ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : CoreArithmeticNs16 K dep, α ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ IsSubmoduleAbsLePred p dep K 1 2 :=
    Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hT) (by norm_num)) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC hV) (by norm_num))
  have hB' : B ∈ IsSubmoduleAbsLePred p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (witt_subspace_mem_lem_182 witt_subspace_mem_of_prime_lem_20 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := witt_subspace_mem_lem_106 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := witt_subspace_mem_lem_34 hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (witt_subspace_mem_lem_182 hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem witt_subspace_mem_lem_470 (v : ConvexMeasureNs106 dep) (k : ℕ) (hk : (k : ℝ) * val_iff_lem_160 p v ≤ 1) :
    (X v ^ k : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 1 := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold deg_ne_lem
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end generic

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem coeff_eq_lem_1030 (hn : 0 < n) (l : PolynomialRingsStruct44 ι φ s) :
    (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct44 ι φ s => n) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  exact dif_pos hn

private theorem witt_subspace_mem_lem_252 (hn : 0 < n) (l : PolynomialRingsStruct44 ι φ s) :
    (X (⟨(l, 0), hn⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct44 ι φ s => n) ^ p ^ (n - 1) : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct44 ι φ s => n) ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine witt_subspace_mem_lem_470 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem witt_subspace_eq_lem_2772 : MvpolyPolyPrimeStruct54 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  haveI : CharP (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (MatrixLinearNs370.AlgClosureLoc6 p)) p
  haveI : ExpChar (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : PolynomialRingsStruct44 ι φ s → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct44 ι φ s => n)
  have h_step_hyp_40868 : IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 j f 0)) = x (polynomialRingsDef_220 j f 0) ^ p ^ (n - 1) := by
    rw [IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_1030 p (MatrixLinearNs370.AlgClosureLoc6 p) hn]
    rfl
  have h_step_hyp_6852 : absDef_500 p (MatrixLinearNs370.AlgClosureLoc6 p) n hn = x coreArithmeticDef_1746 ^ p ^ (n - 1) := rfl
  have h_step_hyp_45502 : mvpolyPolyAbsDef_80 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1 := rfl
  have hcoeff : (mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (polynomialRingsDef_220 j f 2) * x coreArithmeticDef_1746 + x (polynomialRingsDef_220 j f 3) * x (polynomialRingsDef_220 j f 0) - 1 := by
    have e : (mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
          (X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1 : MvPolynomial (PolynomialRingsStruct44 ι φ s) ℤ)) := by
      rw [mvpolyPolyDef_494, h_step_hyp_45502]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l) = x l :=
      fun l => coeff_eq_lem_1030 p (MatrixLinearNs370.AlgClosureLoc6 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (polynomialRingsDef_220 j f 2) ^ p ^ (n - 1) * absDef_500 p (MatrixLinearNs370.AlgClosureLoc6 p) n hn +
        x (polynomialRingsDef_220 j f 3) ^ p ^ (n - 1) * IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 j f 0)) - 1 := by
    rw [hcoeff, h_step_hyp_40868, h_step_hyp_6852, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 :=
    fun l => witt_subspace_mem_lem_252 p (MatrixLinearNs370.AlgClosureLoc6 p) hn l
  have hT : absDef_500 p (MatrixLinearNs370.AlgClosureLoc6 p) n hn ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := hx coreArithmeticDef_1746
  have hV : IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 j f 0)) ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
    rw [h_step_hyp_40868]
    exact hx _
  exact witt_subspace_mem_lem_314 (hx _) hT (hx _) hV hB a G

end Arithmetic2.E.WittSubspaceNs908
