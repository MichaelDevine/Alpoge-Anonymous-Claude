import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130

section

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

private theorem witt_subspace_mem_lem_106 {S T C V : CoreArithmeticNs16 K dep} (hS : S ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hT : T ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hC : C ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : CoreArithmeticNs16 K dep, α ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ IsSubmoduleAbsLePred p dep K 1 2 := witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hT) (by norm_num)
  have h_step_hyp_40454 : C * V ∈ IsSubmoduleAbsLePred p dep K 1 2 := witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ IsSubmoduleAbsLePred p dep K 1 2 := Submodule.add_mem _ hST h_step_hyp_40454
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, witt_subspace_mem_lem_182 (abs_mem_lem_232 hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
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
      · refine Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hα₁) ?_)
            (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 h_step_hyp_40454 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hST hβ₁) ?_)
            (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC h_step_hyp_50378) ?_) <;>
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

private theorem witt_subspace_mem_lem_314 {S T C V B : CoreArithmeticNs16 K dep} (hS : S ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hT : T ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hC : C ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : CoreArithmeticNs16 K dep, α ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ IsSubmoduleAbsLePred p dep K 1 2 :=
    Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hT) (by norm_num))
        (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC hV) (by norm_num))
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
    (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct44 ι φ s => n) := by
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
  haveI : ExpChar (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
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
          (X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1 :
              MvPolynomial (PolynomialRingsStruct44 ι φ s) ℤ)) := by
      rw [mvpolyPolyDef_494, h_step_hyp_45502]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l) = x l :=
      fun l => coeff_eq_lem_1030 p (MatrixLinearNs370.AlgClosureLoc6 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (polynomialRingsDef_220 j f 2) ^ p ^ (n - 1) * absDef_500 p (MatrixLinearNs370.AlgClosureLoc6 p) n hn +
        x (polynomialRingsDef_220 j f 3) ^ p ^ (n - 1) * IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 j f 0)) - 1 := by
    rw [hcoeff, h_step_hyp_40868, h_step_hyp_6852, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 :=
    fun l => witt_subspace_mem_lem_252 p (MatrixLinearNs370.AlgClosureLoc6 p) hn l
  have hT : absDef_500 p (MatrixLinearNs370.AlgClosureLoc6 p) n hn ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := hx coreArithmeticDef_1746
  have hV : IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (polynomialRingsDef_220 j f 0)) ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct44 ι φ s => n)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
    rw [h_step_hyp_40868]
    exact hx _
  exact witt_subspace_mem_lem_314 (hx _) hT (hx _) hV hB a G

end Arithmetic2.E.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem matrix_linear_prop_lem_1758 (m : ℕ) :
    IsWittSubspaceLePred124 (φ := φ) (s := s) p n k τ (Finsupp.single (absDef_12 n hn) m) = m := by
  unfold IsWittSubspaceLePred124
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [absDef_12, coreArithmeticDef_1746, absDef_346]

theorem matrix_linear_eq_lem_5530 (a b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    IsWittSubspaceLePred124 p n k τ (a + b) = IsWittSubspaceLePred124 p n k τ a + IsWittSubspaceLePred124 p n k τ b := by
  unfold IsWittSubspaceLePred124
  exact map_add _ a b

theorem coeff_sum_mem_of_supp_lem_16 (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))
    (S : Finset (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)))
    (hS : F.support ⊆ S) :
    ConvexMeasureNs2026 p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a))
        (F.coeff a) := by
  unfold ConvexMeasureNs2026
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem witt_subspace_eq_lem_2146 (F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    ConvexMeasureNs2026 p K n k hn τ N (F + G) = ConvexMeasureNs2026 p K n k hn τ N F + ConvexMeasureNs2026 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [coeff_sum_mem_of_supp_lem_16 p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    coeff_sum_mem_of_supp_lem_16 p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    coeff_sum_mem_of_supp_lem_16 p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem matrix_linear_eq_lem_600 (c : K) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    ConvexMeasureNs2026 p K n k hn τ N (c • F) = c • ConvexMeasureNs2026 p K n k hn τ N F := by
  rw [coeff_sum_mem_of_supp_lem_16 p K n k hn τ N (c • F) F.support support_smul, ConvexMeasureNs2026, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def ConvexMeasureNs2026.matrixLinearDef_16 : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) →ₗ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) where
  toFun := ConvexMeasureNs2026 p K n k hn τ N
  map_add' := witt_subspace_eq_lem_2146 p K n k hn τ N
  map_smul' := matrix_linear_eq_lem_600 p K n k hn τ N

theorem sum_mem_lem_1268 {α : Type*} (S : Finset α) (f : α → CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    ConvexMeasureNs2026 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, ConvexMeasureNs2026 p K n k hn τ N (f i) :=
  map_sum (ConvexMeasureNs2026.matrixLinearDef_16 p K n k hn τ N) f S

theorem witt_subspace_eq_lem_50 (b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) (c : K) :
    ConvexMeasureNs2026 p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ b)) c := by
  classical
  rw [coeff_sum_mem_of_supp_lem_16 p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem matrix_linear_mem_of_supp_lem_4 (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))
    (S : Set (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a) ∈ S) :
    ConvexMeasureNs2026 p K n k hn τ N F ∈ restrictSupport K S := by
  unfold ConvexMeasureNs2026
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem matrix_linear_le_of_supp_lem_2 {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} (hF : F ∈ IsSubmoduleAbsLePred12 p K n k τ N)
    {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)} (ha : a ∈ F.support) : IsWittSubspaceLePred124 p n k τ a ≤ N := by
  unfold IsSubmoduleAbsLePred12 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem witt_subspace_eq_lem_2592 (N' : ℕ) {F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} (hF : F ∈ IsSubmoduleAbsLePred12 p K n k τ N)
    (hG : G ∈ IsSubmoduleAbsLePred12 p K n k τ N') :
    ConvexMeasureNs2026 p K n k hn τ (N + N') (F * G) = ConvexMeasureNs2026 p K n k hn τ N F * ConvexMeasureNs2026 p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, coeff_sum_mem_of_supp_lem_16 p K n k hn τ N F F.support subset_rfl,
    coeff_sum_mem_of_supp_lem_16 p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [sum_mem_lem_1268, witt_subspace_eq_lem_50]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := matrix_linear_le_of_supp_lem_2 p K n k τ N hF ha
  have h2 := matrix_linear_le_of_supp_lem_2 p K n k τ N' hG hb
  rw [monomial_mul, matrix_linear_eq_lem_5530,
    show N + N' - (IsWittSubspaceLePred124 p n k τ a + IsWittSubspaceLePred124 p n k τ b) =
        (N - IsWittSubspaceLePred124 p n k τ a) + (N' - IsWittSubspaceLePred124 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem witt_subspace_prop_lem_134 : ConvexMeasureNs2026 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (absDef_12 n hn) ^ N := by
  rw [← C_1, C_apply, witt_subspace_eq_lem_50, X_pow_eq_monomial]
  congr 1
  simp [IsWittSubspaceLePred124]

theorem witt_subspace_mem_of_supp_lem_4 {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} (hF : F ∈ IsSubmoduleAbsLePred12 p K n k τ N) :
    ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLtPred p K n k τ N := by
  unfold IsSubmoduleAbsLtPred
  refine matrix_linear_mem_of_supp_lem_4 p K n k hn τ N F _ fun a ha => ?_
  show IsWittSubspaceLePred124 p n k τ (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) = N
  rw [matrix_linear_eq_lem_5530, matrix_linear_prop_lem_1758]
  have := matrix_linear_le_of_supp_lem_2 p K n k τ N hF ha
  omega

theorem matrix_linear_eq_lem_11898 (ω : PolynomialRingsStruct44 ι φ s → ℝ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) (m : ℕ) :
    deg_ne_lem p ω (a + Finsupp.single (absDef_12 n hn) m) =
            deg_ne_lem p ω a + m * (ω coreArithmeticDef_1746 * val_iff_lem_160 p (absDef_12 (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold deg_ne_lem
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem matrix_linear_ne_zero_lem_546 : val_iff_lem_160 p (absDef_12 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [val_iff_lem_160, absDef_12, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem witt_subspace_mem_lem_302 {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} (d : ℝ) (hF : F ∈ IsSubmoduleAbsLePred p _ K 1 d) :
    ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold IsSubmoduleAbsLePred at hF ⊢
  refine matrix_linear_mem_of_supp_lem_4 p K n k hn τ N F _ fun a ha => ?_
  have h1 : deg_ne_lem p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show deg_ne_lem p 1 (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [matrix_linear_eq_lem_11898, matrix_linear_ne_zero_lem_546 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - IsWittSubspaceLePred124 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - IsWittSubspaceLePred124 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem matrix_linear_prop_lem_1878 {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} (d : ℝ)
    (hF : F ∈ IsSubmoduleAbsLePred p _ K (absDef_76 (ι := ι) (φ := φ) (s := s)) d) :
    ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K (absDef_76 (ι := ι) (φ := φ) (s := s)) d := by
  unfold IsSubmoduleAbsLePred at hF ⊢
  refine matrix_linear_mem_of_supp_lem_4 p K n k hn τ N F _ fun a ha => ?_
  have h1 : deg_ne_lem p absDef_76 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show deg_ne_lem p absDef_76 (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) ≤ d
  have h0 : absDef_76 (ι := ι) (φ := φ) (s := s) coreArithmeticDef_1746 = 0 := rfl
  rw [matrix_linear_eq_lem_11898, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem matrix_linear_eq_lem_3732 (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    deg_ne_lem p (absDef_130 n k τ) a = (IsWittSubspaceLePred124 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [deg_ne_lem, IsWittSubspaceLePred124, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : absDef_130 n k τ l = (absDef_346 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [absDef_130, absDef_346]
  simp only [val_iff_lem_160, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem witt_subspace_iff_lem_10 (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) (E : ℕ) :
    F ∈ IsSubmoduleAbsLePred p _ K (absDef_130 n k τ) E ↔ F ∈ IsSubmoduleAbsLePred12 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have h_closed_hyp_32 : {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n) | deg_ne_lem p (absDef_130 n k τ) a ≤ (E : ℝ)} =
      {a | IsWittSubspaceLePred124 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, matrix_linear_eq_lem_3732 p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold IsSubmoduleAbsLePred IsSubmoduleAbsLePred12
  rw [h_closed_hyp_32]

theorem matrix_linear_eq_lem_5172 (e : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) (he : e (absDef_12 n hn) = 0) (m : ℕ)
    (c : K) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 K n hn (monomial (e + Finsupp.single (absDef_12 n hn) m) c) = monomial e c := by
  have h1 : polynomial_rings_eq_of_mvpoly_poly_lem_1040 K n hn (X (absDef_12 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold polynomial_rings_eq_of_mvpoly_poly_lem_1040
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v core_arithmetic_eq_lem_15176 => ?_
  have hv' : v ≠ absDef_12 n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176) he
  simp [hv']

theorem matrix_linear_eq_lem_13246 {G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} (hG : G ∈ IsSubmoduleAbsLtPred p K n k τ N) :
    ConvexMeasureNs2026 p K n k hn τ N (polynomial_rings_eq_of_mvpoly_poly_lem_1040 K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, IsWittSubspaceLePred124 p n k τ b = N := fun b hb => by
    unfold IsSubmoduleAbsLtPred at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, sum_mem_lem_1268]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := matrix_linear_eq_lem_5530 p n k τ (b.erase (absDef_12 n hn)) (Finsupp.single (absDef_12 n hn) (b (absDef_12 n hn)))
  rw [Finsupp.erase_add_single, matrix_linear_prop_lem_1758, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (absDef_12 n hn) + Finsupp.single (absDef_12 n hn) (b (absDef_12 n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [matrix_linear_eq_lem_5172 K n hn _ Finsupp.erase_same, witt_subspace_eq_lem_50,
    show N - IsWittSubspaceLePred124 p n k τ (b.erase (absDef_12 n hn)) = b (absDef_12 n hn) by omega]

end

theorem matrix_linear_eq_lem_13122 : WittSubspaceHomNs := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact witt_subspace_eq_lem_2592 p K n k hn τ N N' hF hG
  · exact witt_subspace_prop_lem_134 p K n k hn τ N'
  · exact witt_subspace_eq_lem_2146 p K n k hn τ N F G
  · exact matrix_linear_eq_lem_600 p K n k hn τ N c F
  · exact witt_subspace_mem_of_supp_lem_4 p K n k hn τ N hF
  · exact witt_subspace_mem_lem_302 p K n k hn τ N d hF
  · exact matrix_linear_prop_lem_1878 p K n k hn τ N d hF
  · exact witt_subspace_iff_lem_10 p K n k hn τ F E
  · exact matrix_linear_eq_lem_13246 p K n k hn τ N hG

end Arithmetic2.E.WittSubspaceNs908

end

end
