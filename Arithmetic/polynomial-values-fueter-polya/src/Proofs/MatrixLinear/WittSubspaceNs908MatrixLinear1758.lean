import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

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

theorem coeff_sum_mem_of_supp_lem_16 (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) (S : Finset (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)))
    (hS : F.support ⊆ S) :
    ConvexMeasureNs2026 p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) (F.coeff a) := by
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
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2, add_zero] at ha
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
    ConvexMeasureNs2026 p K n k hn τ N (monomial b c) = monomial (b + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ b)) c := by
  classical
  rw [coeff_sum_mem_of_supp_lem_16 p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem matrix_linear_mem_of_supp_lem_4 (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) (S : Set (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)))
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
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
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
    show N + N' - (IsWittSubspaceLePred124 p n k τ a + IsWittSubspaceLePred124 p n k τ b) = (N - IsWittSubspaceLePred124 p n k τ a) + (N' - IsWittSubspaceLePred124 p n k τ b) by omega,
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
    deg_ne_lem p ω (a + Finsupp.single (absDef_12 n hn) m) = deg_ne_lem p ω a + m * (ω coreArithmeticDef_1746 * val_iff_lem_160 p (absDef_12 (ι := ι) (φ := φ) (s := s) n hn)) := by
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

theorem matrix_linear_eq_lem_5172 (e : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) (he : e (absDef_12 n hn) = 0) (m : ℕ) (c : K) :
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
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_, fun E => ?_,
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
