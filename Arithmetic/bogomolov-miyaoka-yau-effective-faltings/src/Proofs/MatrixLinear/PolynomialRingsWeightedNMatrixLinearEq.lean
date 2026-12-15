module
public import Proofs.MatrixLinear.MatrixLinearNs2264AbsSumExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.PolynomialRingsWeightedNs

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem matrix_linear_eq_lem_2640 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) :
    abs_sum_exists_of_deg_lem u = (u 0 : K →ₗ[ℚ] K) ∘ₗ abs_sum_exists_of_deg_lem fun j => u j.succ := by
  simp only [abs_sum_exists_of_deg_lem, List.ofFn_succ, List.prod_cons]
  rfl

theorem matrix_linear_lt_lem_74 (u : Fin 0 → Derivation ℚ K K) : abs_sum_exists_of_deg_lem u = LinearMap.id := by
  simp only [abs_sum_exists_of_deg_lem, List.ofFn_zero, List.prod_nil]
  rfl

theorem submodule_le_lem_80 {m j : ℕ} (h : j < m) (a : Fin j → Fin r) : abs_sum_exists_of_deg_lem (v ∘ a) ∈ IsSubmoduleAbsExistsPred6 v m :=
  Submodule.subset_span ⟨j, h, a, rfl⟩

theorem submodule_le_lem_116 {m n : ℕ} (h : m ≤ n) : IsSubmoduleAbsExistsPred6 v m ≤ IsSubmoduleAbsExistsPred6 v n :=
  Submodule.span_mono fun _ ⟨j, hj, a, ha⟩ => ⟨j, hj.trans_le h, a, ha⟩

theorem matrix_linear_eq_lem_5080 (D : Derivation ℚ K K) (k : K) (φ : K →ₗ[ℚ] K) :
    (D : K →ₗ[ℚ] K) ∘ₗ (k • φ) = D k • φ + k • ((D : K →ₗ[ℚ] K) ∘ₗ φ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul]
  ring

theorem matrix_linear_mem_lem_1088 (b : Fin r) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ IsSubmoduleAbsExistsPred6 v m) :
    (v b : K →ₗ[ℚ] K) ∘ₗ φ ∈ IsSubmoduleAbsExistsPred6 v (m + 1) := by
  unfold IsSubmoduleAbsExistsPred6 at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    have h : abs_sum_exists_of_deg_lem (v ∘ (Fin.cons b a : Fin (j + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ abs_sum_exists_of_deg_lem (v ∘ a) := by
      rw [matrix_linear_eq_lem_2640]
      simp [Function.comp_def]
    rw [← h]
    exact submodule_le_lem_80 v (Nat.succ_lt_succ hj) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | smul k x hx ihx =>
    rw [matrix_linear_eq_lem_5080]
    exact add_mem (Submodule.smul_mem _ _ (submodule_le_lem_116 v m.le_succ hx)) (Submodule.smul_mem _ _ ihx)

theorem sum_mem_lem_24 {ι : Type} (s : Finset ι) (f : ι → K →ₗ[ℚ] K) (φ : K →ₗ[ℚ] K) :
    (∑ i ∈ s, f i) ∘ₗ φ = ∑ i ∈ s, f i ∘ₗ φ := by
  ext x
  simp [LinearMap.sum_apply]

theorem sum_mem_lem_1866 {ι : Type} (s : Finset ι) (φ : K →ₗ[ℚ] K) (f : ι → K →ₗ[ℚ] K) :
    φ ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

theorem sum_mem_lem_1550 (c : Fin r → K) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ IsSubmoduleAbsExistsPred6 v m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ IsSubmoduleAbsExistsPred6 v (m + 1) := by
  rw [Derivation.coe_sum_linearMap, sum_mem_lem_24]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp]
  exact Submodule.smul_mem _ _ (matrix_linear_mem_lem_1088 v b hφ)

def sumProdDef_6 {m : ℕ} (c : Fin m → Fin r → K) : K →ₗ[ℚ] K :=
  ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (abs_sum_exists_of_deg_lem (v ∘ a) : K →ₗ[ℚ] K)

theorem prod_prop_of_sum_lem_20 {m : ℕ} (c : Fin (m + 1) → Fin r → K) :
    sumProdDef_6 v c = ∑ b, ∑ a : Fin m → Fin r,
      (c 0 b * ∏ j, c j.succ (a j)) • ((v b : K →ₗ[ℚ] K) ∘ₗ abs_sum_exists_of_deg_lem (v ∘ a)) := by
  rw [sumProdDef_6, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succ, matrix_linear_eq_lem_2640]
  simp [Function.comp_def]

theorem sum_prod_eq_lem_100 {m : ℕ} (c : Fin (m + 1) → Fin r → K) (g : K) :
    ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ (g • sumProdDef_6 v fun j => c j.succ) =
      (∑ b, ∑ a : Fin m → Fin r, (c 0 b * v b (g * ∏ j, c j.succ (a j))) • (abs_sum_exists_of_deg_lem (v ∘ a) : K →ₗ[ℚ] K)) +
        g • sumProdDef_6 v c := by
  rw [prod_prop_of_sum_lem_20, sumProdDef_6, Derivation.coe_sum_linearMap, sum_mem_lem_24]
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_mem_lem_1866, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_comp, smul_smul, matrix_linear_eq_lem_5080]
  module

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.PolynomialRingsWeightedNs

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.PolynomialRingsWeightedNs

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem sum_mem_lem_1874 (m : ℕ) (c : Fin m → Fin r → K) (g : K) :
    (abs_sum_exists_of_deg_lem fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g - g • sumProdDef_6 v c ∈ IsSubmoduleAbsExistsPred6 v m := by
  induction m with
  | zero =>
    convert (IsSubmoduleAbsExistsPred6 v 0).zero_mem
    ext x
    simp [sumProdDef_6, matrix_linear_lt_lem_74]
  | succ m ih =>
    have h := add_mem (sum_mem_lem_1550 v (c 0) (ih (fun j => c j.succ)))
      (Submodule.sum_mem (IsSubmoduleAbsExistsPred6 v (m + 1)) fun b (_ : b ∈ Finset.univ) =>
        Submodule.sum_mem _ fun (a : Fin m → Fin r) (_ : a ∈ Finset.univ) =>
        Submodule.smul_mem _ (c 0 b * v b (g * ∏ j, c j.succ (a j))) (submodule_le_lem_80 v m.lt_succ_self a))
    beta_reduce at h
    rw [LinearMap.comp_sub, sum_prod_eq_lem_100] at h
    have hw : (abs_sum_exists_of_deg_lem fun j : Fin (m + 1) => ∑ a, c j a • v a) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ abs_sum_exists_of_deg_lem fun j : Fin m => ∑ a, c j.succ a • v a :=
      matrix_linear_eq_lem_2640 _
    rw [hw, LinearMap.comp_assoc]
    convert h using 1
    abel

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.PolynomialRingsWeightedNs

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264

theorem core_arithmetic_eq_lem_286 : SumProdStruct22 := fun _ _ _ _ m v c g => PolynomialRingsWeightedNs.sum_mem_lem_1874 v m c g

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264
