module
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs6717

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem eq_of_derivation_lem_135 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) :
    aux_sym_133 u = (u 0 : K →ₗ[ℚ] K) ∘ₗ aux_sym_133 fun j => u j.succ := by
  simp only [aux_sym_133, List.ofFn_succ, List.prod_cons]
  rfl

theorem eq_of_derivation_lem_111 (u : Fin 0 → Derivation ℚ K K) : aux_sym_133 u = LinearMap.id := by
  simp only [aux_sym_133, List.ofFn_zero, List.prod_nil]
  rfl

theorem aux_mem_lem_791 {m j : ℕ} (h : j < m) (a : Fin j → Fin r) : aux_sym_133 (v ∘ a) ∈ derivationSubmoduleLinearMapDef v m :=
  Submodule.subset_span ⟨j, h, a, rfl⟩

theorem aux_le_lem_4249 {m n : ℕ} (h : m ≤ n) : derivationSubmoduleLinearMapDef v m ≤ derivationSubmoduleLinearMapDef v n :=
  Submodule.span_mono fun _ ⟨j, hj, a, ha⟩ => ⟨j, hj.trans_le h, a, ha⟩

theorem linear_map_eq_of_derivation_lem (D : Derivation ℚ K K) (k : K) (φ : K →ₗ[ℚ] K) :
    (D : K →ₗ[ℚ] K) ∘ₗ (k • φ) = D k • φ + k • ((D : K →ₗ[ℚ] K) ∘ₗ φ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul]
  ring

theorem linear_map_mem_lem_5 (b : Fin r) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ derivationSubmoduleLinearMapDef v m) :
    (v b : K →ₗ[ℚ] K) ∘ₗ φ ∈ derivationSubmoduleLinearMapDef v (m + 1) := by
  unfold derivationSubmoduleLinearMapDef at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    have h : aux_sym_133 (v ∘ (Fin.cons b a : Fin (j + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ aux_sym_133 (v ∘ a) := by
      rw [eq_of_derivation_lem_135]
      simp [Function.comp_def]
    rw [← h]
    exact aux_mem_lem_791 v (Nat.succ_lt_succ hj) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | smul k x hx ihx =>
    rw [linear_map_eq_of_derivation_lem]
    exact add_mem (Submodule.smul_mem _ _ (aux_le_lem_4249 v m.le_succ hx)) (Submodule.smul_mem _ _ ihx)

theorem sum_eq_of_linear_map_finset_lem {ι : Type} (s : Finset ι) (f : ι → K →ₗ[ℚ] K) (φ : K →ₗ[ℚ] K) :
    (∑ i ∈ s, f i) ∘ₗ φ = ∑ i ∈ s, f i ∘ₗ φ := by
  ext x
  simp [LinearMap.sum_apply]

theorem sum_lem_227 {ι : Type} (s : Finset ι) (φ : K →ₗ[ℚ] K) (f : ι → K →ₗ[ℚ] K) :
    φ ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

theorem derivation_linear_map_mem_lem_2 (c : Fin r → K) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ derivationSubmoduleLinearMapDef v m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ derivationSubmoduleLinearMapDef v (m + 1) := by
  rw [Derivation.coe_sum_linearMap, sum_eq_of_linear_map_finset_lem]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp]
  exact Submodule.smul_mem _ _ (linear_map_mem_lem_5 v b hφ)

def linearMapSumProdDef {m : ℕ} (c : Fin m → Fin r → K) : K →ₗ[ℚ] K :=
  ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (aux_sym_133 (v ∘ a) : K →ₗ[ℚ] K)

theorem linear_map_sum_eq_lem_2 {m : ℕ} (c : Fin (m + 1) → Fin r → K) :
    linearMapSumProdDef v c = ∑ b, ∑ a : Fin m → Fin r,
      (c 0 b * ∏ j, c j.succ (a j)) • ((v b : K →ₗ[ℚ] K) ∘ₗ aux_sym_133 (v ∘ a)) := by
  rw [linearMapSumProdDef, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succ, eq_of_derivation_lem_135]
  simp [Function.comp_def]

theorem derivation_linear_map_lem {m : ℕ} (c : Fin (m + 1) → Fin r → K) (g : K) :
    ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ (g • linearMapSumProdDef v fun j => c j.succ) =
      (∑ b, ∑ a : Fin m → Fin r, (c 0 b * v b (g * ∏ j, c j.succ (a j))) • (aux_sym_133 (v ∘ a) : K →ₗ[ℚ] K)) +
        g • linearMapSumProdDef v c := by
  rw [linear_map_sum_eq_lem_2, linearMapSumProdDef, Derivation.coe_sum_linearMap, sum_eq_of_linear_map_finset_lem]
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_lem_227, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_comp, smul_smul, linear_map_eq_of_derivation_lem]
  module

end aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs6717

namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs6717

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem linear_map_sum_mem_lem_2 (m : ℕ) (c : Fin m → Fin r → K) (g : K) :
    (aux_sym_133 fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g - g • linearMapSumProdDef v c ∈ derivationSubmoduleLinearMapDef v m := by
  induction m with
  | zero =>
    convert (derivationSubmoduleLinearMapDef v 0).zero_mem
    ext x
    simp [linearMapSumProdDef, eq_of_derivation_lem_111]
  | succ m ih =>
    have h := add_mem (derivation_linear_map_mem_lem_2 v (c 0) (ih (fun j => c j.succ)))
      (Submodule.sum_mem (derivationSubmoduleLinearMapDef v (m + 1)) fun b (_ : b ∈ Finset.univ) =>
        Submodule.sum_mem _ fun (a : Fin m → Fin r) (_ : a ∈ Finset.univ) =>
        Submodule.smul_mem _ (c 0 b * v b (g * ∏ j, c j.succ (a j))) (aux_mem_lem_791 v m.lt_succ_self a))
    beta_reduce at h
    rw [LinearMap.comp_sub, derivation_linear_map_lem] at h
    have hw : (aux_sym_133 fun j : Fin (m + 1) => ∑ a, c j a • v a) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ aux_sym_133 fun j : Fin m => ∑ a, c j.succ a • v a :=
      eq_of_derivation_lem_135 _
    rw [hw, LinearMap.comp_assoc]
    convert h using 1
    abel

end aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs6717

namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464

theorem aux_lem_574 : auxDef_14247 := fun _ _ _ _ m v c g => AuxNs6717.linear_map_sum_mem_lem_2 v m c g

end aux_sym_5167.V.aux_sym_6479.AuxNs5464
