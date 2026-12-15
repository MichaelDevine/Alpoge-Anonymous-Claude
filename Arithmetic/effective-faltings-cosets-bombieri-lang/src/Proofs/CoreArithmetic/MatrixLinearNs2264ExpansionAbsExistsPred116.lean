module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
import Proofs.MatrixLinear.PolynomialRingsWeightedNMatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.PolynomialRingsWeightedNs (matrix_linear_eq_lem_2640 matrix_linear_lt_lem_74 matrix_linear_eq_lem_5080 sumProdDef_6
  sum_prod_eq_lem_100 sum_mem_lem_24)
open Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714 (artin_galois_mem_lem_22 artin_galois_mem_lem_24 sum_mem_lem_4 prod_mem_lem_162 artin_galois_eq_zero_lem_6 artin_galois_mem_lem_6)

section Expansion
variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (F : Set K)

private def IsAbsExistsPred116 (k : ℕ) : Set K :=
  {y | ∃ n ≤ k, ∃ a : Fin n → Fin r, ∃ f ∈ F, y = abs_sum_exists_of_deg_lem (v ∘ a) f}

private def coreArithmeticDef_2778 (k : ℕ) : Subring K := Subring.closure (IsAbsExistsPred116 v F k)

private def IsAbsExistsPred222 (m : ℕ) : AddSubgroup (K →ₗ[ℚ] K) :=
  AddSubgroup.closure
    {φ | ∃ n < m, ∃ a : Fin n → Fin r, ∃ κ ∈ coreArithmeticDef_2778 v F (m - n), φ = κ • abs_sum_exists_of_deg_lem (v ∘ a)}

private theorem matrix_linear_prop_lem_332 (b : Fin r) {n : ℕ} (a : Fin n → Fin r) :
    abs_sum_exists_of_deg_lem (v ∘ (Fin.cons b a : Fin (n + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ abs_sum_exists_of_deg_lem (v ∘ a) := by
  rw [matrix_linear_eq_lem_2640]
  simp [Function.comp_def]

private theorem core_arithmetic_le_lem_4618 {k l : ℕ} (h : k ≤ l) : coreArithmeticDef_2778 v F k ≤ coreArithmeticDef_2778 v F l :=
  Subring.closure_mono fun _ ⟨n, hn, a, f, hf, hy⟩ => ⟨n, hn.trans h, a, f, hf, hy⟩

private theorem core_arithmetic_mem_lem_1246 {f : K} (hf : f ∈ F) : f ∈ coreArithmeticDef_2778 v F 0 :=
  Subring.subset_closure ⟨0, le_rfl, Fin.elim0, f, hf, by rw [matrix_linear_lt_lem_74]; rfl⟩

private theorem core_arithmetic_mem_lem_214 (b : Fin r) {k : ℕ} {y : K} (hy : y ∈ coreArithmeticDef_2778 v F k) :
    v b y ∈ coreArithmeticDef_2778 v F (k + 1) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, f, hf, rfl⟩ := hx
    refine Subring.subset_closure ⟨n + 1, by omega, Fin.cons b a, f, hf, ?_⟩
    rw [matrix_linear_prop_lem_332]
    rfl
  | zero => simp
  | one => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (core_arithmetic_le_lem_4618 v F k.le_succ hx') hy)
      (mul_mem (core_arithmetic_le_lem_4618 v F k.le_succ hy') hx)

private theorem sum_mem_lem_1536 (c : Fin r → K) (hc : ∀ b, c b ∈ coreArithmeticDef_2778 v F 0) {m : ℕ}
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ IsAbsExistsPred222 v F m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ IsAbsExistsPred222 v F (m + 1) := by
  induction hφ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hx
    rw [Derivation.coe_sum_linearMap, sum_mem_lem_24]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, matrix_linear_eq_lem_5080, smul_add,
      smul_smul, smul_smul, ← matrix_linear_prop_lem_332]
    refine add_mem (AddSubgroup.subset_closure ⟨n, by omega, a, _, ?_, rfl⟩)
      (AddSubgroup.subset_closure ⟨n + 1, by omega, Fin.cons b a, _, ?_, rfl⟩)
    · refine mul_mem (core_arithmetic_le_lem_4618 v F (Nat.zero_le _) (hc b)) ?_
      rw [show m + 1 - n = m - n + 1 by omega]
      exact core_arithmetic_mem_lem_214 v F b hκ
    · refine mul_mem (core_arithmetic_le_lem_4618 v F (Nat.zero_le _) (hc b)) ?_
      rwa [show m + 1 - (n + 1) = m - n by omega]
  | zero =>
    rw [LinearMap.comp_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [LinearMap.comp_neg]
    exact neg_mem hx

private theorem abs_sum_mem_lem_18 {h : K} (hh : h ∈ F) : ∀ (m : ℕ) (c : Fin m → Fin r → K),
    (∀ j b, c j b ∈ F) →
    (abs_sum_exists_of_deg_lem fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • sumProdDef_6 v c ∈
      IsAbsExistsPred222 v F m
  | 0, c, _ => by
    convert (IsAbsExistsPred222 v F 0).zero_mem
    ext x
    simp [sumProdDef_6, matrix_linear_lt_lem_74]
  | m + 1, c, hc => by
    have h1 := sum_mem_lem_1536 v F (c 0) (fun b => core_arithmetic_mem_lem_1246 v F (hc 0 b))
      (abs_sum_mem_lem_18 hh m (fun j => c j.succ) fun j b => hc _ _)
    rw [LinearMap.comp_sub, sum_prod_eq_lem_100] at h1
    have h2 : (∑ b, ∑ a : Fin m → Fin r,
        (c 0 b * v b (h * ∏ j, c j.succ (a j))) • (abs_sum_exists_of_deg_lem (v ∘ a) : K →ₗ[ℚ] K)) ∈
          IsAbsExistsPred222 v F (m + 1) := by
      refine AddSubgroup.sum_mem _ fun b _ => AddSubgroup.sum_mem _ fun a _ =>
        AddSubgroup.subset_closure ⟨m, m.lt_succ_self, a, _, ?_, rfl⟩
      rw [show m + 1 - m = 0 + 1 by omega]
      refine mul_mem (core_arithmetic_le_lem_4618 v F (Nat.zero_le _) (core_arithmetic_mem_lem_1246 v F (hc 0 b)))
        (core_arithmetic_mem_lem_214 v F b (mul_mem (core_arithmetic_mem_lem_1246 v F hh) ?_))
      exact prod_mem fun j _ => core_arithmetic_mem_lem_1246 v F (hc _ _)
    have hw : (abs_sum_exists_of_deg_lem fun j : Fin (m + 1) => ∑ b, c j b • v b) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ
          abs_sum_exists_of_deg_lem fun j : Fin m => ∑ b, c j.succ b • v b :=
      matrix_linear_eq_lem_2640 _
    rw [hw, LinearMap.comp_assoc]
    convert add_mem h1 h2 using 1
    abel

private theorem prod_prop_of_sum_lem_26 {m : ℕ} (c : Fin m → Fin r → K) (x : K) :
    sumProdDef_6 v c x = ∑ a : Fin m → Fin r, (∏ j, c j (a j)) * abs_sum_exists_of_deg_lem (v ∘ a) x := by
  rw [sumProdDef_6, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

private theorem sum_eq_zero_lem_164 {τ : Type} [Fintype τ] (z : CoreArithmeticNs62 K ℚ) {m : ℕ} (x : τ → K)
    (y : τ → ℚ)
    (hS : coreArithmeticDef_2778 v F m ≤ z.A) (hx : ∀ n < m, ∀ (a : Fin n → Fin r) l, abs_sum_exists_of_deg_lem (v ∘ a) (x l) ∈ z.A)
    (hy : ∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (abs_sum_exists_of_deg_lem (v ∘ a) (x l)) = 0)
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ IsAbsExistsPred222 v F m) :
    (∀ l, φ (x l) ∈ z.A) ∧ ∑ l, y l * z.val (φ (x l)) = 0 := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hφ
    have hκ' : κ ∈ z.A := hS (core_arithmetic_le_lem_4618 v F (Nat.sub_le m n) hκ)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun l => mul_mem hκ' (hx n hn a l), ?_⟩
    simp_rw [artin_galois_mem_lem_24 z hκ' (hx n hn a _)]
    rw [show ∑ l, y l * (z.val κ * z.val (abs_sum_exists_of_deg_lem (v ∘ a) (x l))) =
        z.val κ * ∑ l, y l * z.val (abs_sum_exists_of_deg_lem (v ∘ a) (x l)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring, hy n hn a, mul_zero]
  | zero => simp [artin_galois_eq_zero_lem_6]
  | add φ ψ _ _ hφ hψ =>
    simp only [LinearMap.add_apply]
    refine ⟨fun l => add_mem (hφ.1 l) (hψ.1 l), ?_⟩
    simp_rw [artin_galois_mem_lem_22 z (hφ.1 _) (hψ.1 _), mul_add]
    rw [Finset.sum_add_distrib, hφ.2, hψ.2, add_zero]
  | neg φ _ hφ =>
    simp only [LinearMap.neg_apply]
    refine ⟨fun l => neg_mem (hφ.1 l), ?_⟩
    simp_rw [artin_galois_mem_lem_6 z (hφ.1 _), mul_neg]
    rw [Finset.sum_neg_distrib, hφ.2, neg_zero]

end Expansion

theorem core_arithmetic_eq_lem_4078 : SumStruct36 := by
  intro K τ _ _ _ z r m v c h x y hA hy
  classical
  set F : Set K := insert h (Set.range fun p : Fin m × Fin r => c p.1 p.2)
  have hF : ∀ f ∈ F, ∀ n ≤ m, ∀ a : Fin n → Fin r, abs_sum_exists_of_deg_lem (v ∘ a) f ∈ z.A := by
    rintro f (rfl | ⟨⟨j, b⟩, rfl⟩) n hn a
    · exact (hA n hn a).1
    · exact (hA n hn a).2.1 j b
  have hS : coreArithmeticDef_2778 v F m ≤ z.A := by
    refine (Subring.closure_le).2 ?_
    rintro _ ⟨n, hn, a, f, hf, rfl⟩
    exact hF f hf n hn a
  have h_mem_hyp_1190 : ∀ f ∈ F, f ∈ z.A := fun f hf => by
    simpa [matrix_linear_lt_lem_74] using hF f hf 0 (Nat.zero_le m) Fin.elim0
  have hxA : ∀ n ≤ m, ∀ (a : Fin n → Fin r) l, abs_sum_exists_of_deg_lem (v ∘ a) (x l) ∈ z.A :=
    fun n hn a => (hA n hn a).2.2
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := sum_eq_zero_lem_164 v F z x y hS (fun n hn => hxA n hn.le) hy
    (abs_sum_mem_lem_18 v F (Set.mem_insert h _) m c fun j b => Or.inr ⟨(j, b), rfl⟩)
  have abelianHeightsDef_168 : h ∈ z.A := h_mem_hyp_1190 h (Set.mem_insert h _)
  have h_step_hyp_61688 : ∀ j b, c j b ∈ z.A := fun j b => h_mem_hyp_1190 _ (Or.inr ⟨(j, b), rfl⟩)
  have h_step_hyp_15192 : ∀ a : Fin m → Fin r, ∏ j, c j (a j) ∈ z.A := fun a => prod_mem fun j _ => h_step_hyp_61688 _ _
  have h_step_hyp_36432 : ∀ l, sumProdDef_6 v c (x l) ∈ z.A := fun l => by
    rw [prod_prop_of_sum_lem_26]
    exact sum_mem fun a _ => mul_mem (h_step_hyp_15192 a) (hxA m le_rfl a l)
  have h_step_hyp_6092 : ∀ l, z.val (sumProdDef_6 v c (x l)) =
      ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * z.val (abs_sum_exists_of_deg_lem (v ∘ a) (x l)) := fun l => by
    rw [prod_prop_of_sum_lem_26]
    rw [sum_mem_lem_4 z _ _ fun a _ => mul_mem (h_step_hyp_15192 a) (hxA m le_rfl a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [artin_galois_mem_lem_24 z (h_step_hyp_15192 a) (hxA m le_rfl a l), prod_mem_lem_162 z _ _ fun j _ => h_step_hyp_61688 _ _]
  have hsplit : ∀ l, (abs_sum_exists_of_deg_lem fun j => ∑ b, c j b • v b) (h * x l) =
      ((abs_sum_exists_of_deg_lem fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • sumProdDef_6 v c) (x l) +
        h * sumProdDef_6 v c (x l) := fun l => by
    simp
  calc ∑ l, y l * z.val ((abs_sum_exists_of_deg_lem fun j => ∑ b, c j b • v b) (h * x l))
      = ∑ l, y l * z.val (((abs_sum_exists_of_deg_lem fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h -
          h • sumProdDef_6 v c) (x l)) + ∑ l, y l * (z.val h * z.val (sumProdDef_6 v c (x l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsplit l, artin_galois_mem_lem_22 z (polynomial_rings_le_of_mvpoly_poly_lem_152.1 l) (mul_mem abelianHeightsDef_168 (h_step_hyp_36432 l)), artin_galois_mem_lem_24 z abelianHeightsDef_168 (h_step_hyp_36432 l), mul_add]
    _ = z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) *
          ∑ l, y l * z.val (abs_sum_exists_of_deg_lem (v ∘ a) (x l)) := by
        rw [polynomial_rings_le_of_mvpoly_poly_lem_152.2, zero_add]
        simp_rw [h_step_hyp_6092, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        ring

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
