module
public import Proofs.Derivation.DerivationMvpolyMatrix
import Proofs.Derivation.DerivationSubmoduleLinearMapEq3
import Proofs.NumberField.NumberFieldMvpolyMatrixEq25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs6717 (eq_of_derivation_lem_135 eq_of_derivation_lem_111 linear_map_eq_of_derivation_lem linearMapSumProdDef
  derivation_linear_map_lem sum_eq_of_linear_map_finset_lem)
open aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937 (aux_lem_530 aux_lem_585 sum_lem_4 aux_lem_14696 aux_sym_290 aux_eq_lem_77)

section Expansion
variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (F : Set K)

private def aux_decl_616 (k : ℕ) : Set K :=
  {y | ∃ n ≤ k, ∃ a : Fin n → Fin r, ∃ f ∈ F, y = aux_sym_133 (v ∘ a) f}

private def subringDef_40 (k : ℕ) : Subring K := Subring.closure (aux_decl_616 v F k)

private def linearMapDef_82 (m : ℕ) : AddSubgroup (K →ₗ[ℚ] K) :=
  AddSubgroup.closure
    {φ | ∃ n < m, ∃ a : Fin n → Fin r, ∃ κ ∈ subringDef_40 v F (m - n), φ = κ • aux_sym_133 (v ∘ a)}

private theorem aux_lem_4608 (b : Fin r) {n : ℕ} (a : Fin n → Fin r) :
    aux_sym_133 (v ∘ (Fin.cons b a : Fin (n + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ aux_sym_133 (v ∘ a) := by
  rw [eq_of_derivation_lem_135]
  simp [Function.comp_def]

private theorem aux_le_lem_7177 {k l : ℕ} (h : k ≤ l) : subringDef_40 v F k ≤ subringDef_40 v F l :=
  Subring.closure_mono fun _ ⟨n, hn, a, f, hf, hy⟩ => ⟨n, hn.trans h, a, f, hf, hy⟩

private theorem aux_mem_lem_2621 {f : K} (hf : f ∈ F) : f ∈ subringDef_40 v F 0 :=
  Subring.subset_closure ⟨0, le_rfl, Fin.elim0, f, hf, by rw [eq_of_derivation_lem_111]; rfl⟩

private theorem aux_mem_lem_399 (b : Fin r) {k : ℕ} {y : K} (hy : y ∈ subringDef_40 v F k) :
    v b y ∈ subringDef_40 v F (k + 1) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, f, hf, rfl⟩ := hx
    refine Subring.subset_closure ⟨n + 1, by omega, Fin.cons b a, f, hf, ?_⟩
    rw [aux_lem_4608]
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
    exact add_mem (mul_mem (aux_le_lem_7177 v F k.le_succ hx') hy)
      (mul_mem (aux_le_lem_7177 v F k.le_succ hy') hx)

private theorem derivation_linear_map_mem_lem (c : Fin r → K) (hc : ∀ b, c b ∈ subringDef_40 v F 0) {m : ℕ}
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ linearMapDef_82 v F m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ linearMapDef_82 v F (m + 1) := by
  induction hφ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hx
    rw [Derivation.coe_sum_linearMap, sum_eq_of_linear_map_finset_lem]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, linear_map_eq_of_derivation_lem, smul_add,
      smul_smul, smul_smul, ← aux_lem_4608]
    refine add_mem (AddSubgroup.subset_closure ⟨n, by omega, a, _, ?_, rfl⟩)
      (AddSubgroup.subset_closure ⟨n + 1, by omega, Fin.cons b a, _, ?_, rfl⟩)
    · refine mul_mem (aux_le_lem_7177 v F (Nat.zero_le _) (hc b)) ?_
      rw [show m + 1 - n = m - n + 1 by omega]
      exact aux_mem_lem_399 v F b hκ
    · refine mul_mem (aux_le_lem_7177 v F (Nat.zero_le _) (hc b)) ?_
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

private theorem linear_map_sum_mem_lem {h : K} (hh : h ∈ F) : ∀ (m : ℕ) (c : Fin m → Fin r → K),
    (∀ j b, c j b ∈ F) →
    (aux_sym_133 fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • linearMapSumProdDef v c ∈
      linearMapDef_82 v F m
  | 0, c, _ => by
    convert (linearMapDef_82 v F 0).zero_mem
    ext x
    simp [linearMapSumProdDef, eq_of_derivation_lem_111]
  | m + 1, c, hc => by
    have h1 := derivation_linear_map_mem_lem v F (c 0) (fun b => aux_mem_lem_2621 v F (hc 0 b))
      (linear_map_sum_mem_lem hh m (fun j => c j.succ) fun j b => hc _ _)
    rw [LinearMap.comp_sub, derivation_linear_map_lem] at h1
    have h2 : (∑ b, ∑ a : Fin m → Fin r,
        (c 0 b * v b (h * ∏ j, c j.succ (a j))) • (aux_sym_133 (v ∘ a) : K →ₗ[ℚ] K)) ∈
          linearMapDef_82 v F (m + 1) := by
      refine AddSubgroup.sum_mem _ fun b _ => AddSubgroup.sum_mem _ fun a _ =>
        AddSubgroup.subset_closure ⟨m, m.lt_succ_self, a, _, ?_, rfl⟩
      rw [show m + 1 - m = 0 + 1 by omega]
      refine mul_mem (aux_le_lem_7177 v F (Nat.zero_le _) (aux_mem_lem_2621 v F (hc 0 b)))
        (aux_mem_lem_399 v F b (mul_mem (aux_mem_lem_2621 v F hh) ?_))
      exact prod_mem fun j _ => aux_mem_lem_2621 v F (hc _ _)
    have hw : (aux_sym_133 fun j : Fin (m + 1) => ∑ b, c j b • v b) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ
          aux_sym_133 fun j : Fin m => ∑ b, c j.succ b • v b :=
      eq_of_derivation_lem_135 _
    rw [hw, LinearMap.comp_assoc]
    convert add_mem h1 h2 using 1
    abel

private theorem sum_prod_eq_lem_25 {m : ℕ} (c : Fin m → Fin r → K) (x : K) :
    linearMapSumProdDef v c x = ∑ a : Fin m → Fin r, (∏ j, c j (a j)) * aux_sym_133 (v ∘ a) x := by
  rw [linearMapSumProdDef, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

private theorem sum_eq_zero_of_linear_map_lem {τ : Type} [Fintype τ] (z : AuxStruct13 K ℚ) {m : ℕ} (x : τ → K)
    (y : τ → ℚ)
    (hS : subringDef_40 v F m ≤ z.A) (hx : ∀ n < m, ∀ (a : Fin n → Fin r) l, aux_sym_133 (v ∘ a) (x l) ∈ z.A)
    (hy : ∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (aux_sym_133 (v ∘ a) (x l)) = 0)
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ linearMapDef_82 v F m) :
    (∀ l, φ (x l) ∈ z.A) ∧ ∑ l, y l * z.val (φ (x l)) = 0 := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hφ
    have hκ' : κ ∈ z.A := hS (aux_le_lem_7177 v F (Nat.sub_le m n) hκ)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun l => mul_mem hκ' (hx n hn a l), ?_⟩
    simp_rw [aux_lem_585 z hκ' (hx n hn a _)]
    rw [show ∑ l, y l * (z.val κ * z.val (aux_sym_133 (v ∘ a) (x l))) =
        z.val κ * ∑ l, y l * z.val (aux_sym_133 (v ∘ a) (x l)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring, hy n hn a, mul_zero]
  | zero => simp [aux_sym_290]
  | add φ ψ _ _ hφ hψ =>
    simp only [LinearMap.add_apply]
    refine ⟨fun l => add_mem (hφ.1 l) (hψ.1 l), ?_⟩
    simp_rw [aux_lem_530 z (hφ.1 _) (hψ.1 _), mul_add]
    rw [Finset.sum_add_distrib, hφ.2, hψ.2, add_zero]
  | neg φ _ hφ =>
    simp only [LinearMap.neg_apply]
    refine ⟨fun l => neg_mem (hφ.1 l), ?_⟩
    simp_rw [aux_eq_lem_77 z (hφ.1 _), mul_neg]
    rw [Finset.sum_neg_distrib, hφ.2, neg_zero]

end Expansion

theorem aux_lem_5315 : derivationSumProdDef := by
  intro K τ _ _ _ z r m v c h x y hA hy
  classical
  set F : Set K := insert h (Set.range fun p : Fin m × Fin r => c p.1 p.2)
  have hF : ∀ f ∈ F, ∀ n ≤ m, ∀ a : Fin n → Fin r, aux_sym_133 (v ∘ a) f ∈ z.A := by
    rintro f (rfl | ⟨⟨j, b⟩, rfl⟩) n hn a
    · exact (hA n hn a).1
    · exact (hA n hn a).2.1 j b
  have hS : subringDef_40 v F m ≤ z.A := by
    refine (Subring.closure_le).2 ?_
    rintro _ ⟨n, hn, a, f, hf, rfl⟩
    exact hF f hf n hn a
  have h_step_14696 : ∀ f ∈ F, f ∈ z.A := fun f hf => by
    simpa [eq_of_derivation_lem_111] using hF f hf 0 (Nat.zero_le m) Fin.elim0
  have hxA : ∀ n ≤ m, ∀ (a : Fin n → Fin r) l, aux_sym_133 (v ∘ a) (x l) ∈ z.A :=
    fun n hn a => (hA n hn a).2.2
  have aux_sym_8976 := sum_eq_zero_of_linear_map_lem v F z x y hS (fun n hn => hxA n hn.le) hy
    (linear_map_sum_mem_lem v F (Set.mem_insert h _) m c fun j b => Or.inr ⟨(j, b), rfl⟩)
  have aux_sym_1977 : h ∈ z.A := h_step_14696 h (Set.mem_insert h _)
  have h_step_54585 : ∀ j b, c j b ∈ z.A := fun j b => h_step_14696 _ (Or.inr ⟨(j, b), rfl⟩)
  have h_step_13420 : ∀ a : Fin m → Fin r, ∏ j, c j (a j) ∈ z.A := fun a => prod_mem fun j _ => h_step_54585 _ _
  have h_step_32148 : ∀ l, linearMapSumProdDef v c (x l) ∈ z.A := fun l => by
    rw [sum_prod_eq_lem_25]
    exact sum_mem fun a _ => mul_mem (h_step_13420 a) (hxA m le_rfl a l)
  have h_step_5315 : ∀ l, z.val (linearMapSumProdDef v c (x l)) =
      ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * z.val (aux_sym_133 (v ∘ a) (x l)) := fun l => by
    rw [sum_prod_eq_lem_25]
    rw [sum_lem_4 z _ _ fun a _ => mul_mem (h_step_13420 a) (hxA m le_rfl a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aux_lem_585 z (h_step_13420 a) (hxA m le_rfl a l), aux_lem_14696 z _ _ fun j _ => h_step_54585 _ _]
  have hsplit : ∀ l, (aux_sym_133 fun j => ∑ b, c j b • v b) (h * x l) =
      ((aux_sym_133 fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • linearMapSumProdDef v c) (x l) +
        h * linearMapSumProdDef v c (x l) := fun l => by
    simp
  calc ∑ l, y l * z.val ((aux_sym_133 fun j => ∑ b, c j b • v b) (h * x l))
      = ∑ l, y l * z.val (((aux_sym_133 fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h -
          h • linearMapSumProdDef v c) (x l)) + ∑ l, y l * (z.val h * z.val (linearMapSumProdDef v c (x l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsplit l, aux_lem_530 z (aux_sym_8976.1 l) (mul_mem aux_sym_1977 (h_step_32148 l)), aux_lem_585 z aux_sym_1977 (h_step_32148 l), mul_add]
    _ = z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) *
          ∑ l, y l * z.val (aux_sym_133 (v ∘ a) (x l)) := by
        rw [aux_sym_8976.2, zero_add]
        simp_rw [h_step_5315, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        ring

end aux_sym_5167.V.AuxNs1934.AuxNs5464
