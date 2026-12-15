module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem combinatorics_graph_eq_zero_of_sum_lem_10 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure CombinatoricsGraphNs576 (G : CoreArithmeticNs506 M) (ε : ℤ) (U : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (u : K → M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  core_arithmetic_eq_lem_17920 : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem CoreArithmeticNs3906.combinatorics_graph_prop_lem_512 (S : CoreArithmeticNs3906 M) : CombinatoricsGraphNs576 S.toCoreArithmeticNs506 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.deriv_deg_exists_of_mvpoly_poly_lem]
  core_arithmetic_eq_lem_17920 α i l := by rw [one_mul, S.prop_fld_850]
  off α i j h := S.complex_analytic_eventually_lem_36 α i j (by omega)
  add := S.witt_subspace_eq_lem_1476

theorem CoreArithmeticNs3906.combinatorics_graph_prop_lem_416 (S : CoreArithmeticNs3906 M) : CombinatoricsGraphNs576 S.toCoreArithmeticNs506 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.zmod_eq_zero_lem_82
  deg i l := by simpa using S.prop_fld_990 (i + -1 * l) l
  core_arithmetic_eq_lem_17920 α i l := by simpa using S.prop_fld_1746 α (i + -1 * l) l
  off α i j h := S.prop_fld_738 α i j (by omega)
  add := S.prop_fld_730

namespace CombinatoricsGraphNs576
variable {G : CoreArithmeticNs506 M} {ε : ℤ} {U : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282} {u : K → M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : CombinatoricsGraphNs576 G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | IsSumExistsPred28
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg IsSumExistsPred28]
    rcases h.sign with rfl | rfl <;> ring

theorem prod_eq_lem_8 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.core_arithmetic_eq_lem_17920 α i 0

theorem convex_measure_eq_lem_6856 : u 0 = 1 := by
  refine G.core_arithmetic_eq_lem_23022 fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.matrix_linear_eq_zero_lem_1342 i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.prod_eq_lem_8, G.idem]
    · rw [h.core_arithmetic_eq_lem_17920, zero_pow l.succ_ne_zero, zero_smul, G.matrix_linear_eq_zero_lem_1342]
      rcases h.sign with rfl | rfl <;> omega

def tensor_liouville_prop_lem_2 (α : K) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.convex_measure_eq_lem_6856]
  inv_val := by rw [← h.add, neg_add_cancel, h.convex_measure_eq_lem_6856]

theorem combinatorics_graph_eq_lem_2092 (α β : K) : h.tensor_liouville_prop_lem_2 (α + β) = h.tensor_liouville_prop_lem_2 α * h.tensor_liouville_prop_lem_2 β := Units.ext (h.add α β)

theorem combinatorics_graph_eq_lem_5016 : h.tensor_liouville_prop_lem_2 0 = 1 := Units.ext h.convex_measure_eq_lem_6856

theorem combinatorics_graph_eq_lem_2856 (α : K) : h.tensor_liouville_prop_lem_2 (-α) = (h.tensor_liouville_prop_lem_2 α)⁻¹ := Units.ext rfl

theorem combinatorics_graph_eq_lem_2974 {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.polynomial_rings_eq_lem_74 τ * u (α * t) = u α * G.polynomial_rings_eq_lem_74 τ := by
  refine G.core_arithmetic_eq_lem_23022 fun i j => ?_
  rw [G.core_arithmetic_eq_lem_5022, G.core_arithmetic_eq_lem_1456]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.core_arithmetic_eq_lem_17920, h.core_arithmetic_eq_lem_17920, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem artin_galois_exists_of_submodule_lem {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.convex_measure_prop_lem_908 (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.mvpoly_poly_eq_lem_20 T
  · rw [h.core_arithmetic_eq_lem_17920]
    exact ((hU l).mul (hπ _)).smul _

theorem sum_mem_lem_1478 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.supp_sum_mem_lem_2 ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.core_arithmetic_eq_lem_17920, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.core_arithmetic_eq_lem_17920, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.convex_measure_eq_lem_644 fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := combinatorics_graph_eq_zero_of_sum_lem_10 (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.sum_mem_lem_1478 α 1 i (l + m)
    rw [← h.add, h.core_arithmetic_eq_lem_17920, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem combinatorics_graph_mem_lem_184 (s : Set ℤ) :
    ⨆ i, ((G.abelianHeightsDef_4 s).matrixLinearDef_58 (u 1)).matrixLinearDef_58 (G.π i) = ⨆ l ∈ s, ⨆ m, IsSubmoduleAbsExistsPred2 (U m * G.π l) := by
  simp only [← Sub.matrix_linear_eq_lem_2128]
  simp only [G.core_arithmetic_le_lem_1948]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, core_arithmetic_eq_lem_24874]
      exact bot_le
    · rw [h.core_arithmetic_eq_lem_17920]
      exact (core_arithmetic_le_lem_5346 _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => IsSubmoduleAbsExistsPred2 (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.core_arithmetic_eq_lem_17920, one_pow, one_smul]

theorem combinatorics_graph_mem_lem_148 [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, IsSubmoduleAbsExistsPred2 (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, IsSubmoduleAbsExistsPred2 (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, IsSubmoduleAbsExistsPred2 (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, IsSubmoduleAbsExistsPred2 (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => IsSubmoduleAbsExistsPred2 (U m * G.π l)) m)
  simp only [Stab, ConvexMeasureNs826.core_arithmetic_eq_lem_25566, ← convex_measure_le_lem_2714]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.sum_mem_lem_870]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, core_arithmetic_eq_lem_24874]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (core_arithmetic_le_lem_5346 _ _).trans (le l hl _)
end CombinatoricsGraphNs576
end PlacedTensorLiouville.MatrixLinearNs370
