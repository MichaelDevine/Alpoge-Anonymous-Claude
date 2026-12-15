module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticLePart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem combinatorics_graph_eq_zero_of_sum_lem_10 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ => ?_
  have hp : ∑ k ∈ Finset.range n, Polynomial.C (φ (c k)) * Polynomial.X ^ k = 0 := Polynomial.funext fun α => by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := congrArg (Polynomial.coeff · l) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hl] using this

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
  deg i l := by simpa using S.deriv_deg_exists_of_mvpoly_poly_lem i l
  core_arithmetic_eq_lem_17920 α i l := by simpa using S.prop_fld_850 α i l
  off α i j hij := S.complex_analytic_eventually_lem_36 α i j (by omega)
  add := S.witt_subspace_eq_lem_1476

theorem CoreArithmeticNs3906.combinatorics_graph_prop_lem_416 (S : CoreArithmeticNs3906 M) : CombinatoricsGraphNs576 S.toCoreArithmeticNs506 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.zmod_eq_zero_lem_82
  deg i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.prop_fld_990 (i - l) l
  core_arithmetic_eq_lem_17920 α i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.prop_fld_1746 α (i - l) l
  off α i j hij := S.prop_fld_738 α i j (by omega)
  add := S.prop_fld_730

namespace CombinatoricsGraphNs576
variable {G : CoreArithmeticNs506 M} {ε : ℤ} {U : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282} {u : K → M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : CombinatoricsGraphNs576 G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases h.sign with rfl | rfl
  · exact if hj : j < i then .inl (by omega) else .inr ⟨(j - i).toNat, by omega⟩
  · exact if hj : i < j then .inl (by omega) else .inr ⟨(i - j).toNat, by omega⟩

private theorem abs_ne_lem_20 : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> rfl

private theorem abs_ne_lem_72 (i : ℤ) {l : ℕ} (hl : 0 < l) : i ≠ i + ε * l := by rcases h.sign with rfl | rfl <;> omega

theorem prod_eq_lem_8 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by simpa [h.zero, G.idem] using h.core_arithmetic_eq_lem_17920 α i 0

theorem convex_measure_eq_lem_6856 : u 0 = 1 := G.core_arithmetic_eq_lem_23022 fun a b => by
  rw [mul_one, G.sum_mem_lem_870]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · rw [h.off 0 a b hab, ite_eq_right]
    rintro rfl
    simp at hab
  · rcases l.eq_zero_or_pos with rfl | hl
    · simpa [h.zero, G.idem] using h.core_arithmetic_eq_lem_17920 0 a 0
    · rw [h.core_arithmetic_eq_lem_17920, zero_pow hl.ne', zero_smul, ite_eq_right (h.abs_ne_lem_72 a hl)]

def tensor_liouville_prop_lem_2 (α : K) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.convex_measure_eq_lem_6856]
  inv_val := by rw [← h.add, neg_add_cancel, h.convex_measure_eq_lem_6856]

theorem combinatorics_graph_eq_lem_2092 (α β : K) : h.tensor_liouville_prop_lem_2 (α + β) = h.tensor_liouville_prop_lem_2 α * h.tensor_liouville_prop_lem_2 β := Units.ext (h.add α β)

theorem combinatorics_graph_eq_lem_5016 : h.tensor_liouville_prop_lem_2 0 = 1 := Units.ext h.convex_measure_eq_lem_6856

theorem combinatorics_graph_eq_lem_2856 (α : K) : h.tensor_liouville_prop_lem_2 (-α) = (h.tensor_liouville_prop_lem_2 α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.combinatorics_graph_eq_lem_2092, neg_add_cancel, h.combinatorics_graph_eq_lem_5016])

theorem combinatorics_graph_eq_lem_2974 {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.polynomial_rings_eq_lem_74 τ * u (α * t) = u α * G.polynomial_rings_eq_lem_74 τ := G.core_arithmetic_eq_lem_23022 fun a b => by
  rw [G.core_arithmetic_eq_lem_5022, G.core_arithmetic_eq_lem_1456]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · simp [h.off _ a b hab]
  · rw [h.core_arithmetic_eq_lem_17920, h.core_arithmetic_eq_lem_17920, hτ, smul_smul, smul_smul]
    congr 1
    ring

theorem artin_galois_exists_of_submodule_lem {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T :=
  G.convex_measure_prop_lem_1374 fun i j => by
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · rw [h.off α i j hij]
      exact Stab.mvpoly_poly_eq_lem_20 T
    · rw [h.core_arithmetic_eq_lem_17920]
      exact ((hU l).mul (hπ _)).smul _

theorem sum_mem_lem_1478 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Set.InjOn (fun l : ℕ => i + ε * l) (Finset.range (n + 1)) := fun a _ b _ e => by
    have := congrArg (ε * ·) (add_left_cancel e)
    simp only [← mul_assoc, h.abs_ne_lem_20, one_mul] at this
    exact_mod_cast this
  have side : ∀ m ∉ (Finset.range (n + 1)).image (fun l : ℕ => i + ε * l),
      G.π i * u α * G.π m = 0 ∨ G.π m * (u β * G.π (i + ε * n)) = 0 := fun m hm => by
    rcases h.cases i m with hm' | ⟨l, rfl⟩
    · exact .inl (h.off α i _ hm')
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      have e : ε * (i + ε * n - (i + ε * l)) = (n : ℤ) - l := by
        linear_combination (↑n - ↑l : ℤ) * h.abs_ne_lem_20
      exact .inr (by rw [← mul_assoc]; exact h.off β _ _ (by rw [e]; omega))
  rw [← mul_assoc, mul_assoc _ (u β), G.supp_sum_mem_lem_2 _ side, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : i + ε * n = i + ε * l + ε * ↑(n - l) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    ring
  have h2 := h.core_arithmetic_eq_lem_17920 β (i + ε * l) (n - l)
  rw [← e] at h2
  calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
      = (G.π i * u α * G.π (i + ε * l)) * (G.π (i + ε * l) * u β * G.π (i + ε * n)) := by
        conv_lhs => rw [← G.idem (i + ε * l)]
        simp only [mul_assoc]
    _ = _ := by
      rw [h.core_arithmetic_eq_lem_17920, h2, smul_mul_smul_comm, mul_assoc (U l), ← mul_assoc (G.π _), h.deg, ← e,
        mul_assoc (U _), G.idem]
      simp only [mul_assoc]

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := G.convex_measure_eq_lem_644 fun b => by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + ε * ↑(l + m) := ⟨b - ε * ↑(l + m), by ring⟩
  have hsum : ∀ α : K, ∑ k ∈ Finset.range (l + m + 1),
      α ^ k • (U k * U (l + m - k) * G.π (i + ε * ↑(l + m)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * ↑(l + m)))) = 0 := fun α => by
    have e1 := h.sum_mem_lem_1478 α 1 i (l + m)
    rw [← h.add, h.core_arithmetic_eq_lem_17920, add_pow] at e1
    simp only [one_pow, mul_one, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, smul_smul] at e1 ⊢
    rw [← e1, sub_self]
  have := combinatorics_graph_eq_zero_of_sum_lem_10 hsum (l := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add, sub_eq_zero] at this
  rw [this, smul_mul_assoc]

theorem combinatorics_graph_mem_lem_184 (s : Set ℤ) :
    ⨆ i, ((G.abelianHeightsDef_4 s).matrixLinearDef_58 (u 1)).matrixLinearDef_58 (G.π i) = ⨆ l ∈ s, ⨆ m, IsSubmoduleAbsExistsPred2 (U m * G.π l) := by
  simp only [G.core_arithmetic_le_lem_1948, ConvexMeasureNs826.core_arithmetic_eq_lem_25566, ← convex_measure_le_lem_2714, ← mul_assoc]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_)
    (iSup₂_le fun l hl => iSup_le fun k => ?_)
  · rcases h.cases i l with artin_galois_eq_lem_4524 | ⟨k, rfl⟩
    · rw [h.off 1 i _ artin_galois_eq_lem_4524, core_arithmetic_eq_lem_24874]
      exact bot_le
    · rw [h.core_arithmetic_eq_lem_17920, one_pow, one_smul]
      exact le_iSup₂_of_le _ hl (le_iSup_of_le k le_rfl)
  · have := h.core_arithmetic_eq_lem_17920 1 (l - ε * k) k
    rw [sub_add_cancel, one_pow, one_smul] at this
    exact le_iSup_of_le (l - ε * k) (le_iSup₂_of_le l hl (congrArg IsSubmoduleAbsExistsPred2 this).ge)

theorem combinatorics_graph_mem_lem_148 [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, IsSubmoduleAbsExistsPred2 (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, IsSubmoduleAbsExistsPred2 (U m * G.π l)) := by
  simp only [Stab, ConvexMeasureNs826.core_arithmetic_eq_lem_25566, ← convex_measure_le_lem_2714]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_,
    fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.sum_mem_lem_870]
    split_ifs with e
    · rw [e]
      exact le_iSup₂_of_le l hl (le_iSup_of_le m le_rfl)
    · rw [mul_zero, core_arithmetic_eq_lem_24874]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (core_arithmetic_le_lem_5346 _ _).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end CombinatoricsGraphNs576
end PlacedTensorLiouville.MatrixLinearNs370
