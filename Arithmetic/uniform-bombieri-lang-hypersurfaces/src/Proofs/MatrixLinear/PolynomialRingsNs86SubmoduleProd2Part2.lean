module
public import Proofs.MatrixLinear.PolynomialRingsNs86MatrixLinear144Part2

@[expose] public section

noncomputable section
namespace MatrixLinearNs360.PolynomialRingsNs86
open MvPolynomial Finset
open Fintype (card)

namespace MatrixLinearNs2308

def submoduleProdDef_2 (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) : Finset (σ →₀ ℕ) :=
  (range (m + 1)).biUnion fun d => univ.finsuppAntidiag d

theorem sum_iff_lem_12 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {α : σ →₀ ℕ} :
    α ∈ submoduleProdDef_2 σ m ↔ ∑ i, α i ≤ m := by
  simp [submoduleProdDef_2]

theorem card_supp_sum_mem_lem {σ : Type} [Fintype σ] (α : σ →₀ ℕ) : ∑ i ∈ α.support, α i = ∑ i, α i :=
  sum_subset (subset_univ _) fun _ _ hi => Finsupp.notMem_support_iff.mp hi

theorem card_eq_lem_174 (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) :
    (submoduleProdDef_2 σ m).card = (m + card σ).choose (card σ) := by
  rw [submoduleProdDef_2, card_biUnion]
  · simp only [card_finsuppAntidiag_nat_eq_choose, card_univ]
    generalize card σ = k
    cases k with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ k =>
      have : ∀ d, (k + 1 + d - 1).choose d = (d + k).choose k := fun d => by
        rw [show k + 1 + d - 1 = d + k by omega, Nat.choose_symm_add]
      rw [sum_congr rfl fun d _ => this d, Nat.sum_range_add_choose, ← add_assoc]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro α hx hy
    simp only [mem_finsuppAntidiag] at hx hy
    exact hxy (hx.1.symm.trans hy.1)

theorem abs_le_lem_2100 {g : ℕ} (hg : 0 < g) (D : ℕ) :
    ∀ k, (g * D + k).choose k ≤ g ^ k * (D + k).choose k
  | 0 => by simp
  | k + 1 => by
    have ih := abs_le_lem_2100 hg D k
    have h1 := Nat.add_one_mul_choose_eq (g * D + k) k
    have h2 := Nat.add_one_mul_choose_eq (D + k) k
    have h3 : g * D + k + 1 ≤ g * (D + k + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (Nat.succ_pos k)
    rw [← add_assoc, ← add_assoc, ← h1, mul_assoc, ← h2, pow_succ]
    calc (g * D + k + 1) * (g * D + k).choose k ≤ (g * (D + k + 1)) * (g ^ k * (D + k).choose k) :=
          Nat.mul_le_mul h3 ih
      _ = g ^ k * g * ((D + k + 1) * (D + k).choose k) := by ring

theorem matrix_linear_lt_lem_422 {g : ℕ} (hg : 0 < g) (n : ℕ) :
    (g * ((n + 1) * g ^ n) + n).choose n < ((n + 1) * g ^ n + (n + 1)).choose (n + 1) := by
  set D := (n + 1) * g ^ n
  have hc := Nat.choose_pos (Nat.le_add_left n D)
  have h1 := abs_le_lem_2100 hg D n
  have h2 := Nat.add_one_mul_choose_eq (D + n) n
  refine Nat.lt_of_mul_lt_mul_right (a := n + 1) ?_
  rw [← add_assoc, ← h2]
  calc (g * D + n).choose n * (n + 1) ≤ g ^ n * (D + n).choose n * (n + 1) := Nat.mul_le_mul_right _ h1
    _ = D * (D + n).choose n := by simp only [D]; ring
    _ < (D + n + 1) * (D + n).choose n := Nat.mul_lt_mul_of_pos_right (by omega) hc

variable {K ι : Type} [Field K] [Fintype ι]

theorem tot_deg_sum_le_of_mvpoly_poly_lem_2 {g : ℕ} {f : Option ι → MvPolynomial ι K} (hf : ∀ o, (f o).totalDegree ≤ g)
    (α : Option ι →₀ ℕ) (c : K) : (aeval f (monomial α c)).totalDegree ≤ g * ∑ o, α o := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, ← card_supp_sum_mem_lem, mul_sum]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun o _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (hf o)

def witt_subspace_eq_of_mvpoly_poly_lem {σ : Type} {S : Finset (σ →₀ ℕ)} (c : S → K) : MvPolynomial σ K := ∑ α : S, monomial α.1 (c α)

theorem coeff_eq_lem_262 {σ : Type} {S : Finset (σ →₀ ℕ)} (c : S → K) (β : S) : (witt_subspace_eq_of_mvpoly_poly_lem c).coeff β.1 = c β := by
  classical
  simp [witt_subspace_eq_of_mvpoly_poly_lem, coeff_monomial]

variable [DecidableEq ι]

def mvpolyPolyDef_1212 (f : Option ι → MvPolynomial ι K) (D E : ℕ) :
    (submoduleProdDef_2 (Option ι) D → K) →ₗ[K] (submoduleProdDef_2 ι E → K) where
  toFun c β := (aeval f (witt_subspace_eq_of_mvpoly_poly_lem c)).coeff β.1
  map_add' c c' := by
    funext β
    simp [witt_subspace_eq_of_mvpoly_poly_lem, sum_add_distrib]
  map_smul' r c := by
    have hp : witt_subspace_eq_of_mvpoly_poly_lem (r • c) = r • witt_subspace_eq_of_mvpoly_poly_lem c := by
      simp only [witt_subspace_eq_of_mvpoly_poly_lem, Pi.smul_apply, smul_sum, smul_monomial]
    funext β
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [hp, map_smul, coeff_smul]

end MatrixLinearNs2308

open MatrixLinearNs2308 in
theorem abelianHeightsDef_650 : MatrixLinearNs2308 := by
  intro K ι _ _ g f hg hf
  classical
  set n := card ι
  set D := (n + 1) * g ^ n
  set Φ := mvpolyPolyDef_1212 f D (g * D)
  have hlt : Module.finrank K (submoduleProdDef_2 ι (g * D) → K) < Module.finrank K (submoduleProdDef_2 (Option ι) D → K) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_eq_lem_174, Fintype.card_option]
    exact matrix_linear_lt_lem_422 hg n
  obtain ⟨c, hc, hc0⟩ := Submodule.ne_bot_iff _ |>.mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hc0
  refine ⟨witt_subspace_eq_of_mvpoly_poly_lem c, fun h => hα₀ ?_, ?_, ?_⟩
  · have := coeff_eq_lem_262 c α₀
    rw [h] at this
    simpa using this.symm
  · refine totalDegree_finsetSum_le fun α _ => (totalDegree_monomial_le _ _).trans ?_
    have := sum_iff_lem_12.mp α.2
    simpa [Finsupp.sum, card_supp_sum_mem_lem] using this
  · have IsPolyCoeffNatDegLePred6 : (aeval f (witt_subspace_eq_of_mvpoly_poly_lem c)).totalDegree ≤ g * D := by
      rw [witt_subspace_eq_of_mvpoly_poly_lem, map_sum]
      refine totalDegree_finsetSum_le fun α _ => (tot_deg_sum_le_of_mvpoly_poly_lem_2 hf _ _).trans ?_
      exact Nat.mul_le_mul_left _ (sum_iff_lem_12.mp α.2)
    ext β
    suffices (aeval f (witt_subspace_eq_of_mvpoly_poly_lem c)).coeff β = 0 by simpa using this
    by_cases hβ : ∑ i, β i ≤ g * D
    · exact congrFun (LinearMap.mem_ker.mp hc) ⟨β, sum_iff_lem_12.mpr hβ⟩
    · exact coeff_eq_zero_of_totalDegree_lt (by rw [card_supp_sum_mem_lem]; omega)

end MatrixLinearNs360.PolynomialRingsNs86
