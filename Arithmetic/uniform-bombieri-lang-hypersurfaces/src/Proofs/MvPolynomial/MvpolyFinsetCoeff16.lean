module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351
open aux_sym_4157 MvPolynomial aux_sym_5167.V.aux_sym_7037

def auxDef_2871 (M : ℕ) : Fin 2 × Fin (M + 1) × Fin (M + 1) ≃ Fin (2 * (M + 1) ^ 2) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

def auxDef_7799 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) : P.K :=
  ((((auxDef_2871 P.M).symm l).1 : ℕ) : P.K) +
    P.x ((auxDef_2871 P.M).symm l).2.2 / P.x ((auxDef_2871 P.M).symm l).2.1

private theorem coeff_sum_le_of_mvpoly_lem_11 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs
      ≤ ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)
    _ = ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero]]

private theorem mvpoly_coeff_eq_lem_18 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  simp [support_X]

private theorem mvpoly_lem_226 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    aux_sym_388 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [mvpoly_coeff_eq_lem_18]; exact Nat.one_le_two_pow⟩

private theorem mvpoly_lem_173 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i j : σ) :
    aux_sym_388 g (X i + X j : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans ?_, (coeff_sum_le_of_mvpoly_lem_11 _ _).trans ?_⟩
  · rw [totalDegree_X, totalDegree_X, max_self]; exact hg
  · rw [mvpoly_coeff_eq_lem_18, mvpoly_coeff_eq_lem_18]
    calc 1 + 1 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

theorem aux_eq_lem_4193 (P : Pair) (b i : Fin (P.M + 1)) :
    auxDef_7799 P (auxDef_2871 P.M (0, b, i)) = P.x i / P.x b := by
  simp [auxDef_7799]

theorem aux_eq_lem_8110 (P : Pair) (b i : Fin (P.M + 1)) :
    auxDef_7799 P (auxDef_2871 P.M (1, b, i)) = 1 + P.x i / P.x b := by
  simp [auxDef_7799]

theorem aux_lem_27746 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) :
    AuxNs6360 (2 * (P.M + 1) ^ 2) P.x (auxDef_7799 P l) := by
  have hg : 1 ≤ 2 * (P.M + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨⟨e, b, i⟩, rfl⟩ := (auxDef_2871 P.M).surjective l
  have hb : aeval P.x (X b : MvPolynomial (Fin (P.M + 1)) ℤ) ≠ 0 := by rw [aeval_X]; exact P.x_ne b
  rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨X i, X b, mvpoly_lem_226 hg i, mvpoly_lem_226 hg b, hb, ?_⟩
    rw [aux_eq_lem_4193, aeval_X, aeval_X, mul_div_cancel₀ _ (P.x_ne b)]
  · refine ⟨X b + X i, X b, mvpoly_lem_173 hg b i, mvpoly_lem_226 hg b, hb, ?_⟩
    rw [aux_eq_lem_8110, map_add, aeval_X, aeval_X, mul_add, mul_one, mul_div_cancel₀ _ (P.x_ne b)]

end aux_sym_5167.AuxNs890.AuxNs5351
