module
public import Proofs.NumberField.NumberFieldMvpolyPoly86

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_4157

variable {F : Type} [Field F]

private def sumDef_150 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem poly_le_lem_90 {k : ℕ} (x : Fin (k + 1) → F) :
    (sumDef_150 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem aux_sym_4676 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (sumDef_150 x).coeff n = 0 ∨ ∃ j, (sumDef_150 x).coeff n = x j := by
  simp only [sumDef_150, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < k + 1
  · refine Or.inr ⟨⟨n, h⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun e => absurd (Fin.ext e.symm) hj
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    simp only [ite_eq_right_iff]
    intro e
    have := j.2
    omega

private theorem coeff_lem_64 {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    sumDef_150 (fun j : Fin (k + 1) => p.coeff j) = p := by
  rw [sumDef_150, Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem coeff_sum_le_of_poly_lem_5 {k : ℕ} (x : Fin (k + 1) → F) (A : F[X]) (i : ℕ) :
    (sumDef_150 x * A).coeff i =
      ∑ j : Fin (k + 1), (if (j : ℕ) ≤ i then A.coeff (i - j) else 0) * x j := by
  simp only [sumDef_150, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def aux_sym_1304 (g k : ℕ) (A B : F[X]) :
    Matrix (Fin (2 * g + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) F :=
  fun i => Sum.elim (fun j => if (j : ℕ) ≤ i then A.coeff (i - j) else 0)
    (fun j => if (j : ℕ) ≤ i then B.coeff (i - j) else 0)

private theorem matrix_coeff_of_poly_lem (g k : ℕ) (A B : F[X])
    (x : Fin (k + 1) ⊕ Fin (k + 1) → F) (i : Fin (2 * g + 1)) :
    (aux_sym_1304 g k A B).mulVec x i =
      (sumDef_150 (x ∘ Sum.inl) * A + sumDef_150 (x ∘ Sum.inr) * B).coeff i := by
  simp [Matrix.mulVec, dotProduct, aux_sym_1304, Fintype.sum_sum_type, coeff_sum_le_of_poly_lem_5]

section NumberField

variable [NumberField F]

private theorem aux_lem_29236 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : AuxNs3725 b (sumDef_150 x) := by
  refine ⟨(poly_le_lem_90 x).trans hk, fun n => ?_⟩
  rcases aux_sym_4676 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem le_of_poly_lem_22 {g k : ℕ} {A B : F[X]} (hA : AuxNs3725 g A)
    (hB : AuxNs3725 g B) (i : Fin (2 * g + 1)) (j : Fin (k + 1) ⊕ Fin (k + 1)) :
    ht (aux_sym_1304 g k A B i j) ≤ g := by
  rcases j with j | j <;> simp only [aux_sym_1304, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp [hA.2, hB.2]

private theorem aux_le_lem_10631 {G : ℕ → ℕ} (h : aux_sym_8606 G) (g : ℕ) :
    (8 * (2 * g + 3)) ^ (2 * g + 1) * (g + 1) ≤ G^[6] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.aux_sym_266 (h.aux_sym_582 2 g) (h.aux_le_lem_4309 g)
  have h₄ : 8 * (2 * g + 3) ≤ G^[4] g := le_trans (by nlinarith) (h.aux_sym_351 h₃ h₃)
  have h_step_31931 : 2 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.aux_sym_351 h₃ h₃)
  have h₅ : g + 1 ≤ G^[5] g := h.up (le_trans (by omega) h₃) (by norm_num)
  exact h.aux_sym_351 (h.aux_sym_32 h₄ h_step_31931) h₅

theorem aux_lem_9095 : auxDef_3818 := by
  intro G G' hG h_step_23509 g k F _ _ A B D hk hA hB hD ⟨u₀, v₀, h_step_22970, hv₀, h₀⟩
  obtain ⟨x, hx, hxb⟩ := h_step_23509 F _ _ (aux_sym_1304 g k A B) (fun i => D.coeff i) g
    (Nat.cast_nonneg g) (le_of_poly_lem_22 hA hB) (fun i => hD.2 i)
    ⟨Sum.elim (fun j => u₀.coeff j) (fun j => v₀.coeff j), funext fun i => by
      rw [matrix_coeff_of_poly_lem, Sum.elim_comp_inl, Sum.elim_comp_inr, coeff_lem_64 h_step_22970,
        coeff_lem_64 hv₀, h₀]⟩
  have hN := hG.le (aux_le_lem_10631 hG.1 g) (by norm_num)
  have h_step_515 : k ≤ G' g := hk.trans (hG.le (hG.1.aux_sym_582 0 g) (by norm_num))
  have hbound (j) : ht (x j) ≤ G' g := by
    refine (hxb j).trans ?_
    have h_step_53081 : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (8 * (((k + 1 + (k + 1) : ℕ) : ℝ) + 1)) ^ (2 * g + 1) * ((g : ℝ) + 1)
        ≤ (8 * (2 * g + 3)) ^ (2 * g + 1) * ((g : ℝ) + 1) := by
          gcongr (8 * ?_) ^ _ * _
          push_cast
          linarith
      _ ≤ G' g := by exact_mod_cast hN
  refine ⟨sumDef_150 (x ∘ Sum.inl), sumDef_150 (x ∘ Sum.inr), poly_le_lem_90 _,
    poly_le_lem_90 _, aux_lem_29236 _ h_step_515 fun j => hbound _,
    aux_lem_29236 _ h_step_515 fun j => hbound _, ?_⟩
  ext n
  by_cases hn : n < 2 * g + 1
  · have := congrFun hx ⟨n, hn⟩
    rwa [matrix_coeff_of_poly_lem] at this
  · have aux_sym_8921 : (sumDef_150 (x ∘ Sum.inl) * A + sumDef_150 (x ∘ Sum.inr) * B).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by omega : 2 * g < n) <;>
        refine natDegree_mul_le.trans ?_
      · have := poly_le_lem_90 (x ∘ Sum.inl); have := hA.1; omega
      · have := poly_le_lem_90 (x ∘ Sum.inr); have := hB.1; omega
    rw [coeff_eq_zero_of_natDegree_lt aux_sym_8921, coeff_eq_zero_of_natDegree_lt (by have := hD.1; omega)]

end NumberField

end AuxNs3019.AuxNs1893
