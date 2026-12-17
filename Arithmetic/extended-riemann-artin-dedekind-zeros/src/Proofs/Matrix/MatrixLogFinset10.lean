module

public import Proofs.Matrix.MatrixFilterLogEq
import Proofs.Matrix.MatrixSubmoduleRingHomEq9

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} {y z : A.M.F} {R₀ R₁ e : ℕ}

def aux_decl_172 (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def aux_sym_226 (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem aux_lem_2053 {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : matrixDef_16 (aux_decl_172 x R₀ e j) 1 := by
  intro k i
  simp only [aux_decl_172, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem aux_le_lem_1019 (hy : aux_sym_10033.AuxNs2652 y R₀) (x : ℚ) (j : ℕ) :
    (aux_decl_4 y R₀ e).map (aux_decl_172 x R₀ e j) ≤ auxDef_3996 y R₀ := by
  refine le_of_matrix_lem_173 fun k i hk => ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [aux_decl_172, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
theorem aux_lem_4956 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    aux_decl_174 a c q e j i =
      aux_sym_226 c (c / a) R₀ e j * (matrixDef_321 (c / a) R₀ * aux_decl_172 (c / a) R₀ e j) () i := by
  have hx : (c / a : ℚ) ≠ 0 := div_ne_zero hc ha
  rw [aux_eq_lem_258 h, Matrix.mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk => by
      simp only [aux_decl_172, of_apply]
      rw [if_neg fun h' => hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [matrixDef_321, aux_decl_172, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, aux_sym_226, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
theorem log_lem_59 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (aux_sym_226 c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [aux_sym_226]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_zpow]
  push_cast
  ring
variable (d : AuxNs273 A) {Γ : A.M.Sub (Fin e)}

theorem log_sum_le_lem_9 {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.AuxNs457 Γ)
    (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y R₀) (aux_sym_403 : A.AuxNs1526 z) (le : Γ ≤ aux_decl_4 y R₀ e)
    (top : Γ.map (aux_decl_174 (a : ℚ) c (2 * R₁) e) ⊔ aux_sym_10033.aux_sym_640 z R₁ = ⊤) {m : ℝ}
    (h_step_27921 : d.matrixLogDef_4 (auxDef_3996 y R₀) (matrixDef_321 (c / a) R₀) ≤ y.aux_sym_181 * Real.log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.matrixLogDef_4 (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) (fromCols (aux_decl_174 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        aux_sym_3844.aux_sym_6360 (aux_sym_10033.aux_sym_640 z R₁) * Real.log q ≤
      ∑ j, auxDef_3518 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.aux_sym_181) * Real.log (c / a)) -
        d.aux_sym_8246 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * aux_sym_9945 (4 * R₀ + 3)) +
        3 * aux_sym_9945 ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have aux_sym_9897 (j : Fin (2 * R₁)) : 0 < aux_sym_226 c (c / a) R₀ e j := by
    unfold aux_sym_226
    positivity
  obtain ⟨q, hq, hn⟩ := aux_lem_4866 (matrixDef_321 (c / a) R₀) aux_sym_9897
  refine ⟨q, hq, ?_⟩
  have h_step_11691 := aux_lem_21374 aux_sym_10730 R₀
  have ht := aux_eq_lem_753 hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.AuxNs457 (z.step (R₁ - j)) := aux_sym_403.2 _
  have aux_sym_6674 := card_sum_le_of_matrix_lem d hΓ h_step_11691 ht hU (q := q) (ne_of_gt <| aux_sym_9897 ·) (aux_lem_2053 hx1 ·)
    (fun _ => (aux_lem_91 _ le).trans (aux_le_lem_1019 hy _ _))
    (aux_lem_4956 (by positivity) (by positivity) he)
    (by rw [matrix_eq_lem_72, eq_of_matrix_lem_555 hq.ne'.isUnit, AuxStruct26.Sub.aux_lem_78]; exact top)
  simp only [Fintype.card_fin] at aux_sym_6674
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at aux_sym_6674
  rw [AuxNs273.aux_sym_8246]
  set S₀ := auxDef_3996 y R₀
  set t := matrixDef_321 (c / a) R₀
  have aux_sym_5201 : ∀ j : Fin (2 * R₁),
      d.matrixLogDef_4 (aux_decl_764 S₀ (z.step (R₁ - j))) (fromCols (aux_sym_226 c (c / a) R₀ e j • t) (q • 1)) ≤
      auxDef_3518 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.aux_sym_181) * Real.log (c / a)) -
        (d.aux_decl_785 S₀ t (z.step (R₁ - j)) - aux_sym_3844.aux_sym_6360 (z.step (R₁ - j)) * (y.aux_sym_181 * Real.log (c / a))) +
        aux_sym_3844.aux_sym_6360 (z.step (R₁ - j)) * Real.log q + (m + 3 * aux_sym_9945 (4 * R₀ + 3)) := fun j => by
    have h := log_card_le_lem_6 d h_step_11691 ht (hU j) (aux_sym_9897 j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, log_lem_59 ha hc] at h
    rw [auxDef_3518]
    linear_combination h + h_step_27921
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => aux_sym_5201 j
  rw [finset_sum_eq_lem_166 R₁ fun s : ℝ =>
    d.aux_decl_785 S₀ t (z.step s) - aux_sym_3844.aux_sym_6360 (z.step s) * (y.aux_sym_181 * Real.log |((c / a : ℚ) : ℝ)|)]
  simp only [aux_sym_10033.aux_sym_640, aux_sym_10033.sum_eq_lem_866, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end AuxNs2728
end aux_sym_4249
