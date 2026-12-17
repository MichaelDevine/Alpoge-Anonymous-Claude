module

public import Proofs.Measure.MeasureAlgHomZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4032
open aux_sym_10020 aux_sym_1256

section Windows
variable {η x : ℝ}

theorem aux_sym_10720 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := by unfold lo; nlinarith

theorem aux_sym_8545 (hη : 0 < η) (hx : 0 < x) : lo η x ≤ aux_sym_231 η x := by unfold lo aux_sym_231; nlinarith

theorem aux_le_lem_9053 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) : 0 ≤ aux_sym_197 η := by unfold aux_sym_197; exact Real.log_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem exp_le_lem_287 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) : Real.exp (aux_sym_197 η) ≤ 1 + η := by
  unfold aux_sym_197; rw [Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; nlinarith

theorem aux_le_lem_10055 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) : aux_sym_197 η ≤ 1 := by linarith [Real.add_one_le_exp (aux_sym_197 η), exp_le_lem_287 hη aux_sym_600]

theorem aux_le_lem_3509 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (hx : 0 < x) :
    aux_sym_231 η x - lo η x ≤ (1 + η) * lo η x * aux_sym_197 η := by
  have hlo := aux_sym_10720 aux_sym_600 hx
  have hw := aux_le_lem_9053 hη aux_sym_600
  have hr : aux_sym_231 η x = lo η x * Real.exp (aux_sym_197 η) := by
    unfold lo aux_sym_231 aux_sym_197
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    exact (div_self (show (0 : ℝ) < 4 - η by linarith).ne').symm
  have he := Real.exp_pos (aux_sym_197 η)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-aux_sym_197 η)) he.le
  rw [Real.exp_neg, mul_inv_cancel₀ he.ne'] at h
  have key : Real.exp (aux_sym_197 η) - 1 ≤ Real.exp (aux_sym_197 η) * aux_sym_197 η := by nlinarith
  rw [hr]; nlinarith [mul_le_mul_of_nonneg_left key hlo.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_lem_287 hη aux_sym_600) hw) hlo.le]
end Windows

theorem integral_dist_le_of_integrable_lem {L : Type*} [aux_sym_7861 L] (x : aux_sym_6440 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.aux_decl_3) :
    (A * dist x (x.aux_decl_133 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.aux_decl_3 := by
  rw [mul_pow, aux_sym_6440.integral_dist_eq_of_nnreal_lem, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  show (A : ℝ) ^ 2 * max (|t| - A) 0 ^ 2 ≤ t ^ (2 * 2)
  have key : (A : ℝ) * max (|t| - A) 0 ≤ |t| ^ 2 := by
    rcases le_total (|t| - (A : ℝ)) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have := pow_le_pow_left₀ (mul_nonneg A.2 (le_max_right _ _)) key 2
  rw [show t ^ (2 * 2) = (|t| ^ 2) ^ 2 by rw [sq_abs]; ring, ← mul_pow]; exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def aux_sym_10485 (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem aux_lem_6825 (a b : σ × Fin n → ℝ≥0) : aux_sym_10485 η Λ (a + b) = aux_sym_10485 η Λ a + aux_sym_10485 η Λ b := by
  funext q; simp only [aux_sym_10485, Pi.add_apply, add_mul]

theorem aux_eq_lem_2557 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : aux_sym_10485 η Λ (t • a) = t • aux_sym_10485 η Λ a := by
  funext q; simp only [aux_sym_10485, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem eq_of_nnreal_lem_215 (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    aux_sym_5807 (fun j => aux_sym_10485 η Λ a (α, l, j)) m = aux_sym_5807 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  unfold aux_sym_5807 aux_sym_10485; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem aux_eq_lem_2104 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l := by
  rw [Real.coe_toNNReal]; exact (aux_sym_10720 hη (hl _ l.2)).le

theorem sum_le_of_nnreal_lem_13 {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, aux_sym_10485 η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have hlo : (lo η x).toNNReal ≤ l :=
    Real.toNNReal_le_iff_le_coe.2 ((aux_sym_8545 hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [aux_sym_10485, ← Finset.sum_mul, mul_comm l]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

theorem sum_mem_of_nnreal_lem_3 [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (aux_sym_10485 η Λ a (α, l, j) * aux_sym_10485 η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η =
    ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ n (∑ x ∈ Λ, lo η x ^ 2 * aux_sym_197 η) x y * b y := by
  conv_rhs =>
    simp only [Fintype.sum_prod_type, aux_decl_156, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [aux_sym_10485, NNReal.coe_mul, aux_eq_lem_2104 hη hl]; push_cast; ring

theorem sum_mem_of_nnreal_lem (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (aux_sym_10485 η Λ a ((), l, j) : ℝ) * (j + 1) * aux_sym_197 η =
      aux_sym_127 n (∑ x ∈ Λ, lo η x * aux_sym_197 η) fun j => a ((), j) := by
  unfold aux_sym_127; rw [← Finset.sum_coe_sort Λ]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [aux_sym_10485, NNReal.coe_mul, aux_eq_lem_2104 hη hl]; ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p}

theorem aux_lem_6156 [Fintype σ] (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    aux_sym_2084 𝒥 E a = 𝒥.comb E (aux_sym_10485 η Λ a) := rfl

theorem aux_sym_9699 (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ l) :
    ZmodDistNnrealStruct (aux_sym_2084 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * aux_sym_197 η) (∑ x ∈ Λ, lo η x * aux_sym_197 η) l where
  add E a b hE := by simp only [aux_lem_6156, aux_lem_6825]; exact 𝒥.aux_sym_10549 E _ _ hE
  smul E t a hE := by simp only [aux_lem_6156, aux_eq_lem_2557]; exact 𝒥.aux_sym_9718 E t _ hE
  gram E a b hE := (𝒥.gram E (aux_sym_10485 η Λ a) (aux_sym_10485 η Λ b) hE).trans
    (sum_mem_of_nnreal_lem_3 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := by
    rw [aux_lem_6156, aux_lem_6156]
    exact 𝒥.sub E i (aux_sym_10485 η Λ a) hE fun q hq => by simp [aux_sym_10485, h (q.1, q.2.2) hq]
  aux_sym_2144 E a g hE := 𝒥.aux_sym_2144 E (aux_sym_10485 η Λ a) g hE
  aux_sym_4519 E a α γ β χ aux_sym_8036 hβ hE h := by
    rcases hβ with ⟨u, rfl⟩
    have key : ∀ (x : Λ) (m : ℕ),
        aux_sym_5807 (fun j => aux_sym_10485 η Λ a (α, x, j)) m ≤ aux_sym_5807 (fun j => aux_sym_10485 η Λ a (γ, x, j)) m := fun x m => by
      rw [eq_of_nnreal_lem_215, eq_of_nnreal_lem_215]; exact mul_le_mul_of_nonneg_right (h m) (by positivity)
    simpa [aux_lem_6156] using 𝒥.aux_sym_4519 E (aux_sym_10485 η Λ a) α γ u χ 0 aux_sym_8036 hE key
  zmod_fld_5 E Z f a hE aux_sym_5944 h := by
    refine 𝒥.zmod_fld_5 E Z f (aux_sym_10485 η Λ a) l hE aux_sym_5944 fun x => ?_
    exact (sum_le_of_nnreal_lem_13 hη.1 hl a () x).trans (by simpa using mul_le_mul_of_nonneg_left h (by positivity))
  mod E E' a hE h_step_42058 := 𝒥.aux_sym_2000 E E' (aux_sym_10485 η Λ a) (l * ∑ j, a ((), j)) hE h_step_42058 (sum_le_of_nnreal_lem_13 hη.1 hl a ())
  zmod_fld_3 E Z a hE aux_sym_5944 := by
    simp only [aux_sym_5829, one_smul]
    exact (𝒥.zmod_fld_6 E Z (aux_sym_10485 η Λ a) hE aux_sym_5944).trans (sum_mem_of_nnreal_lem hη.2 (fun x hx => (hl x hx).1) a)
  aux_sym_778 E a hE := 𝒥.aux_sym_778 E (aux_sym_10485 η Λ a) hE
  prod E Z a b y y' hE aux_sym_5944 hy hy' := 𝒥.prod E Z (aux_sym_10485 η Λ a) (aux_sym_10485 η Λ b) y y' hE aux_sym_5944 hy hy'
  mean E a hE := 𝒥.mean E (aux_sym_10485 η Λ a) hE
  tail E a A hE := by
    obtain ⟨hint, hle⟩ := 𝒥.moment E (aux_sym_10485 η Λ a) 2 hE
    refine (integral_dist_le_of_integrable_lem _ A hint).trans (hle.trans (le_of_eq ?_))
    norm_num [aux_lem_6156, Nat.doubleFactorial]

end aux_sym_4249.AuxNs1028.AuxNs4032
