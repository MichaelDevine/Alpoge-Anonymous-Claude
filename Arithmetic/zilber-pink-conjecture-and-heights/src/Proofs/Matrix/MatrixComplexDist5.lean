import Proofs.Polynomial.PolyMatrixComplexLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_7910
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex Metric K Function
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open H (aux_sym_192)
variable {F : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_1524 : N.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (g : AuxStruct114 F)

include aux_sym_1524 cn aux_sym_6249 g

theorem aux_sym_369 (cN : aux_sym_2962 F) : auxDef_388 (aux_sym_8270 F) := fun D R b s l k aux_sym_5336 f σ a aux_sym_741 h m x hx hs t t0 y tr => by
  have n := cN.at g s 0 1 (by omega) a aux_sym_741
  have X := a.aux_sym_1588.2 hx
  have : aux_sym_2733 (aux_sym_6872 g s.1) k 0 := ⟨aux_sym_5336⟩
  have : aux_sym_2733 (aux_sym_6872 g s.1) (Finset.univ : Finset (Fin a.m)).card 0 := ⟨(a.ind.fintype_card_le_finrank.trans_eq (by simp)).trans s.2.1.1⟩
  have h_step_6593 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right aux_lt_lem_489).1 ((norm_nonneg _).trans (m x X))
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, d, aux_sym_2926, e⟩ := aux_sym_6377 aux_sym_1524 cn aux_sym_6249 n (aux_sym_6 g s 1) (aux_sym_6 g s 4) hx h fun y v =>
    (m y v.1).trans (mul_le_mul_of_nonneg_left (aux_lem_31275 v.2 (aux_sym_6 g s 8)) h_step_6593)
  have w : ((F^[8] R : ℕ) : ℝ) * (F^[4] R : ℕ) ^ k ≤ (F^[9] R : ℕ) := by exact_mod_cast aux_sym_6 g s 9
  have e0 := e 0 x (fun _ => le_rfl) ⟨X, by simp [AuxStruct54.e2, AuxStruct54.AuxNs3719.aux_sym_4347, ad]⟩
  rw [show aux_sym_6386 (0 : Fin a.m → ℂ) = 1 from funext fun j => by simp [aux_sym_6386, aux_sym_9078.ex]] at e0
  have aux_sym_3336 := (aux_sym_4731 n hx (z := 0) fun _ => le_rfl).1.trans (aux_lem_31275 (a := 0) (by simp) (aux_sym_6 g s 4))
  obtain ⟨p, p1, -, aux_sym_838⟩ := AuxNs399.complex_deriv_le_of_finset_lem (aux_sym_6386 fun j => I * t j) (Real.exp_pos (-(2 * ‖t‖))) (Real.exp_le_one_iff.2 (by simp)) (fun j => by
      rw [norm_exp_eq_of_complex_lem_5, I_mul_im, ofReal_re, Real.exp_le_exp, Real.exp_le_one_iff]
      constructor <;> nlinarith [t0 j, Real.pi_pos, Real.pi_le_four, (le_abs_self _).trans (norm_le_pi_norm t j)])
    Finset.univ (F^[12] R) Θ (σ * (F^[9] R : ℕ)) (aux_sym_6 g s 12) (add_le_add le_rfl (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (aux_sym_6 g s 1 : 1 ≤ _)) (Nat.cast_le.2 (aux_sym_6 g s 12)))) d
    (fun q v => (aux_sym_2926 q v).1.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left w h_step_6593))) (by
      calc _ ≤ R * (‖Θ 1‖ * (F^[4] R : ℕ) ^ k) * (F^[9] R : ℕ) := by
            gcongr
            exact hs.trans (by rw [e0]; gcongr)
        _ = (R * F^[4] R ^ k * F^[9] R : ℕ) * ‖Θ 1‖ := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_sym_6 g s 12)) (norm_nonneg _))
  have aux_sym_10825 : F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card ≤ F^[13] R := aux_sym_6 g s 13
  generalize F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card = G at p1 aux_sym_838 aux_sym_10825
  have : aux_sym_2733 (aux_sym_6872 g s.1) G 13 := ⟨aux_sym_10825⟩
  choose u v u1 aux_sym_8753 aux_sym_10939 using fun j => p1 j (Finset.mem_univ j)
  have aux_sym_2197 : 6 * G ≤ F^[14] R := aux_sym_6 g s 14
  obtain ⟨α, hα, sh⟩ := (cN.at g s 14 15 (by omega) a (aux_lem_1425 aux_sym_741 (aux_sym_6 g s 14))).sh (fun j => ((6 * u j : ℕ) : ℚ) / v j) fun j =>
    aux_lem_22591 (by have := u1 j; omega) (by have := u1 j; have := aux_sym_8753 j; omega) (by have := aux_sym_8753 j; omega)
  replace sh := sh _ x y tr
  obtain ⟨z, aux_sym_3994⟩ : ∃ z : Fin a.m → ℂ, z = fun j => I * t j + ((((6 * u j : ℕ) : ℚ) / v j : ℚ) : ℂ) := ⟨_, rfl⟩
  rw [← aux_sym_3994] at sh
  have aux_sym_2279 : ∀ j, 0 ≤ (z j).im := fun j => by rw [aux_sym_3994, add_im, ratCast_im, add_zero]; exact im j
  have aux_sym_2 : aux_sym_6386 z = p := funext fun j => by
    rw [aux_sym_10939, aux_sym_6386, aux_sym_6386, aux_sym_9078.ex, aux_sym_9078.ex, AuxNs399.aux_sym_9820, ← exp_nat_mul, ← exp_add, aux_sym_3994]
    congr 1
    push_cast
    ring
  have t1 := (n.ht x hx t t0 y tr).2
  have aux_sym_3129 := norm_nonneg y
  have aux_sym_5690 : ‖z‖ ≤ aux_sym_68 (F^[1] R + 6) y := le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a1 : ((6 * u j : ℕ) : ℝ) / v j ≤ 6 := div_le_of_le_mul₀ (by positivity) (by positivity) (by have := u1 j; norm_cast; omega)
    rw [aux_sym_3994]
    refine (norm_add_le _ _).trans ?_
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [(norm_le_pi_norm (fun j => I * t j) j).trans (norm_le_lem_281 t)]) (norm_le_lem_228 (by omega))
  have B := aux_sym_2354 (k := k) ((aux_sym_4731 n hx aux_sym_2279).2.trans (mul_le_mul_of_nonneg_right (le_of_norm_lem_14 aux_sym_5690 (aux_sym_6 g s 6)) (norm_nonneg _))) (norm_nonneg (Θ (aux_sym_6386 z)))
  rw [← e z _ aux_sym_2279 sh, aux_sym_2] at B
  have c : ((F^[15] R * F^[15] R + G * (2 * F^[1] R) : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((aux_sym_6 g s 17).trans (aux_le_lem_3286 g l))
  refine ⟨α, aux_lem_12357 hα (aux_le_lem_3286 g l), le_of_mul_le_mul_right ?_ (Real.exp_pos ((F^[15] R : ℕ) * (F^[15] R : ℕ) * (1 + ‖y‖)))⟩
  calc _ ≤ σ * (F^[9] R : ℕ) * Real.exp (-(2 * ‖t‖)) ^ G := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul (le_mul_of_one_le_right h_step_6593 (Nat.one_le_cast.2 (aux_sym_6 g s 9))) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        push_cast at c
        nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + ‖y‖), mul_le_mul_of_nonneg_left t1 G.cast_nonneg]
    _ ≤ G * (‖f (aux_sym_192 D α y)‖ * aux_sym_68 (F^[6] R) y ^ k) := aux_sym_838.trans (mul_le_mul_of_nonneg_left B G.cast_nonneg)
    _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul ((Nat.cast_le.2 aux_sym_10825).trans (aux_le_lem_5865 (aux_sym_6 g s 13))) (aux_le_lem_637 (aux_sym_6 g s 8))
          (pow_nonneg aux_lt_lem_489.le k) aux_lt_lem_489.le).trans ((aux_lem_1213 (aux_sym_6 g s 15)).trans norm_exp_le_lem_33)) (norm_nonneg _)

end aux_sym_4729.aux_sym_3388.aux_sym_7910
