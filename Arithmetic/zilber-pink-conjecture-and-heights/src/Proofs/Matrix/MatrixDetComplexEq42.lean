import Proofs.Matrix.MatrixDetTraceEq33
import Proofs.Polynomial.PolyRingHomComplex2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs1197
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} {N : Fin a → aux_sym_3583 D.n ℝ} {p : aux_sym_5046 D.n ℝ}

theorem aux_sym_538 (N : Fin a → aux_sym_3583 D.n ℚ) (k) : aux_sym_8218 (∑ j ∈ Iic k, N j) = U (aux_sym_8218 ∘ N) (aux_sym_78 k) := funext fun i => by
  rw [← filter_ge_eq_Iic, sum_filter]
  simp [aux_sym_8218, U, aux_sym_78, apply_ite, ite_apply]
theorem aux_sym_344 (l : a ≤ X) (v : ∀ j, ‖N j‖ ≤ X) (k) : ‖U N (aux_sym_78 k)‖ ≤ (X : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X : ℝ) fun j _ => by rw [aux_sym_78]; split_ifs <;> simp [v j]).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; gcongr))
theorem aux_sym_9084 (b : aux_sym_6058 X) (s : aux_sym_270 D.L X) (v : aux_sym_5701 X 1 p) (u : ‖x‖ ≤ X) : aux_sym_5701 X 18 (q p x) :=
  have n := s.1
  have c := (aux_sym_8494 s (aux_decl_460 u)).mul n (aux_sym_8494 s (aux_decl_460 u))
  (v.aux_sym_79.mul n (k' := 14) (M' := D.aux_sym_6532 x) fun i j => (abs_neg _).trans_le ((aux_lem_6183 s).mul n (aux_sym_5701.add (k := 8) b (fun i j => by
    have := aux_sym_297 b (Nat.zero_le 8)
    rw [one_apply]; split_ifs
    exacts [by simpa using this, by simp]) (by rw [two_smul, sq]; exact c.add b c)) i j)).mul n v
theorem aux_decl_179 (Q : aux_sym_5046 n ℤ) : (aux_sym_9078.matrixDef_73 Q).det = Q.det := ((Int.castRingHom ℝ).map_det Q).symm
theorem aux_lem_12640 (b : aux_sym_6058 X) (s : aux_sym_270 D.L X) : aux_sym_5701 X (D.n + 4 * D.n) (aux_sym_9261 D.L ℝ)⁻¹ :=
  aux_sym_5701.aux_decl_130 (P := aux_sym_9261 D.L ℤ) b s.1 (fun e => det_ne_zero_lem_7 (R := ℝ) D.mem ((aux_decl_179 (aux_sym_9261 D.L ℤ)).trans (by rw [e, Int.cast_zero]))) (aux_lem_6183 s)
theorem aux_sym_8639 {v : aux_sym_3583 n ℚ} (s : ∀ i, aux_sym_1701 X (v i)) : ‖aux_sym_8218 v‖ ≤ X + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  show |(v i : ℝ)| ≤ _
  simpa using (K.AuxNs6209.aux_sym_1298 X _ (K.AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) (s i))).1
theorem aux_sym_1134 {e : aux_sym_3583 D.n ℚ} (t : ad D.L ℚ e ^ 3 = 0) : ad D.L ℝ (aux_sym_8218 e) ^ 3 = 0 := by
  rw [aux_eq_lem_11692]
  exact (map_pow (Rat.castHom ℝ).mapMatrix _ 3).symm.trans (by rw [t, map_zero])
theorem aux_sym_19 {t : Fin a → ℝ} (aux_sym_5420 : Antitone t) (t0 : ∀ j, 0 ≤ t j) : Antitone fun k => if c : k < a then t ⟨k, c⟩ else 0 := fun i j e => by
  dsimp only; split_ifs
  exacts [aux_sym_5420 e, by omega, t0 _, le_rfl]

end aux_sym_4729.AuxNs475.AuxNs1197
