import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.Matrix.MatrixComplexFinset9
import Proofs.Polynomial.PolyMatrixDetLe6
import Proofs.Matrix.MatrixDetTraceNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_5562
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_2859 (aux_sym_3395)
open aux_sym_4729 (A aux_sym_6058)
variable {n R c : ℕ}

theorem aux_le_lem_9369 (x : ℕ) : aux_sym_3620.E 1 x ≤ A 1 x := by
  have t : ∀ k, aux_sym_3620.aux_sym_8248 k x ≤ ack 4 (x + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 x).le
    | succ k ih =>
      have : 2 ^ aux_sym_3620.aux_sym_8248 k x ≤ 2 ^ ack 4 (x + k) := Nat.pow_le_pow_right two_pos ih
      have := Nat.two_pow_pos (ack 4 (x + k))
      rw [← add_assoc, ack_succ_succ, ack_three, pow_add]
      change 2 ^ aux_sym_3620.aux_sym_8248 k x ≤ 2 ^ ack 4 (x + k) * 8 - 3
      omega
  exact (t x).trans ((ack_mono_right 4 (by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 x).le)
theorem aux_lem_31975 (b : aux_sym_6058 R) : aux_sym_6058 (A 1 R) := le_trans b (lt_ack_right 6 R).le
theorem aux_le_lem_9874 (b : aux_sym_6058 R) : (aux_sym_4729.K.aux_decl_436 0 (aux_lem_31975 b)).aux_sym_326 99 ≤ A 9 R := by
  have t : ∀ x j, (ack 4)^[j] x ≤ ack 5 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 5 x).le
    | succ j ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 4 ih
  have u : ∀ x, aux_sym_6058 x → ack 5 (x + 99) ≤ ack 6 (ack 6 x) := fun x h => ack_le_ack (by omega)
    (le_trans (by rw [ack_two]; unfold aux_sym_6058 at h; omega) (ack_le_ack (by omega : 2 ≤ 6) (le_refl x)))
  exact ((t _ 99).trans (u _ (aux_lem_31975 b))).trans
    (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) (by omega : 3 ≤ 9) R)
theorem eval_le_of_poly_lem_2 (p : Polynomial ℕ) (x : ℕ) : p.eval x + 1 ≤ (x + 2) ^ p.eval 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, pow_add]
    exact le_trans (by nlinarith [Nat.zero_le (p.eval x * q.eval x)]) (Nat.mul_le_mul hp hq)
  | monomial k a =>
    have h : 1 + x ^ k ≤ (x + 2) ^ 2 ^ k := by
      have := Nat.pow_le_pow_left (Nat.le_add_right x 2) k
      have := Nat.pow_pos (n := k) (by omega : 0 < x + 2)
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := k)))
      rw [pow_succ, mul_add]
      omega
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, pow_mul', add_comm]
    exact le_trans (by exact_mod_cast one_add_mul_le_pow (a := ((x ^ k : ℕ) : ℤ)) (by omega) a) (Nat.pow_le_pow_left h a)
def aux_sym_2312 (n c : ℕ) : Prop := ∀ (W : aux_sym_5898 n) X, AuxNs200 W X → AuxNs4273 W ((X + 2) ^ c)
theorem aux_le_lem_1791 (g : aux_sym_6058 R) (l : n ≤ R) : ∃ c ≤ A 1 R, aux_sym_2312 n c := by
  obtain ⟨c, lc, H⟩ := aux_sym_2859.Z.aux_lem_9389 (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc.trans (aux_le_lem_9369 R), fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : aux_sym_5046 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (aux_sym_7755 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ aux_sym_2859.aux_sym_1099 _ from fun _ => aux_sym_2859.Z.trace_eq_zero_of_matrix_submodule_lem_2 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (aux_sym_3395 z) (aux_sym_7755 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem aux_sym_2312.aux_sym_23 (H : aux_sym_2312 n c) (V : aux_sym_5898 n) (X : ℕ) (h : AuxNs4273 V X) : AuxNs200 V ((X + 2) ^ c) := by
  have m : ∀ w, w ∈ ⨅ x ∈ V, aux_decl_262 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (aux_sym_294 (W := aux_decl_262 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (aux_sym_7755 a ∈ ⨅ x ∈ V, aux_decl_262 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (aux_sym_294 (W := aux_decl_262 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : AuxStruct54} (s : aux_sym_4729.aux_sym_270 D.L R)
include s
theorem aux_le_lem_10107 (a : aux_sym_3583 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * R) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact aux_sym_2926 b fun l => s.2 l i j
theorem aux_le_lem_8225 (i j) : |aux_sym_9261 D.L ℤ i j| ≤ (D.n * (D.n * (R * R) * 1) : ℕ) := by
  have := aux_sym_2926 (f := fun k => ∑ l, D.L.c i k l * D.L.c j l k) (g := fun _ => 1) (b := 1) (fun k => aux_sym_2926 (s.2 i k) fun l => s.2 j l k) fun _ => le_rfl
  simp only [mul_one] at this ⊢
  exact this

end aux_sym_6671.aux_sym_2902.aux_sym_5562
