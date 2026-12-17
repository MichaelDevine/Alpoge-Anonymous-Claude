import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74
import Proofs.Measure.MeasureIntegrableIntegral114
import Proofs.MvPolynomial.MvpolyMatrixDet214
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_10314
open aux_sym_6671 Polynomial
variable {R : ℕ}
theorem aux_lem_24355 {q : ℚ} (h : (aux_sym_10453 q).p R) : aux_sym_1701 R q := by
  have d : 1 ≤ R := q.den_pos.trans_le h.2
  refine ⟨C (q.den : ℤ) * X - C q.num, fun e => ?_, ?_, fun i => ?_, ?_⟩
  · have := congrArg (coeff · 1) e
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, coeff_zero] at this
    exact q.den_ne_zero (by exact_mod_cast this)
  · exact le_trans (by compute_degree) d
  · have a : (q.num.natAbs : ℤ) ≤ R := Nat.cast_le.2 h.1
    have b : (q.den : ℤ) ≤ R := Nat.cast_le.2 h.2
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp [Rat.den_mul_eq_num]
theorem aux_lem_15454 {q : ℚ} (h : aux_sym_1701 R q) : (aux_sym_10453 q).p R := ⟨by have := (aux_sym_6671.aux_sym_532.aux_sym_10103 h).1; show q.num.natAbs ≤ R; omega, (aux_sym_6671.aux_sym_532.aux_sym_10103 h).2⟩
theorem iff_of_matrix_lem_23 {σ τ : Type} {A : Matrix σ τ ℚ} : (aux_sym_10453 A).p R ↔ AuxNs4330 R A := ⟨fun h i j => aux_lem_24355 (h i j), fun h i j => aux_lem_15454 (h i j)⟩
theorem aux_iff_lem_965 {D : AuxStruct54} : (aux_sym_10453 D).p R ↔ aux_sym_2788 D R := ⟨fun ⟨_, l, a, b, c⟩ => ⟨a.trans l, ⟨b.1.trans l, fun i j k => (b.2 i j k).trans (by exact_mod_cast l)⟩,
  (aux_sym_10208 _).mono c l⟩, fun h => ⟨R, le_rfl, h⟩⟩
theorem aux_lem_27691 {n : ℕ} {y : aux_sym_3583 n ℝ} : (aux_sym_10208 y).p R ↔ auxDef_6426 ℝ R y := ⟨fun h j => h j.1, fun h i => h (i, ())⟩
theorem aux_sym_8505 {K : Type} [CommRing K] {x : K} {R' : ℕ} (h : aux_sym_1701 R x) (l : R ≤ R') : aux_sym_1701 R' x := (aux_sym_10208 fun _ : Unit => x).mono (fun _ => h) l ()
theorem aux_iff_lem_1909 {D : AuxStruct54} : (aux_sym_4942 D).p R ↔ aux_sym_5021.AuxNs3581 R D := ⟨fun ⟨s, _, l, J, m, E, r, A, P, a, b, c, d, e, f⟩ => ⟨aux_iff_lem_965.1 s, J, m, E, r, A, P, a, b, c, d,
  e.trans (IntermediateField.adjoin.mono _ _ _ fun _ h => ⟨h.1, aux_sym_8505 h.2 l⟩), fun i => ⟨(aux_sym_10208 _).mono (f i).1 l, (aux_sym_10208 _).mono (f i).2 l⟩⟩,
  fun h => ⟨aux_iff_lem_965.2 h.1, R, le_rfl, h.2⟩⟩
theorem aux_lem_27812 {D : AuxStruct54} {y t} (h : aux_sym_5021.AuxNs6845 R D y t) : (aux_sym_1100 D y t).p R := ⟨aux_iff_lem_1909.2 h.2.1, h.2.2.1, fun i => iff_of_matrix_lem_23.2 (h.2.2.2 i)⟩
theorem aux_lem_8760 {D H : AuxStruct54} {t φ c} (h : aux_sym_5021.AuxNs3941 R D t H φ c) : (aux_sym_4529 H φ c).p R := ⟨aux_iff_lem_965.2 h.2.1, iff_of_matrix_lem_23.2 h.2.2.1, h.2.2.2⟩
section
variable {D : AuxStruct54} {m k : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a e : aux_sym_5046 m ℚ} {y : aux_sym_3583 D.n ℝ} {φ : Matrix (Fin D.n) (Fin k) ℚ}
theorem aux_lem_29596 (h : aux_sym_5021.AuxNs6530 R ρ ψ a y φ e) : (aux_sym_7681 ρ ψ a φ e).p R := ⟨iff_of_matrix_lem_23.2 h.2.1, R, le_rfl, h.2.2⟩
theorem aux_lem_7586 (u : aux_sym_10278.AuxNs882 ρ ψ a y φ e) (h : (aux_sym_7681 ρ ψ a φ e).p R) : aux_sym_5021.AuxNs6530 R ρ ψ a y φ e := let ⟨s, _, l, Ψ, p, q⟩ := h
  ⟨u, iff_of_matrix_lem_23.1 s, Ψ, fun i j => ⟨(p i j).1.trans l, fun μ => aux_sym_8505 ((p i j).2 μ) l⟩, q⟩
end
theorem aux_lem_26595 {D : AuxStruct54} {y t} (h : aux_sym_5021.aux_sym_2857 R D y t) : aux_sym_10278.aux_sym_2857 D y t ∧ (aux_sym_5085 D y t).p R := let ⟨m, ρ, ψ, a, z, e, d, s, u⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.1⟩, aux_lem_27812 d.2, R, le_rfl, m, ρ, ψ, a, z, e, d.1, ⟨aux_lem_27812 d.2, s.1, fun i => iff_of_matrix_lem_23.2 (s.2.1 i), iff_of_matrix_lem_23.2 s.2.2.1,
    iff_of_matrix_lem_23.2 s.2.2.2.1, fun p => s.2.2.2.2.1 p.1 p.2, fun i => iff_of_matrix_lem_23.2 (s.2.2.2.2.2 i)⟩, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := u i
      ⟨H, φ, c, y', t', h1.1, h2.1, ⟨aux_lem_27812 h2, aux_lem_8760 h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, aux_sym_8244, aux_sym_10718⟩ := v j
        ⟨H', φ', c', e', g1.1, g2, aux_sym_8244, aux_sym_10718.1, aux_lem_8760 g1, aux_lem_29596 aux_sym_10718⟩⟩⟩
theorem aux_lem_10433 {D : AuxStruct54} (h : (aux_sym_10453 D).p R) : AuxNs915.aux_sym_9112 R D := ⟨(aux_iff_lem_965.1 h).2.1.1, fun i j k => by
  simpa [ad, Pi.single_apply] using (aux_iff_lem_965.1 h).2.1.2 i j k⟩
abbrev aux_sym_43 {F : ℕ → ℕ} (g : AuxStruct114 F) : Sc := ⟨F, g.mono, fun R => (AuxNs4961.aux_le_lem_8047 (j := 1) (by decide)).trans (g.le R)⟩
theorem aux_lem_14892 (F : ℕ → ℕ) (i : ℕ) : aux_sym_8270^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem aux_le_lem_1290 {F : ℕ → ℕ} (g : AuxStruct114 F) {h i : ℕ} (l : 7 * h ≤ i) (R : ℕ) : @aux_sym_8743 (aux_sym_43 g) (aux_sym_326 h) R ≤ aux_sym_8270^[i] F R := by
  rw [aux_lem_14892]
  exact @aux_lem_29977 (aux_sym_43 g) _ _ _ _ ((Nat.pow_le_pow_left (show 10 ^ 12 ≤ 99 ^ 7 by norm_num) h).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by decide) l))) le_rfl
variable [Sc]
theorem aux_lem_24470 : AuxStruct114 (aux_sym_8743 9) := ⟨fun _ _ => aux_lem_29977 le_rfl, aux_sym_4136 9⟩
theorem aux_eq_lem_14418 (R : ℕ) : aux_sym_8270 (aux_sym_8743 9) R = aux_sym_8743 891 R := (congrFun (Function.iterate_mul Sc.F 9 99) R).symm
end aux_sym_4729.aux_sym_10314
