import Proofs.General.AuxLemmas597
import Proofs.Matrix.MatrixDistNnrealLe
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Matrix.MatrixAlgHomZmodLe4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open aux_sym_5167.aux_sym_10058.AuxNs4887.AuxNs4321 NumberField aux_sym_349

namespace AuxNs4601
section Pair
variable {A : AuxStruct6} {P : A.aux_sym_7730} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : AuxNs265 P.1} {u y z : Fin (K + 2) → (A.aux_sym_81 P).M.F}
  {x z' : (A.aux_sym_81 P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (aux_sym_182 v • y v) ≤ 2)
  (hx : dist x (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t)) ≤ 1)
include hd hu hx

theorem dist_sum_le_of_zmod_lem_10 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => aux_sym_182 v • z v) (auxDef_5373 t))
      ((∑ v : Fin (K + 2), aux_sym_182 v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), aux_sym_182 v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have aux_sym_10973 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 (N := fun v => algHomZmodDef_7 (N v : ZMod P.1)) (AuxNs2799.aux_injective_lem_13.comp inj) u
    (fun v => aux_sym_182 v • z v) (auxDef_5373 t)).1
  have sum : ∑ v, dist (u v) (aux_sym_182 v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (aux_sym_182 v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have aux_sym_9805 := dist_triangle (u v) (aux_sym_182 v • y v) (aux_sym_182 v • z v)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem] at aux_sym_9805
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (aux_sym_182 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_lem_825]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (aux_sym_10973.trans sum)) exact).trans_eq (by ring))

theorem le_of_zmod_dist_lem_10 (aux_sym_8482 : distNnrealDef_2) {r ρ μ : ℝ} (aux_sym_6612 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, aux_sym_2804 (y v) = ρ)
    (hz : ∀ v, aux_sym_2804 (z v) = r) (hr : aux_sym_2804 z' = r) (mean : z'.aux_sym_181 = 0)
    (aux_sym_5632 : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ aux_sym_6129 (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ aux_sym_2804 x.aux_sym_2728 * r := by
  have hm : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have aux_sym_4169 := dist_sum_le_lem_9 aux_sym_8482 aux_sym_6612 he hz hy hd hu
  have aux_sym_3679 := dist_le_lem_5 z' (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t)) x
  have cs := (abs_le.1 (aux_le_lem_2748 x.aux_sym_2728 z'.aux_sym_2728)).2
  have c₂ := mul_le_mul_of_nonneg_left ((aux_sym_6440.aux_le_lem_2853 hm _).trans_eq hr) (aux_sym_6881 x.aux_sym_2728)
  rw [aux_sym_6440.aux_eq_lem_6867 hm, mean, mul_zero, sub_zero, aux_sym_876] at cs
  rw [hr, dist_comm, aux_sym_876] at aux_sym_3679
  linarith [mul_le_mul_of_nonneg_left hx aux_sym_6612.le]
end Pair

variable {A : AuxStruct6}
theorem aux_eq_lem_12875 (P : A.aux_sym_7730) (y : A.M.F) : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, AuxStruct6.aux_eq_lem_3563, AuxStruct6.aux_eq_lem_16622]

theorem le_of_dist_lem_10 (P : A.aux_sym_7730) {y y' : A.M.F} {z z' : (A.aux_sym_81 P).M.F} {e : ℝ} (h : dist (A.auxDef_6224 P y) z ≤ e)
    (h' : dist (A.auxDef_6224 P y') z' ≤ e) (mean : z.aux_sym_181 = 0) : aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 ≤ aux_sym_6129 z' z + (aux_sym_2804 y.aux_sym_2728 + aux_sym_2804 z') * e := by
  have hm : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have red := AuxStruct6.aux_le_lem_2150 P y.aux_sym_2728 y'.aux_sym_2728
  have a := dist_le_lem_5 (A.auxDef_6224 P y.aux_sym_2728) (A.auxDef_6224 P y'.aux_sym_2728) z'.aux_sym_2728
  have b := dist_le_lem_5 z'.aux_sym_2728 (A.auxDef_6224 P y.aux_sym_2728) z.aux_sym_2728
  rw [AuxStruct6.aux_eq_lem_7953, aux_sym_876 _ z'.aux_sym_2728] at a
  rw [aux_sym_6440.aux_eq_lem_6867 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((aux_sym_6440.dist_le_lem_184 hm _ _).trans h') (aux_sym_6881 y.aux_sym_2728)
  have b' := mul_le_mul (aux_sym_6440.aux_le_lem_2853 hm z') ((aux_sym_6440.dist_le_lem_184 hm _ _).trans h) dist_nonneg (aux_sym_6881 z')
  rw [← aux_eq_lem_12875] at a' b'
  linarith

theorem aux_lem_10597 {y : A.M.F} {ρ : ℕ} (fin : A.AuxNs1526 y) (aux_sym_5829 : aux_sym_10033.AuxNs2652 y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.AuxNs12 ρ (aux_sym_182 v * A.D y) y' ∧ dist y' (aux_sym_182 v • y) ≤ 2 := by
  unfold aux_sym_182
  split_ifs
  · exact ⟨y, ⟨fin, aux_sym_5829, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, aux_sym_3679⟩ := A.dist_le_of_nnreal_lem_53 fin aux_sym_5829.aux_sym_7862 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, aux_sym_3679⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem aux_le_lem_447 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem aux_injective_lem_356 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem aux_lem_13916 {s : A.AuxStruct4} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.AuxStruct4) * (Q : A.AuxStruct4) : A.AuxStruct4) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end AuxNs4601

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
