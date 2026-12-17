import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.MvPolynomial.MvpolyRingHomFinsetLe4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly131

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxNs4093
open AuxNs4961
def aux_sym_1315 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem aux_sym_1315.const (n : ℕ) : aux_sym_1315 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem aux_sym_1315.aux_decl_6 : aux_sym_1315 1 fun X => X := fun _ _ => (pow_one _).ge
theorem aux_sym_1315.mul (h : aux_sym_1315 c f) (h' : aux_sym_1315 c' g) : aux_sym_1315 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem aux_sym_1315.add (h : aux_sym_1315 c f) (h' : aux_sym_1315 c' g) : aux_sym_1315 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem aux_sym_1315.pow (h : aux_sym_1315 c f) (n : ℕ) : aux_sym_1315 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
variable {R a n r N e : ℕ} (aux_sym_8675 : aux_sym_6058 R)
include aux_sym_8675
theorem aux_sym_373 (ha : a ≤ A 9 R) (hn : n ≤ R) (hr : r ≤ R) (hN : N ≤ R) (he : e ≤ A 9 R) : ∃ c ≤ A 40 R, aux_sym_1315 c fun M =>
    (a * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * r + 1) * (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e + 9) * (2 * M) + 1) := by
  constructor; constructor; swap
  · repeat' with_reducible first | exact aux_sym_1315.const _ | exact aux_sym_1315.aux_decl_6 | apply aux_sym_1315.add | apply aux_sym_1315.mul | apply aux_sym_1315.pow
  repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675
theorem aux_lem_17028 (ha : a ≤ R) (hn : n ≤ R) : (a * (R + 1) ^ n) ^ (1 + (2 * R + 1) * n + 1 + 1) ≤ A 9 R ∧ 1 + (2 * R + 1) * n + 1 + 1 + 1 ≤ A 9 R := by
  have : R ≤ R := le_rfl
  constructor <;> repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675
end aux_sym_4729.aux_sym_7103.AuxNs4093

namespace aux_sym_6671.aux_sym_7103.AuxNs1660
open Matrix aux_sym_6671.N aux_sym_6671.N.AuxNs2693 aux_sym_9078.aux_sym_3096
open Finsupp (degree single)
section
variable {k : IntermediateField ℚ ℂ} {D d e m r δ : ℕ} {A ι : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : aux_sym_6662 A N} {G : ι → A}
theorem aux_sym_3141 (h : ∀ i, aux_sym_7418 k R δ m (D ^ e) (G i)) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (s : Finset ι) :
    aux_sym_7418 k R δ m (D ^ ((e + 1) * s.card)) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_sym_7558
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (G _)]; exact ih.mul (h i) h0 h1 h2
theorem mvpoly_card_of_complex_lem [Fintype ι] {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ r) (q : ∀ ν, aux_sym_2788 k d (P.coeff ν))
    (a : d * (r + 1) ^ Fintype.card ι ∣ D) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (h : ∀ i, aux_sym_7418 k R δ m D (G i)) :
    aux_sym_7418 k R δ m (D ^ (1 + (2 * r + 1) * Fintype.card ι + 1 + 1)) (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', pow_succ]
  refine aux_lem_13047 (fun ν hν => aux_sym_7418.mul (aux_lem_23750 ((q ν).up ((dvd_of_mul_right_dvd a).trans (by simp)) (by positivity)))
    (aux_sym_3141 (fun i => ?_) h0 h1 h2 _) h0 h1 h2) ((aux_sym_4729.aux_sym_4970.card_le_of_mvpoly_lem_4 p).trans (Nat.le_of_dvd h0 (dvd_of_mul_left_dvd a)))
  exact (aux_sym_7418.pow (e := 1) ((pow_one D).symm ▸ h i) h0 h1 h2 _).le h0 h1 (Nat.mul_le_mul_left 2 (aux_sym_4729.aux_sym_4970.aux_lem_171 p hν i))
end

theorem aux_lem_5793 : aux_sym_4729.aux_sym_7103.mvpolyDetComplexDef_5 := by
  intro A _ _ N R ι _ n G b b' P Q l Λ k aux_sym_6930 d aux_sym_8675 aux_sym_8706 cd d0 aux_sym_2682 dg h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241
  haveI := aux_sym_8706.1
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D₀, e, s0, aux_sym_7014, aux_sym_619, s1, s2, aux_sym_7098⟩ : ∃ D₀ e, 0 < D₀ ∧ D₀ ≤ aux_sym_4729.A 9 aux_sym_6930 ∧ e + 1 ≤ aux_sym_4729.A 9 aux_sym_6930 ∧ d ∣ D₀ ∧ (∀ t r, aux_sym_2788 k D₀ (J t r)) ∧
      ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 0 < D → 0 < δ → (∀ t, aux_sym_7418 k R δ m D (G t)) → 0 < e ∧
        aux_sym_7418 k R δ m (D ^ e) (MvPolynomial.aeval G P) ∧ ∀ t r, aux_sym_7418 k R δ m (D ^ e) (MvPolynomial.aeval G (Q t r)) := by
    have u := aux_sym_4729.aux_sym_7103.AuxNs4093.aux_lem_17028 aux_sym_8675 aux_sym_2682 (show Fintype.card ι ≤ aux_sym_6930 by omega)
    have v := dvd_pow_self (d * (aux_sym_6930 + 1) ^ Fintype.card ι) (Nat.succ_ne_zero (1 + (2 * aux_sym_6930 + 1) * Fintype.card ι + 1))
    refine ⟨_, _, by positivity, u.1, u.2, dvd_of_mul_right_dvd v, fun t r => ?_, fun D δ m a1 a2 a3 aux_sym_6438 aux_sym_6135 => ⟨Nat.succ_pos _,
      mvpoly_card_of_complex_lem dg.1 (fun ν => (h1 ν).1) (v.trans a1) a3 aux_sym_6438 a2 aux_sym_6135, fun t r =>
        mvpoly_card_of_complex_lem (dg.2 t r) (fun ν => (h1 ν).2 t r) (v.trans a1) a3 aux_sym_6438 a2 aux_sym_6135⟩⟩
    rw [← aux_sym_5952]
    exact aux_iff_lem_1556.1 (mvpoly_card_of_complex_lem (m := 0) (dg.2 t r) (fun ν => (h1 ν).2 t r) dvd_rfl (by positivity) one_pos (one_dvd _) fun i =>
      aux_iff_lem_1556.2 fun w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ aux_sym_2788.up (h4 i) (dvd_mul_right _ _) (by positivity)) [] le_rfl
  have aux_sym_9858 : aux_sym_2788 k D₀ l := aux_sym_2788.up h2 s1 s0
  have aux_sym_4813 : ∀ a, aux_sym_2788 k D₀ (Λ a) := fun a => aux_sym_2788.up (h3 a).1 s1 s0
  have aux_sym_2697 : ∀ a r, aux_sym_2788 k D₀ (R.aux_sym_3864 [a] (G (b r))) := fun a r => aux_sym_2788.up ((h3 a).2 r) s1 s0
  have aux_sym_6329 : ∀ t, aux_sym_2788 k D₀ (R.ev (G t)) := fun t => aux_sym_2788.up (h4 t) s1 s0
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ →
      (∀ t, aux_sym_7418 k R δ m D (G t)) → aux_sym_7418 k R δ m (D ^ (e + 1)) (F o)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], fun D δ m a1 a2 a3 aux_sym_6438 aux_sym_6135 => ?x⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((aux_sym_5952 _ _).trans (R.ev.commutes _).symm)), fun D δ m a1 a2 a3 aux_sym_6438 aux_sym_6135 => ?y⟩, fun a t => ?_⟩
    case x =>
      simp only [Option.elim, sub_eq_add_neg]
      exact (aux_sym_7558.le (by omega) aux_sym_6438 e.zero_le).add (aux_sym_7098 D δ m a1 a2 (by omega) aux_sym_6438 aux_sym_6135).2.1.aux_sym_191 a3
    case y =>
      have u := aux_sym_7098 D δ m a1 a2 (by omega) aux_sym_6438 aux_sym_6135
      simp only [Option.elim, sub_eq_add_neg]
      exact (u.2.2 _ _).add (aux_lem_23750 ((s2 _ _).up (a1.trans (dvd_pow_self D u.1.ne')) (by positivity))).aux_sym_191 a3
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← aux_sym_10106, Algebra.smul_def]
    ring
  generalize e + 1 = e' at aux_sym_619 f1
  obtain ⟨c, c1, hc⟩ := aux_sym_4729.aux_sym_7103.AuxNs4093.aux_sym_373 aux_sym_8675 aux_sym_7014 (show n ≤ aux_sym_6930 by omega) aux_sym_8706.2.1 (show N ≤ aux_sym_6930 by omega) aux_sym_619
  refine ⟨c, c1, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ aux_sym_3409 N M, ∀ r s, aux_sym_2788 k (D ^ (M + 2))
      (((l * aux_sym_176 Λ ν) • (1 : aux_sym_5046 n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine aux_sym_2788.add (D := D ^ (M + 1)) ?_ ((s2 _ _).aux_sym_191.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((of_complex_lem_522 (fun a => (aux_sym_4813 a).up a1 (by omega)) ν).le (by omega) (aux_sym_3611.1 hν)).mul (aux_sym_9858.up a1 (by omega))
    · rw [smul_zero]
      exact aux_lem_20205
  have aux_sym_6544 : ∀ D, D₀ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have aux_sym_6438 := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd a3, dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans aux_sym_6438, (Nat.factorial_le le_self_add).trans aux_sym_6438⟩
  have aux_sym_1186 := aux_sym_6544 _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, aux_sym_7858, aux_sym_755⟩ := finrank_le_of_complex_finset_lem (aux_sym_3409 N M) (by positivity) (fun ν hν => det_of_matrix_complex_lem_2 aux_sym_1186.2.2.2
    (n1 _ aux_sym_1186.1 (le_add_self.trans aux_sym_1186.2.2.1) ν hν)) card_le_lem_342
  obtain ⟨g1, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := aux_sym_6544 D e1 e2
  have aux_sym_9071 : ∀ ν ∈ aux_sym_3409 N M, ∀ r s, aux_sym_2788 k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * aux_sym_176 Λ ν) • (1 : aux_sym_5046 n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (det_of_matrix_complex_lem_2 aux_sym_1654 fun i j => ?_).mul (aux_sym_755 ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [aux_lem_2008 (by positivity), aux_lem_20205, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, aux_sym_7418 k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (aux_sym_6329 t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have aux_sym_4651 := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans aux_sym_8244
    have aux_sym_2778 : ∀ t, aux_sym_2788 k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.aux_sym_3864 (a :: w) (G t) - ∑ r, J t r * R.aux_sym_3864 (a :: w) (G (b r))) := fun t => by
      rw [aux_sym_6662.aux_sym_3864, f2, (aux_lem_29671 R w).map_add, sum_eq_of_finset_lem_112, sum_eq_of_finset_lem_112]
      simp only [(aux_lem_29671 R w).map_smul, smul_eq_mul, aux_sym_6662.aux_sym_3864]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine sum_mem_of_complex_finset_lem_18 (fun o _ => (aux_lem_12464 (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ aux_sym_4651) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [aux_sym_6662.aux_sym_3864, (f1 _).1, zero_mul]; exact aux_lem_20205
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((f1 _).2 D δ _ g1 aux_sym_4651 (by omega) δ0 ih (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, aux_sym_2788 k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.aux_sym_3864 (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (aux_sym_2697 a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := aux_sym_133 Λ (a :: a' :: w)
        have v3 := h_step_21241 (a :: a' :: w) (by simp)
        simp only [aux_sym_5952, v2] at v3
        refine (congrArg _ (sum_eq_of_det_complex_lem_2 v3 (x := fun r => R.aux_sym_3864 (a :: a' :: w) (G (b r))) ?_ r)).mp
          (sum_of_complex_card_lem (aux_sym_9071 ν (aux_sym_3611.2 (v1.trans_le hm)) r) (fun s => aux_sym_2778 (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.aux_sym_3864 (a :: w) (G t)) (∑ r, J t r * R.aux_sym_3864 (a :: w) (G (b r)))]
    refine (((aux_sym_2778 t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (sum_of_complex_card_lem (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans aux_sym_10718)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine of_complex_lem_472 (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (aux_sym_7858.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _
end aux_sym_6671.aux_sym_7103.AuxNs1660
