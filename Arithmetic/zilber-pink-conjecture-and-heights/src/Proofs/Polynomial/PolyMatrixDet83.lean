import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly102
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly131

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs822
open Polynomial aux_sym_4729.aux_sym_7103.AuxNs238
open aux_sym_4729.K (aux_sym_2733 aux_sym_5 aux_sym_10768)
theorem aux_lem_32721 : aux_sym_4729.aux_sym_7103.auxDef_9964 := fun r f b dg cf hf hd => by
  classical
  have : aux_sym_2733 (aux_sym_10768 b) f.natDegree 0 := ⟨dg⟩
  have : aux_sym_2733 (aux_sym_10768 b) (f.coeff 0).natAbs 0 := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (cf 0))⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Bool → Fin f.natDegree) = n := ⟨_, rfl⟩
  have : aux_sym_2733 (aux_sym_10768 b) n 1 := ⟨hn ▸ aux_sym_5 _ _ _⟩
  obtain ⟨R, aux_sym_6736, aux_sym_7689, aux_sym_4211⟩ := poly_eval_eq_zero_of_card_lem hf hd cf hn
  obtain ⟨c, _, hc₀⟩ : aux_sym_2723 (aux_sym_10768 b) 9 fun U => n.factorial * (U + 2 * r) ^ n := aux_sym_8800.ex (by
    repeat' with_reducible first
      | exact aux_sym_8800.const (aux_sym_5 _ _ _) | exact aux_sym_8800.aux_decl_6 | apply aux_sym_8800.add | apply aux_sym_8800.mul | refine aux_sym_8800.pow ?_ (aux_sym_5 _ _ _))
  have hc := fun U h u e => (aux_sym_7689 U h e).trans (hc₀ U u)
  obtain ⟨T, _, hT⟩ : ∃ T : ℕ, aux_sym_2733 (aux_sym_10768 b) T 9 ∧ ∀ h : ℤ, T ≤ h.natAbs → R.eval h ≠ 0 ∧ f.divX.eval h ≠ 0 :=
    ⟨n * (2 * r) + r + 2, ⟨aux_sym_5 _ _ _⟩, fun h e => ⟨fun z => by have := aux_sym_4211 h z; omega, fun z => by
      have := (aux_sym_4729.K.AuxNs366.aux_sym_1298 r _ (aux_sym_4729.K.P.aux_sym_2284 (Int.castRingHom ℂ) (z := h) ⟨f.divX, fun e => hd.ne' (by
        rw [divX_eq_zero_iff.1 e, natDegree_C]), natDegree_divX_le.trans dg, fun i => coeff_divX (p := f) ▸ cf _,
          (congrFun (coe_aeval_eq_eval h) _).trans z⟩)).1
      rw [eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at this
      have : h.natAbs ≤ r + 1 := by exact_mod_cast this
      omega⟩⟩
  obtain ⟨c', lc, hc'⟩ : aux_sym_2723 (aux_sym_10768 b) 30 fun Z => (T * (4 * Z) + 2) ^ (c * 4) + ((f.coeff 0).natAbs + T + 1) + T * (4 * Z) := aux_sym_8800.ex (by
    repeat' with_reducible first
      | exact aux_sym_8800.const (aux_sym_5 _ _ _) | exact aux_sym_8800.aux_decl_6 | apply aux_sym_8800.add | apply aux_sym_8800.mul | refine aux_sym_8800.pow ?_ (aux_sym_5 _ _ _))
  refine ⟨c', lc.le, fun Z N aux_sym_5944 aux_sym_3759 hN => by_contra fun H => ?_⟩
  specialize hc (T * (4 * Z) + 2)
  specialize hc' Z aux_sym_5944
  have aux_sym_4540 : ∀ h : ℤ, h.natAbs ≤ 4 * Z → (R.eval (T * h)).natAbs ≤ (T * (4 * Z) + 2) ^ c := fun h e =>
    hc _ (Nat.le_add_left _ _) (by rw [Int.natAbs_mul]; exact (Nat.mul_le_mul_left T e).trans (Nat.le_add_right _ _))
  have aux_sym_9513 : 0 < (T * (4 * Z) + 2) ^ c := by positivity
  simp only [pow_mul] at hc'
  generalize (T * (4 * Z) + 2) ^ c = U at hc' aux_sym_4540 aux_sym_9513
  let a := fun i : ℕ => U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i
  let F := fun i => (f.eval (a i : ℤ)).natAbs
  have aux_sym_5369 : ∀ i, U ^ 4 + 1 ≤ F i := fun i => by
    have h1 := Nat.le_mul_of_pos_right (a i) (Int.natAbs_pos.2 (hT (a i) (by simp only [a, Int.natAbs_natCast]; omega)).2)
    have h2 := congrArg (eval (a i : ℤ)) (X_mul_divX_add f)
    have h3 := Int.natAbs_mul (a i) (f.divX.eval (a i : ℤ))
    rw [eval_add, eval_mul, eval_X, eval_C] at h2
    have h4 : a i = U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i := rfl
    rw [Int.natAbs_natCast] at h3
    simp only [F, ← h2]
    omega
  have aux_sym_849 : ∀ i, F i ≠ 0 := fun i => (Nat.succ_pos _).trans_le (aux_sym_5369 i) |>.ne'
  let S := Finset.range Z ∪ N.natAbs.primeFactors
  have S1 : S.card ≤ 2 * Z := by
    have h1 : 2 ^ N.natAbs.primeFactors.card ≤ 2 ^ Z := (Finset.pow_card_le_prod _ id 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le).trans ((Nat.le_of_dvd (Int.natAbs_pos.2 aux_sym_3759) (Nat.prod_primeFactors_dvd _)).trans
        (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hN))
    have h2 := Finset.card_union_le (Finset.range Z) N.natAbs.primeFactors
    rw [Nat.pow_le_pow_iff_right one_lt_two] at h1
    rw [Finset.card_range] at h2
    exact h2.trans (by omega)
  have aux_sym_7370 : ∀ p, p.Prime → p ∉ S → ∀ i < 4 * Z, ¬ p ∣ F i := fun p hp hS i hi e => H ⟨p, a i, hp,
    not_lt.1 fun c => hS (Finset.mem_union_left _ (Finset.mem_range.2 c)), fun c => hS (Finset.mem_union_right _
      (hp.mem_primeFactors (Int.natCast_dvd.1 c) (Int.natAbs_ne_zero.2 aux_sym_3759))), by
        rw [Nat.abs_cast]
        exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left T hi.le) _).trans hc', Int.natAbs_ne_zero.1 (aux_sym_849 i), Int.natCast_dvd.2 e⟩
  choose j aux_sym_7167 aux_sym_4350 using fun p : ℕ => Finset.exists_max_image (Finset.range (4 * Z)) (fun i => (F i).factorization p)
    ⟨0, Finset.mem_range.2 (by omega)⟩
  let W := (Finset.Icc (-(4 * Z) : ℤ) (4 * Z)).erase 0
  have aux_sym_5737 : ∀ h ≠ 0, (R.eval (T * h : ℤ)).natAbs ≠ 0 := fun h e => Int.natAbs_ne_zero.2 (hT _ (by
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_right T (Int.natAbs_pos.2 e))).1
  have aux_sym_4170 := Finset.prod_ne_zero_iff.2 fun h (e : h ∈ W) => aux_sym_5737 h (Finset.mem_erase.1 e).1
  have aux_sym_3308 : ∏ i ∈ Finset.range (4 * Z) \ S.image j, F i ∣ ∏ h ∈ W, (R.eval (T * h : ℤ)).natAbs := by
    refine (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_849 i) aux_sym_4170).1 fun p hp => ?_
    rw [Nat.factorization_prod_apply fun i _ => aux_sym_849 i, Nat.factorization_prod_apply fun h e => aux_sym_5737 h (Finset.mem_erase.1 e).1]
    by_cases hS : p ∈ S
    swap
    · exact (Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd
        (aux_sym_7370 p hp hS i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1))).trans_le (Nat.zero_le _)
    have ne : ∀ i ∈ Finset.range (4 * Z) \ S.image j, (i : ℤ) - j p ≠ 0 := fun i hi e =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_image.2 ⟨p, hS, by omega⟩)
    refine (Finset.sum_le_sum (g := fun i : ℕ => (R.eval (T * ((i : ℤ) - j p))).natAbs.factorization p) fun i hi => ?_).trans
      ((Finset.sum_image (f := fun h => (R.eval (T * h : ℤ)).natAbs.factorization p) (g := fun i : ℕ => (i : ℤ) - j p)
        fun i _ i' _ e => by simpa using e).ge.trans (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun i hi => ?_)))
    · have := aux_sym_6736 _ (a i) (a (j p)) (Int.natCast_dvd.2 (Nat.ordProj_dvd (F i) p)) (Int.natCast_dvd.2
        ((hp.pow_dvd_iff_le_factorization (aux_sym_849 _)).2 (aux_sym_4350 p i (Finset.mem_sdiff.1 hi).1)))
      rw [show (a i : ℤ) - a (j p) = T * (i - j p) by simp only [a]; push_cast; ring] at this
      exact (hp.pow_dvd_iff_le_factorization (aux_sym_5737 _ (ne i hi))).1 (Int.natCast_dvd.1 this)
    · have h1 := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
      have h2 := Finset.mem_range.1 (aux_sym_7167 p)
      exact Finset.mem_erase.2 ⟨ne i hi, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have c1 : 2 * Z ≤ (Finset.range (4 * Z) \ S.image j).card := by
    have h1 := Finset.le_card_sdiff (S.image j) (Finset.range (4 * Z))
    have h2 := Finset.card_image_le (s := S) (f := j)
    rw [Finset.card_range] at h1
    omega
  have c2 : W.card = 4 * (2 * Z) := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  refine (Nat.pow_lt_pow_left (Nat.lt_succ_self (U ^ 4)) (n := 2 * Z) (by omega)).not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos _) c1).trans ((Finset.pow_card_le_prod _ _ _ fun i _ => aux_sym_5369 i).trans
      ((Nat.le_of_dvd aux_sym_4170.bot_lt aux_sym_3308).trans ((Finset.prod_le_pow_card _ _ U fun h e => aux_sym_4540 h ?_).trans_eq (by rw [c2, pow_mul])))))
  have := Finset.mem_Icc.1 (Finset.mem_erase.1 e).2
  omega
end aux_sym_6671.H.AuxNs822

namespace aux_sym_6671.aux_sym_7103.AuxNs1660
open Matrix aux_sym_6671.N aux_sym_6671.N.AuxNs2693 aux_sym_9078.aux_sym_3096 aux_sym_4729.aux_sym_7103.AuxNs238
open Finsupp (degree single)
open aux_sym_4729.K (aux_sym_2733 aux_sym_5 aux_sym_10768)
theorem aux_lem_27065 : aux_sym_4729.aux_sym_7103.auxDef_2568 := fun r k N j b l => by
  have : aux_sym_2733 (aux_sym_10768 b) N 0 := ⟨le_of_add_le_left l⟩
  have : aux_sym_2733 (aux_sym_10768 b) j 0 := ⟨le_of_add_le_right l⟩
  obtain ⟨c, lc, hc⟩ : aux_sym_2723 (aux_sym_10768 b) 30 fun X =>
    (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := aux_sym_8800.ex (by
    repeat' with_reducible first
      | exact aux_sym_8800.const (aux_sym_5 _ _ _) | exact aux_sym_8800.aux_decl_6 | apply aux_sym_8800.add | apply aux_sym_8800.mul | refine aux_sym_8800.pow ?_ (nb _ _ _))
  refine ⟨c, lc.le, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, aux_sym_5663⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.aux_sym_5969 φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, aux_sym_2788 k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := le_of_complex_lem_76 h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have aux_sym_3055 : ∀ i, aux_sym_7418 k R 1 (M + 1) (D ^ 1) (φ i) := fun i => aux_iff_lem_1556.2 fun w hw => aux_sym_5663 _ (.inl ⟨i, w, hw, rfl⟩)
  have aux_sym_2416 : ∀ g a b, aux_sym_2788 k (D ^ 1) (T g a b) := fun g a b => aux_sym_5663 _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have aux_sym_9490 : ∀ g i, aux_sym_7418 k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (aux_iff_lem_1556.2 fun w hw => aux_sym_2788.le (pow_add D _ _ ▸ eq_of_alg_hom_complex_lem_8 (h1 g) (aux_sym_2416 g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => aux_iff_lem_1556.1 (aux_sym_3055 i) u (c.trans_le hw)) d0 (by omega)).smul ((det_of_matrix_complex_lem_2 ((Nat.factorial_le N.le_succ).trans d1) (aux_sym_2416 g)).pow j)
  refine of_complex_lem_472 (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (aux_iff_lem_1556.1 (aux_sym_3055 i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine aux_iff_lem_1556.1 (((det_lem_57 (fun i => ?_) d1 d2).mul ((det_lem_57 (fun i => aux_sym_3055 _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (aux_sym_5663 z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [aux_sym_9490 _ _, (aux_sym_3055 _).le d0 one_pos (by omega)]
end aux_sym_6671.aux_sym_7103.AuxNs1660
