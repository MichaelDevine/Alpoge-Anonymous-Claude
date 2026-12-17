module
public import Proofs.NumberField.NumberFieldPolyCoeff2
public import Proofs.NumberField.NumberFieldPolyFinrank6
public import Proofs.Polynomial.PolyComplexNormLe9
public import Proofs.NumberField.NumberFieldPolyLocalizationNeZero
public import Proofs.Polynomial.PolyMatrixCoeff2

@[expose] public section

noncomputable section

namespace AuxNs3019

open Polynomial aux_sym_4157

def polyCoeffEvalDef_6 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], 3 ≤ polyComplexDef_17 f → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ n : ℤ, f.eval n ≠ 0 → primeDef_135 (f.eval n) → |n| ≤ (B f.natDegree H : ℤ)

def finsetSumDef_25 (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ :=
  ((e + 1) * (2 ^ e * (e + 1) * H)) ^ 2 * auxDef_4771 e (2 ^ e * (e + 1) * H) ^ 4 *
    (∑ a ∈ Finset.range (e + 1), K a (2 ^ e * (e + 1) * H) 3) ^ 4

private theorem aux_lem_27368 {a b m K R x y : ℤ} (hab : a * b = K * m) (hxy : x * a + y * b = R)
    (hm : primeDef_135 m) : aux_sym_9553 a.natAbs ^ 2 ∣ (a * (K * R) ^ 2).natAbs := by
  rw [← Int.natCast_dvd, aux_sym_9553]
  push_cast
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
  · exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)).pow
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    by_cases h_step_11496 : (p : ℤ) ∣ K * R
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h_step_11496 2) a
    · have hK : ¬(p : ℤ) ∣ K := fun h => h_step_11496 (dvd_mul_of_dvd_left h R)
      have hR : ¬(p : ℤ) ∣ R := fun h => h_step_11496 (dvd_mul_of_dvd_right h K)
      have aux_sym_6094 : (p : ℤ) ∣ m := by
        have : (p : ℤ) ∣ K * m := by rw [← hab]; exact dvd_mul_of_dvd_left hpa b
        exact (hpr.dvd_or_dvd this).resolve_left hK
      have hp2 : (p : ℤ) ^ 2 ∣ a * b := by rw [hab]; exact dvd_mul_of_dvd_right (hm p hpp aux_sym_6094) K
      have hpb : ¬(p : ℤ) ∣ b := fun h => hR (by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpa x) (dvd_mul_of_dvd_right h y))
      have hcop : IsCoprime ((p : ℤ) ^ 2) b :=
        (hpr.irreducible.coprime_iff_not_dvd.mpr hpb).pow_left
      exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right hp2) _

private theorem poly_eval_le_lem_3 (P : ℤ[X]) {n : ℤ} (hn : n ≠ 0) :
    (P.eval n).natAbs ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * n.natAbs ^ P.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Int.natAbs_pos.mpr hn)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem aux_le_lem_10679 {x : ℤ} {H : ℕ} (h : |x| ≤ (H : ℤ)) : x.natAbs ≤ H := by
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem aux_lem_33203 {K : ℕ → ℕ → ℕ → ℕ} (h : polyCoeffEvalDef_5 K) :
    polyCoeffEvalDef_6 (finsetSumDef_25 K) := by
  intro f hf H hH n aux_sym_875 aux_sym_5406
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp [polyComplexDef_17] at hf
  obtain ⟨A, B, hAB, hcop, hsep, aux_sym_8921⟩ := poly_le_lem_60 f hf
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e := ⟨_, rfl⟩
  obtain ⟨H', h_step_47210⟩ : ∃ H', 2 ^ e * (e + 1) * H = H' := ⟨_, rfl⟩
  rw [he, finsetSumDef_25, h_step_47210]
  have h_step_37854 : A ≠ 0 := by
    rintro rfl
    exact aux_sym_706 (by rw [← hAB, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact aux_sym_706 (by rw [← hAB, mul_zero])
  have h_step_36526 : A.natDegree + B.natDegree = e := by rw [← he, ← hAB, natDegree_mul h_step_37854 hB0]
  have h_step_30459 := coeff_le_of_poly_lem_40 aux_sym_706 hAB he.le hH
  have hBc := coeff_le_of_poly_lem_40 aux_sym_706 ((mul_comm B A).trans hAB) he.le hH
  rw [h_step_47210] at h_step_30459 hBc
  obtain ⟨U, V, R, hR, h_step_31068, hUV⟩ :=
    poly_ne_zero_of_coeff_lem hcop (by omega : A.natDegree ≤ e) (by omega) h_step_30459 hBc
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [abs_zero]
    positivity
  have hxy : U.eval n * A.eval n + V.eval n * B.eval n = R := by simpa using congrArg (eval n) hUV
  have hab : A.eval n * B.eval n = 1 * f.eval n := by rw [one_mul, ← eval_mul, hAB]
  have ha : A.eval n ≠ 0 := fun h0 => aux_sym_875 (by rw [← hAB, eval_mul, h0, zero_mul])
  have h_step_29765 : aux_sym_9553 (A.eval n).natAbs ^ 2 ≤ (A.eval n).natAbs * R.natAbs ^ 2 := by
    have hpos : 0 < (A.eval n * (1 * R) ^ 2).natAbs :=
      Int.natAbs_pos.mpr (by rw [one_mul]; exact mul_ne_zero ha (pow_ne_zero 2 hR))
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.le_of_dvd hpos (aux_lem_27368 hab hxy aux_sym_5406)
  have hb := h A hsep H' 3 h_step_30459 n hn ha
  have h_step_24143 : (1 : ℝ) / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by norm_num
  rw [h_step_24143, show |(n : ℝ)| = (n.natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs]] at hb
  have hX1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have h_step_14875 : ((n.natAbs : ℝ) ^ ((A.natDegree : ℝ) - 1 - 1 / 4)) ^ 4 =
      (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast _ (4 * A.natDegree - 5)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have aux_sym_1276 : n.natAbs ^ (4 * A.natDegree - 5) ≤ (K A.natDegree H' 3 * aux_sym_9553 (A.eval n).natAbs) ^ 4 := by
    have h_step_38824 : (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) ≤
        ((K A.natDegree H' 3 : ℝ) * (aux_sym_9553 (A.eval n).natAbs : ℝ)) ^ 4 := by
      rw [← h_step_14875]
      exact pow_le_pow_left₀ (by positivity) hb 4
    exact_mod_cast h_step_38824
  have h_step_12115 : K A.natDegree H' 3 ≤ ∑ a ∈ Finset.range (e + 1), K a H' 3 :=
    Finset.single_le_sum (f := fun a => K a H' 3) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hS : ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs ≤ (e + 1) * H' :=
    calc _ ≤ ∑ _i ∈ Finset.range (A.natDegree + 1), H' :=
          Finset.sum_le_sum fun i _ => aux_le_lem_10679 (h_step_30459 i)
      _ = (A.natDegree + 1) * H' := by simp
      _ ≤ (e + 1) * H' := Nat.mul_le_mul_right _ (by omega)
  have hRb : R.natAbs ≤ auxDef_4771 e H' := aux_le_lem_10679 h_step_31068
  have hAn := poly_eval_le_lem_3 A hn
  have h_step_7688 : n.natAbs ^ (2 * A.natDegree) * n.natAbs ^ (2 * A.natDegree - 5) ≤
      n.natAbs ^ (2 * A.natDegree) * (((e + 1) * H') ^ 2 * auxDef_4771 e H' ^ 4 *
        (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4) :=
    calc _ = n.natAbs ^ (4 * A.natDegree - 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ (K A.natDegree H' 3 * aux_sym_9553 (A.eval n).natAbs) ^ 4 := aux_sym_1276
      _ = K A.natDegree H' 3 ^ 4 * (aux_sym_9553 (A.eval n).natAbs ^ 2) ^ 2 := by ring
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 * ((A.eval n).natAbs * R.natAbs ^ 2) ^ 2 := by
          gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs) * n.natAbs ^ A.natDegree *
            R.natAbs ^ 2) ^ 2 := by gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((e + 1) * H' * n.natAbs ^ A.natDegree * auxDef_4771 e H' ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have h2 := Nat.le_of_mul_le_mul_left h_step_7688 (pow_pos (Int.natAbs_pos.mpr hn) _)
  have h3 : n.natAbs ≤ n.natAbs ^ (2 * A.natDegree - 5) := Nat.le_self_pow (by omega) _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3.trans h2

theorem aux_lem_10320 {B : ℕ → ℕ → ℕ} (h : polyCoeffEvalDef_6 B) : polyEvalDef_25 := by
  intro f hf
  have hH : ∀ i, |f.coeff i| ≤ ((∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs : ℕ) : ℤ) := by
    intro i
    rw [← Int.natCast_natAbs, Nat.cast_le]
    by_cases hi : i ≤ f.natDegree
    · exact Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  exact (Set.finite_Icc _ _).subset fun n ⟨aux_sym_875, hp⟩ => abs_le.mp (h f hf _ hH n aux_sym_875 hp)

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a q => q.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a m => by
      induction m with
      | zero => simp
      | succ m ih => simp [pow_succ, ih]

private theorem computable_lem_722 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (f := fun m q => (m + 1) * q)
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq fun m => by
      induction m with
      | zero => simp
      | succ m ih => simp [Nat.factorial_succ, ih]

private theorem computable_sum_mem_lem_3 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable₂ fun m H : ℕ => ∑ a ∈ Finset.range m, g a H :=
  (Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun _ => 0) (h := fun p q => q.2 + g q.1 p.2)
    Computable.fst (Computable.const 0)
    ((Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)))).of_eq
    fun p => by
      obtain ⟨m, H⟩ := p
      induction m with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]

theorem computable_lem_145 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable₂ (finsetSumDef_25 K) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have aux_sym_5406 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := computable_lem_48.to_comp
  have he : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have he1 : Computable fun p : ℕ × ℕ => p.1 + 1 := Computable.succ.comp he
  have h_step_47210 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 :=
    hmul.comp (hmul.comp (aux_sym_5406.comp (Computable.const 2) he) he1) Computable.snd
  have h_step_1831 : Computable fun p : ℕ × ℕ => 2 * p.1 := hmul.comp (Computable.const 2) he
  have h_step_17790 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 + 1 := Computable.succ.comp h_step_47210
  have h_step_7569 : Computable fun p : ℕ × ℕ =>
      (2 * p.1).factorial * (2 ^ p.1 * (p.1 + 1) * p.2 + 1) ^ (2 * p.1 + 1) :=
    hmul.comp (computable_lem_722.to_comp.comp h_step_1831) (aux_sym_5406.comp h_step_17790 (Computable.succ.comp h_step_1831))
  have h_step_20222 : Computable fun p : ℕ × ℕ => auxDef_4771 p.1 (2 ^ p.1 * (p.1 + 1) * p.2) := by
    unfold auxDef_4771
    exact h_step_7569
  have hsum := computable_sum_mem_lem_3 (g := fun a H => K a H 3)
    (hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd (Computable.const 3))))
  have h_step_12115 : Computable fun p : ℕ × ℕ =>
      ∑ a ∈ Finset.range (p.1 + 1), K a (2 ^ p.1 * (p.1 + 1) * p.2) 3 := hsum.comp he1 h_step_47210
  exact hmul.comp (hmul.comp (aux_sym_5406.comp (hmul.comp he1 h_step_47210) (Computable.const 2))
    (aux_sym_5406.comp h_step_20222 (Computable.const 4))) (aux_sym_5406.comp h_step_12115 (Computable.const 4))

end AuxNs3019
