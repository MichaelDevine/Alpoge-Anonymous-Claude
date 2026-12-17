module

public import Proofs.NumberField.NumberFieldPolyComputable
public import Proofs.NumberField.NumberFieldPolyAlgHomLe3
public import Proofs.NumberField.NumberFieldPolyComputable3
public import Proofs.NumberField.NumberFieldPolyFinsetIff
public import Proofs.NumberField.NumberFieldValuationPolyLt2
import Proofs.NumberField.NumberFieldPlaceValuationLe8
import Proofs.NumberField.NumberFieldPolyFinrank23
import Proofs.NumberField.NumberFieldValuationPolyLe16

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_6206 (e H : ℕ) : ℕ := e * (auxDef_11686 e H + 1)

def auxDef_6272 (e H : ℕ) : ℕ := 2 * (((auxDef_11686 e H + 1) * (2 * H) ^ auxDef_11686 e H) ^ e) ^ 2

def aux_sym_3557 (e H n : ℕ) : ℕ := (n + 1) * (auxDef_6206 e H + 1)

def aux_sym_8073 (e H _n : ℕ) : ℕ :=
  (e + 2) * auxDef_8158 (auxDef_6206 e H) (auxDef_6272 e H) + auxDef_6272 e H * (H * auxDef_6330 e H) ^ e + 1

private theorem computable_lem_579 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_647 : Primrec₂ auxDef_6206 :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (computable_lem_478.comp Primrec.fst Primrec.snd)) :)

private theorem computable_lem_717 : Primrec₂ auxDef_6272 := by
  have hS : Primrec fun p : ℕ × ℕ => auxDef_11686 p.1 p.2 := computable_lem_478.comp Primrec.fst Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => (auxDef_11686 p.1 p.2 + 1) * (2 * p.2) ^ auxDef_11686 p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (computable_lem_579.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (computable_lem_579.comp (computable_lem_579.comp hb Primrec.fst) (Primrec.const 2))

theorem computable_lem_367 : Primrec (fun t : ℕ × ℕ × ℕ => aux_sym_3557 t.1 t.2.1 t.2.2) := by
  have hD : Primrec fun t : ℕ × ℕ × ℕ => auxDef_6206 t.1 t.2.1 :=
    computable_lem_647.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)

theorem computable_lem_339 : Primrec (fun t : ℕ × ℕ × ℕ => aux_sym_8073 t.1 t.2.1 t.2.2) := by
  have hH : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK : Primrec fun t : ℕ × ℕ × ℕ => auxDef_6272 t.1 t.2.1 := computable_lem_717.comp Primrec.fst hH
  have hC : Primrec fun t : ℕ × ℕ × ℕ => auxDef_8158 (auxDef_6206 t.1 t.2.1) (auxDef_6272 t.1 t.2.1) :=
    computable_lem_630.comp (computable_lem_647.comp Primrec.fst hH) hK
  have hQ : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 * auxDef_6330 t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (computable_lem_527.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (computable_lem_579.comp hQ Primrec.fst)))

private theorem le_of_number_field_lem_43 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ logSumDef_13 f x := by
  unfold logSumDef_13
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem aux_lem_23362 : AuxNs2898 (1 : ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]

private theorem AuxNs2898.mul' {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : AuxNs2898 P e H) (hQ : AuxNs2898 Q e' H') :
    AuxNs2898 (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨m, hm, h_step_39551, hz⟩ := hP
  obtain ⟨m', hm', h_step_26257, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m * m' ≤ H * H' := Nat.mul_le_mul h_step_39551 h_step_26257
      _ ≤ (e + 1) * H * H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring

private theorem AuxNs2898.pow' {P : ℚ[X]} {e H : ℕ} (hP : AuxNs2898 P e H) (k : ℕ) :
    AuxNs2898 (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  obtain ⟨m, hm, h_step_39551, hz⟩ := hP
  refine ⟨m ^ k, pow_pos hm k,
    Nat.pow_le_pow_left (h_step_39551.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]

private theorem AuxNs2898.sub' {P Q : ℚ[X]} {e H H' : ℕ} (hP : AuxNs2898 P e H) (hQ : AuxNs2898 Q e H') :
    AuxNs2898 (P - Q) e (2 * H * H') := by
  obtain ⟨m, hm, h_step_39551, hz⟩ := hP
  obtain ⟨m', hm', h_step_26257, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.aux_lem_207 (m' : ℤ)).aux_sym_60 (hz'.aux_lem_207 (m : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2 * H * H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring

private theorem AuxNs2898.aux_sym_5300 {s : Finset ℚ} {P : ℚ → ℚ[X]} {D K : ℕ} (h : ∀ i ∈ s, AuxNs2898 (P i) D K) :
    AuxNs2898 (∏ i ∈ s, P i) (s.card * D) (((D + 1) * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_23362
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem aux_le_lem_6216 {r e m ε δ h c₀ c₁ K T B : ℝ} (he : e + m = r + 1) (hδ : δ * (r + 1) = ε)
    (aux_sym_6035 : 0 < δ) (hε : 0 < ε) (hh : 0 ≤ h) (hc₀ : 0 ≤ c₀)
    (h_step_7688 : r * h - c₀ ≤ (1 + δ) * (T + e * h + c₁ + K + B)) :
    (m - 1 - ε) * h ≤ T + B + c₀ + c₁ + K := by
  have aux_sym_8526 : (1 + δ) * ((m - 1 - ε) * h) + (δ + δ * ε) * h = r * h - (1 + δ) * (e * h) := by
    have aux_sym_7719 : e = r + 1 - m := by linarith
    subst aux_sym_7719
    rw [← hδ]
    ring
  have hpos : 0 ≤ (δ + δ * ε) * h := by positivity
  have key : (1 + δ) * ((m - 1 - ε) * h) ≤ (1 + δ) * (T + B + c₀ + c₁ + K) := by
    nlinarith [mul_nonneg aux_sym_6035.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)

theorem poly_prod_mem_of_number_field_lem {c : ℚ} {l : Finset ℚ} {e H : ℕ} (hc : c ≠ 0) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, AuxNs2898 (X - Polynomial.C i) 1 H)
    (hcs : AuxNs2898 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n : ℕ)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : numberFieldDef_147 F (1 / ((aux_sym_3557 e H n : ℝ) + 1)) B) :
    numberFieldDef_225 F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n : ℝ) + 1)) (B + aux_sym_8073 e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with h_step_3303
  have aux_sym_8921 : f.natDegree = l.card := by
    rw [h_step_3303, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_step_37050
  have hε : 0 < ε := by positivity
  have aux_sym_6035 : (0 : ℝ) ≤ 1 / ((aux_sym_3557 e H n : ℝ) + 1) := by positivity
  have h_step_11388 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := auxDef_6206 e H with h_step_5815
  set S := auxDef_11686 e H with hS
  set aux_sym_8795 := ((S + 1) * (2 * H) ^ S) ^ e with hKA
  set aux_sym_2857 := auxDef_8158 Dg (auxDef_6272 e H) with h_step_2826
  set Q := auxDef_6330 e H with hQ
  have hK2 : auxDef_6272 e H = 2 * aux_sym_8795 * aux_sym_8795 := by rw [hKA, hS]; unfold auxDef_6272; ring
  have hsC : (aux_sym_8073 e H n : ℝ) = ((e : ℝ) + 2) * aux_sym_2857 + (auxDef_6272 e H : ℝ) * ((H : ℝ) * Q) ^ e + 1 := by
    unfold aux_sym_8073
    push_cast
    ring
  have h_step_48201 : (0 : ℝ) ≤ aux_sym_2857 := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := aux_lem_10198 F _ B aux_sym_6035 hB
    have hm : (l.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1 : ((l.card : ℝ) - 1 - ε) * ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (aux_sym_6339 x)
    have h2 : (0 : ℝ) ≤ ((e : ℝ) + 2) * aux_sym_2857 + (auxDef_6272 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
    rw [aux_sym_8921, hsC]
    linarith [le_of_number_field_lem_43 f x]
  · have h_step_6656 : 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
      obtain ⟨m, hm, h_step_39551, -⟩ := hs i hi
      omega
    have he1 : 1 ≤ e := by omega
    have aux_sym_706 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at aux_sym_8921; omega
    obtain ⟨a, d, hdisj, h_step_51560, aux_sym_8036, h_step_41980, aux_sym_4200⟩ := poly_card_eq_zero_of_finset_lem hn2 hle hs
    have h_step_31912 : 1 ≤ aux_sym_8795 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac : ∀ k : ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        AuxNs2898 (∏ i ∈ l, (X - Polynomial.C i) ^ k i) Dg aux_sym_8795 := by
      intro k hk
      have aux_sym_8200 := AuxNs2898.aux_sym_5300 (s := l) (D := S) (K := (2 * H) ^ S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1 + 1) * H = 2 * H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine aux_sym_8200.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card * S ≤ e * S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [h_step_5815]; unfold auxDef_6206; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i) ^ a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i) ^ d i with hD
    set E := A - D with hE
    have h_step_37854 := hfac a fun i hi => by have := aux_sym_4200 i hi; omega
    have hD0 := hfac d fun i hi => by have := aux_sym_4200 i hi; omega
    have h_step_47734 : AuxNs2898 E Dg (auxDef_6272 e H) := by rw [hK2]; exact h_step_37854.sub' hD0
    have h_step_10229 : aux_sym_8795 ≤ auxDef_6272 e H := by rw [hK2]; nlinarith
    have hAs := h_step_37854.mono le_rfl h_step_10229
    have hDs := hD0.mono le_rfl h_step_10229
    have h_step_17529 : AuxNs2898 (1 : ℚ[X]) Dg (auxDef_6272 e H) := aux_lem_23362.mono (Nat.zero_le _) (by omega)
    have h_step_31068 : A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := h_step_37854
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop : IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have h_step_39519 : E ≠ 0 := sub_ne_zero.mpr aux_sym_8036
    obtain ⟨NE, h_step_23352, h_step_6838, h_step_55487⟩ := h_step_47734.number_field_aeval_of_poly_lem
    let g : ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg : ∀ i ∈ l, f = (X - Polynomial.C i) * g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [h_step_3303, ← this]
      ring
    have hgs : ∀ i ∈ l, AuxNs2898 (g i) e Q := fun i hi =>
      of_poly_lem_170 aux_sym_706 ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! h_step_871 h_step_13522 h_step_32701 hNX using fun i (hi : i ∈ l) => (hs i hi).number_field_aeval_of_poly_lem
    choose! aux_sym_4506 h_step_31739 h_step_46565 h_step_43032 using fun i (hi : i ∈ l) => (hgs i hi).number_field_aeval_of_poly_lem
    set n₀ : ℕ := NE * ∏ i ∈ l, (h_step_871 i * aux_sym_4506 i) with h_step_7762
    have hn₀ : n₀ ≠ 0 := mul_ne_zero h_step_23352.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (h_step_13522 i hi).ne' (h_step_31739 i hi).ne')
    have h_step_40093 : n₀ ≤ auxDef_6272 e H * (H * Q) ^ e := by
      have h_step_5900 : 1 ≤ H * Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
        exact (Nat.mul_le_mul (h_step_13522 i hi) (h_step_31739 i hi)).trans (Nat.mul_le_mul (h_step_32701 i hi) (h_step_46565 i hi))
      refine Nat.mul_le_mul h_step_6838 ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (h_step_32701 i hi) (h_step_46565 i hi)).trans (Nat.pow_le_pow_right h_step_5900 hle))
    have aux_sym_3668 : (2 : ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card : ℝ) ≤ e := by exact_mod_cast hle
    have heR : (E.natDegree : ℝ) + l.card = A.natDegree + 1 := by exact_mod_cast h_step_41980
    have hR1 : (0 : ℝ) < A.natDegree + 1 := by positivity
    have h_step_19230 : numberFieldDef_147 F (ε / (A.natDegree + 1)) B := by
      refine of_number_field_lem_40 aux_sym_6035 ?_ hB
      rw [h_step_37050, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR : (A.natDegree : ℝ) ≤ Dg := by exact_mod_cast h_step_31068
      have h_step_33768 : (aux_sym_3557 e H n : ℝ) = ((n : ℝ) + 1) * ((Dg : ℝ) + 1) := by
        unfold aux_sym_3557
        push_cast
        ring
      rw [h_step_33768]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have h_step_31351 : Real.log n₀ ≤ auxDef_6272 e H * (H * Q) ^ e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n₀)
      have h2 : (n₀ : ℝ) ≤ ((auxDef_6272 e H * (H * Q) ^ e : ℕ) : ℝ) := by exact_mod_cast h_step_40093
      push_cast at h2
      linarith
    have hCe : ((l.card : ℝ) - 1) * aux_sym_2857 ≤ e * aux_sym_2857 := mul_le_mul_of_nonneg_right (by linarith) h_step_48201
    have h_step_51564 : (e : ℝ) * aux_sym_2857 + 2 * aux_sym_2857 = ((e : ℝ) + 2) * aux_sym_2857 := by ring
    intro x hfx
    rw [aux_sym_8921, hsC]
    have hh := aux_sym_6339 x
    have hT := le_of_number_field_lem_43 f x
    have h_step_16847 : 0 ≤ ε * ht x := mul_nonneg hε.le hh
    by_cases h_step_9502 : aeval x E = 0
    ·
      have hxH := le_of_number_field_poly_lem_4 h_step_39519 h_step_47734 F x h_step_9502
      have hB' := aux_lem_10198 F _ B (div_nonneg hε.le hR1.le) h_step_19230
      have h1 : ((l.card : ℝ) - 1) * ht x ≤ ((l.card : ℝ) - 1) * aux_sym_2857 :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3 : (0 : ℝ) ≤ (auxDef_6272 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
      have h_step_5570 : ((l.card : ℝ) - 1 - ε) * ht x = ((l.card : ℝ) - 1) * ht x - ε * ht x := by ring
      rw [h_step_5570]
      linarith
    ·
      have aux_sym_8385 : ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i) * aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have h_step_9613 : ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (aux_sym_8385 i hi ▸ hfx)
      have hAx : aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_step_9613 i hi)
      have h_step_14152 : aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_step_9613 i hi)
      set y := aeval x A / aeval x D with hy
      have hy0 : y ≠ 0 := div_ne_zero hAx h_step_14152
      have hy1 : y ≠ 1 := by
        intro h
        apply h_step_9502
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq h_step_14152).mp h
      have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal) := by
        intro v aux_sym_6589
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, aux_sym_4735, hn1⟩ := hcon
        have hdvd : ∀ k : ℕ, k ∣ n₀ → (k : 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have aux_sym_3753 : ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi : h_step_871 i * aux_sym_4506 i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have h_step_2978 := h_step_43032 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [aux_sym_8385 i hi, map_mul]
          exact mul_le_of_le_one_right' h_step_2978
        have h_step_3190 : v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, aux_sym_3753 i hi, one_pow]
        have h_step_50115 : v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, aux_sym_3753 i hi, one_pow]
        have h_step_20144 : v.valuation F (aeval x E) = 1 :=
          le_antisymm (h_step_55487 F x v (hdvd _ (dvd_mul_right _ _)) hx1) aux_sym_4735
        have hvy : v.valuation F y = 1 := by rw [hy, map_div₀, h_step_3190, h_step_50115, div_one]
        have h_step_28470 : v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one h_step_14152, ← map_sub, ← hE, map_div₀, h_step_20144, h_step_50115, div_one]
        rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589
        · exact aux_sym_6589 hvy
        · exact aux_sym_6589 h_step_28470
      have h_step_10082 : {v : HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (aux_lt_lem_1133 x).union (aux_lt_lem_1294 hfx)
      have h_step_37835 : {v : HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal}.Finite :=
        (aux_lt_lem_1294 h_step_9502).union (aux_mem_lem_1653 hn₀)
      have aux_sym_6716 := ideal_log_le_lem_16 h_step_10082 h_step_37835 hsub
      have aux_sym_7381 := ideal_log_le_lem_16 (aux_lt_lem_1294 h_step_9502)
        (aux_mem_lem_1653 hn₀) (fun v h => h)
      have h_step_43576 := aux_lem_15231 F n₀ hn₀
      have h_step_13447 : finrankIdealLogDef_6 y ≤ logSumDef_13 f x + sumDef_48 (aeval x E) + Real.log n₀ := by
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (aux_sym_6716.trans (add_le_add le_rfl aux_sym_7381)) hd
        unfold finrankIdealLogDef_6 logSumDef_13 sumDef_48
        simp only [add_div] at this
        linarith
      have h_step_52480 := aux_lem_14250 F (aeval x E) h_step_9502
      have h_step_29080 := poly_aeval_le_of_number_field_lem_2 isCoprime_one_right h_step_47734 h_step_17529 F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at h_step_29080
      have hyh := poly_aeval_le_of_number_field_lem_2 hcop hAs hDs F x
      rw [← h_step_51560, max_self] at hyh
      have h_step_30895 := h_step_19230 y hy0 hy1
      have h_step_7688 : (A.natDegree : ℝ) * ht x - aux_sym_2857 ≤ (1 + ε / (A.natDegree + 1)) *
          (logSumDef_13 f x + (E.natDegree : ℝ) * ht x + aux_sym_2857 + Real.log n₀ + B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp h_step_29080).2
        calc (A.natDegree : ℝ) * ht x - aux_sym_2857 ≤ ht y := by linarith
          _ ≤ (1 + ε / (A.natDegree + 1)) * (finrankIdealLogDef_6 y + B)   := h_step_30895
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := aux_le_lem_6216 heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh h_step_48201 h_step_7688
      have heC : (0 : ℝ) ≤ (e : ℝ) * aux_sym_2857 := by positivity
      linarith

end AuxNs3019
