import Proofs.Topology.PrimeFilterLogDefs
import Proofs.Measure.MeasureZmodNnreal
import Proofs.Prime.PrimeExpLogLe2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

def finsetDef_157 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n)
  (j : Fin n) (z : ℝ), W.logDef_146 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (aux_sym_8494 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊W.logDef_146 ^ (W.fld_506 + 5)⌋₊) ∧
    ZmodDistLogStruct d W.aux_sym_9884 W.fld_506 W.fld_339 W.scale
      (aux_sym_10288 W.scale W.logFinsetDef_4) W.aux_sym_5969 j z (aux_sym_1256.aux_decl_140 z 0) y aux_sym_8494 err

def distFinsetCardDef : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n)
  (j : Fin n) (z : ℝ), W.logDef_146 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y W.aux_sym_9537 ∧
    d.D y ≤ (1 + W.aux_sym_4213) * ((j : ℕ) + 1) * aux_sym_10288 W.scale W.logFinsetDef_4 * z + W.aux_sym_2456 ∧
    (B.card : ℝ) ≤ 2 * W.logDef_146⁻¹ ^ 3 * aux_sym_5528 W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ primeFinsetDef_10 W.scale, P ∉ B →
      ∃ E, AuxNs2068 ((P : ℕ) ^ n) (fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.auxDef_6224 P y) (W.aux_sym_5969 P E (Pi.single ((), j) 1)) ≤ W.aux_sym_3221

def auxDef_6559 : Prop := finsetDef_157 → distFinsetCardDef

namespace AuxNs3457
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n)

private theorem log_le_lem_661 : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.aux_sym_9646.fld_2889.2.1

private theorem log_le_lem_216 : 20 ≤ Real.log W.scale := by
  linarith [W.log_le_lem_661, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end AuxNs3457

theorem aux_lem_5906 : finsetDef_157 := by
  intro A d n W j z hz hz'
  have ht := W.log_le_lem_216
  have hC : (W.fld_339 : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.aux_sym_9646.fld_2889.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.aux_sym_7346.aux_exists_lem_80 W.aux_sym_9712 j hC hz'
    (aux_sym_1256.aux_lem_12322 (by linarith [W.aux_sym_9646.fld_979])
      (le_trans (sq_nonneg _) hz) 0)

private theorem aux_le_lem_4429 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (aux_sym_5952 : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h_step_17156 : (16 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans aux_sym_5952

private theorem le_of_finset_card_lem_9 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < aux_sym_36 J ∧ aux_sym_36 J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ aux_sym_1256.aux_sym_231 (aux_sym_36 J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ aux_sym_10288 J Λ ∧ aux_sym_10288 J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨h_step_25833, h_step_21851⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ aux_sym_1256.lo (aux_sym_36 J) l ∧ aux_sym_1256.lo (aux_sym_36 J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold aux_sym_1256.aux_sym_231 at h1
    unfold aux_sym_1256.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have h_step_40688 : 0 ≤ aux_sym_1256.aux_sym_197 (aux_sym_36 J) ∧ aux_sym_1256.aux_sym_197 (aux_sym_36 J) ≤ 1 := by
    unfold aux_sym_1256.aux_sym_197
    have hpos : 0 < 1 - aux_sym_36 J / 4 := by linarith
    have hr : 0 < (1 + aux_sym_36 J / 2) / (1 - aux_sym_36 J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + aux_sym_36 J / 2) / (1 - aux_sym_36 J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_step_40688.1, ?_⟩
  calc aux_sym_10288 J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_step_40688.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem aux_le_lem_10156 {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (aux_sym_5952 : 20 ≤ J)
    (h_step_18726 : 0 ≤ z) (hz : z ≤ 2 * J) (h_step_18868 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have aux_sym_5336 := aux_le_lem_4429 ht hb (2 * b + 3) (by omega)
  have aux_sym_5555 := aux_le_lem_4429 ht hb (b + 2) (by omega)
  have aux_sym_3657 := aux_le_lem_4429 ht hb (2 * b + 14) (by omega)
  have aux_sym_7635 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have aux_sym_4725 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem exp_le_of_log_lem_18 {J z : ℝ} {n p : ℕ} (aux_sym_5952 : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have h_step_35628 : 0 < J := by linarith
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have aux_sym_4200 : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h_step_35628, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := aux_sym_4200

private theorem aux_le_lem_8397 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (aux_sym_5952 : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have h_step_53896 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := aux_le_lem_4429 ht aux_sym_5952 (b + 5) (by omega)
  have hJ1 : 1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b + 5) (by linarith)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [h_step_53896]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem card_le_of_log_finset_lem_2 (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have aux_sym_5417 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (AuxNs6862.log_le_lem_324 P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (aux_sym_5417 P)).trans h

private theorem aux_le_lem_4489 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primeFinsetDef_10 J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem aux_lem_19303 : auxDef_6559 := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, aux_sym_8494, err, ⟨fin, aux_sym_5829⟩, sl⟩ := hL W j z hz hz'
  have hl := W.aux_sym_9646
  have ht := W.log_le_lem_216
  simp only [AuxNs3457.aux_sym_4213, AuxNs3457.aux_sym_2456, AuxNs3457.aux_sym_3221,
    AuxNs3457.logDef_146] at hz ⊢
  have h_step_35628 : 0 < W.scale := by linarith [hl.fld_979]
  have h_step_18726 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ aux_sym_10288 W.scale W.logFinsetDef_4 ∧ _ :=
    le_of_finset_card_lem_9 (aux_lem_23256 W.aux_sym_7346.aux_sym_9646) W.aux_sym_7346.mem W.aux_sym_7346.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.log_le_lem_661]
  have hH := aux_le_lem_10156 ht hl.fld_979 h_step_18726 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.fld_2889.2.2 hl.fld_2932 hl.fld_2533
  have hsum := card_le_of_log_finset_lem_2 (primeFinsetDef_10 W.scale) sl.aux_sym_4207
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (primeFinsetDef_10 W.scale), d.aux_sym_3481 fin])
  have h_step_37040 : (((primeFinsetDef_10 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((primeFinsetDef_10 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have h_step_21078 : (((primeFinsetDef_10 W.scale).filter fun P : Nat.Primes => P.1 ∈ aux_sym_8494).card : ℝ) ≤
      aux_sym_8494.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (primeFinsetDef_10 W.scale).filter fun P => P.1 ∈ aux_sym_8494 ∨ W.scale⁻¹ ^ 2 < err P, fin, aux_sym_5829,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (h_step_21078.trans sl.card_fld_2) h_step_37040)
  · intro P hP h_step_55255
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at h_step_55255
    obtain ⟨h1, h2⟩ := aux_le_lem_4489 hP
    obtain ⟨E, hE, h_step_36968⟩ := zmod_exp_le_lem_7 z ((P : ℕ) ^ n)
    have hat := (h_step_36968 h_step_18726).trans (exp_le_of_log_lem_18 hl.fld_979 W.log_le_lem_661 hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 h_step_55255.1 E hE hat).trans
      (aux_le_lem_8397 ht hl.fld_1177 hl.fld_2533 (sl.aux_sym_4207 P) h_step_55255.2)⟩

end aux_sym_4781
