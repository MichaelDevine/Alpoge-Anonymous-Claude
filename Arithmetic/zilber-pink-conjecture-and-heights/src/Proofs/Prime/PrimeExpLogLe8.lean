module
public import Proofs.Topology.FilterExpLogLe20
public import Proofs.Metric.ZmodDistExpEqZero5
public import Proofs.Measure.MeasurableMeasureExp18
public import Proofs.Measure.MeasureIntegralExpLe6
public import Proofs.Prime.PrimeExpLogLe9
public import Proofs.Finset.LogSqrtFinsetLe5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 AuxNs1021

set_option maxHeartbeats 800000 in
theorem prime_exp_le_lem (hW : Nonempty AuxNs1686) (hH : expNnrealDef_4) (h_step_8071 : measurableExpLogDef) (hC : distLogSqrtDef_2)
    (hR : zmodDistExpDef) :
    ∃ c c' aux_sym_9789 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ m (P : ExpLogStruct c c' aux_sym_9789 cH m),
      ∑ p ∈ Finset.Iic ⌊(Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, Real.log p *
          (integralDef_11 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integralDef_11 (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 * (P.L * P.g.η) + C * P.ℓ ^ (2 * c + 4) / m := by
  obtain ⟨w⟩ := hW
  obtain ⟨c, c', hc, aux_sym_446⟩ := h_step_8071
  obtain ⟨aux_sym_9789, hineq⟩ := exp_card_eq_zero_lem hH hC hR
  obtain ⟨cH, h_step_20624⟩ := nnreal_le_lem_34 hH
  refine ⟨c, c', aux_sym_9789, cH, hc, 5000 + 100 * c, fun m P => ?_⟩
  obtain ⟨k, r, aux_sym_8806, iA, aux_sym_6470, F, aux_sym_6518, aux_sym_6142, hkle, h_step_11201, h_step_53625, aux_sym_7917, h_step_35348, h1, h0, h_step_2835, h_step_6425, h_step_9688, hFa, h_step_51195,
    h_step_14620, hsum, hn, h_step_47666⟩ := aux_sym_446 w m P.ℓ P.sc P.sc₁ P.g P.L P.fld_1553 P.fld_2106 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.aux_sym_3345 P.fld_111 P.aux_sym_433 P.fld_2246 P.fld_1123 P.fld_1681 P.fld_1398 P.exp_fld_14 P.fld_403
  clear aux_sym_446
  have aux_sym_3668 : (2 : ℝ) ≤ m := P.fld_2106.trans P.fld_2246
  have hm0 : (0 : ℝ) < m := by linarith only [aux_sym_3668]
  have hβ := P.g.fld_2271
  have hη := P.g.fld_2681
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have aux_sym_2239 : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have aux_sym_5010 : 2 ≤ (P.q₀ : ℕ) := P.q₀.2.two_le
  have aux_sym_1386 : (1 : ℝ) ≤ ((P.q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P.q₀ : ℕ))
  have h_step_15364 : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → ((P.q₀ : ℕ) : ℝ) ^ n₁ ≤ ((P.q₀ : ℕ) : ℝ) ^ n₂ :=
    fun _ _ h => pow_le_pow_right₀ aux_sym_1386 h
  have h_step_51432 : ((P.q₀ : ℕ) : ℝ) ^ P.k ≤ Real.exp P.sc.T := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((P.q₀ : ℕ) : ℝ) ^ P.k), Real.log_pow]
    exact Real.exp_le_exp.2 P.log_fld_67
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_step_28129
  set T := P.sc.T with hT
  set vr := Real.exp (P.L * P.g.η) with h_step_714
  have h_step_55032 : 2 ≤ vr := P.exp_fld_10
  set j₀ := β * vr with aux_sym_1391
  set wd := j₀ * (m : ℝ) ^ c with h_step_40688
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  have h_step_45511 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  obtain ⟨aux_sym_5088, hgq⟩ : ∃ aux_sym_5088 : ℕ → ℕ, ∀ n, aux_sym_5088 n + 1 = (P.q₀ : ℕ) ^ (n + P.aux_sym_4444 + P.b) :=
    ⟨fun n => (P.q₀ : ℕ) ^ (n + P.aux_sym_4444 + P.b) - 1, fun n => Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have h_step_40234 : NeZero ((P.q₀ : ℕ) ^ P.k) := ⟨pow_ne_zero _ P.q₀.2.ne_zero⟩
  have h_step_24249 : aux_sym_4585 cH P.sc₁ P.g P.T' := by
    have h := P.fld_2398; unfold aux_sym_4585 at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have h_step_46070 : ∀ α, Nonempty (w.AuxNs3805 P.sc₁ (aux_sym_5088 (aux_sym_8806 α).n + 1) (P.g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α))) := by
    intro α
    have hb := aux_sym_7917 α
    rw [← P.g.aux_eq_lem_14381 hb.2.2.2.2.2]
    refine h_step_20624 w P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.fld_475) (by rw [P.e₁]; exact P.fld_2441) h_step_24249
      (by rw [P.G₁]; exact P.fld_2012) (by rw [P.τ₁]; exact P.fld_409) (by rw [P.τ₁]; exact P.fld_1092) _ _
      (AuxNs38.aux_lem_32991 _ (fun i => ?_)) (AuxNs38.aux_lem_25197 _) (AuxNs38.aux_le_lem_2961 _) ?_ ?_
    · rw [P.n₁]; unfold aux_sym_6503.aux_sym_4361; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; push_cast
      exact P.fld_1088.trans (h_step_15364 _ _ (by omega))
    · rw [hgq, P.T₁]; push_cast
      exact (h_step_15364 _ _ (by have := P.aux_sym_4204; omega)).trans h_step_51432
  have hJB : ∀ α, Nonempty (w.AuxNs3805 P.sc ((P.q₀ : ℕ) ^ P.k) ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α))) := by
    intro α
    have hb := aux_sym_7917 α
    rw [← (aux_sym_8806 α).aux_eq_lem_8015 (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_step_20624 w P.sc P.g P.T' P.fld_475 P.fld_2441 P.fld_2398 P.fld_2012 P.fld_409 P.fld_1092 _ _
      (AuxNs38.aux_lem_32991 _ (fun i => ?_)) (AuxNs38.aux_lem_25197 _) (AuxNs38.aux_le_lem_2961 _) ?_ ?_
    · rw [P.n_eq]; unfold AuxStruct14.auxDef_13255 AuxStruct14.aux_sym_8131; dsimp only
      have := (aux_sym_8806 α).anti (Nat.zero_le i); have := hb.2.2.1; unfold AuxStruct14.n at *; split_ifs <;> omega
    · rw [P.n_eq]; push_cast; exact P.fld_1411
    · push_cast; exact h_step_51432
  have aux_sym_4873 := fun α => (h_step_46070 α).some
  have JB := fun α => (hJB α).some
  have h_step_52882 : ∀ α, (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1 : ℝ) = ((P.q₀ : ℕ) : ℝ) ^ ((aux_sym_8806 α).n + P.aux_sym_4444 + P.b) := fun α => by
    exact_mod_cast hgq _
  obtain ⟨h_step_13420, h_step_55255⟩ := h_step_47666 ((P.q₀ : ℕ) ^ P.k) aux_sym_5088 (by push_cast; exact P.fld_769)
    (by push_cast; rw [Real.log_pow]; exact P.log_fld_24)
    (fun α => by
      have hb := aux_sym_7917 α
      obtain ⟨hA1, hA2⟩ := P.fld_1450 (aux_sym_8806 α).n hb.2.2.1
      refine ⟨by rw [h_step_52882]; exact hA1, ?_, by rw [h_step_52882]; exact hA2⟩
      rw [hgq]; exact Nat.pow_le_pow_right (by omega) (by have := P.aux_sym_4204; omega)) aux_sym_4873 JB
  have htop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_fld_14
  have htA : ∀ α, aux_sym_6470 α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (aux_sym_6470 α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (aux_sym_7917 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_step_35348 α
    linarith only [h2, h3, h4, htop, ha0]
  have h_step_42748 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [h_step_714, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.aux_sym_8480
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have h_step_38634 : 4 * j₀ ≤ a := by
    have h_step_53195 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [aux_sym_3668]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [h_step_53195, aux_sym_2239]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, h_step_40688]; ring
  have hD : ∀ α, MeasurableStruct (r α) ((aux_sym_8806 α).n) (F α) (aux_sym_8806 α).finsetIndicatorSumDef m c M j₀ vr a (vr * j₀) := fun α =>
    { fld_215 := (aux_sym_7917 α).1
      r_le := (aux_sym_7917 α).2.1
      fld_777 := fun μ h => (h_step_9688 α μ h).1
      aux_sym_1966 := fun μ h => (h_step_9688 α μ h).2.trans (min_le_left _ _)
      fld_2988 := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (h_step_9688 α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      fld_2698 := hFa α
      fld_2263 := fun μ hμ μ' hμ' h => h_step_51195 α μ μ' hμ h
      measurable_fld_3 := h_step_6425 α
      fld_73 := aux_lem_20343 _
      fld_1540 := fun μ => (aux_le_lem_1570 _ μ).1
      aux_sym_3801 := fun μ => (aux_le_lem_1570 _ μ).2
      fld_1513 := fun μ h => eq_zero_of_exp_lem _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left h_step_42748 hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [aux_sym_1391]; ring
        linarith only [e1, e2, h])
      fld_445 := fun μ h => h_step_14620 α μ h.1 h.2
      fld_2386 := by positivity
      fld_379 := by
        have e1 := mul_le_mul_of_nonneg_right (aux_sym_7917 α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, h_step_38634]
      fld_1398 := by linarith only [h_step_55032]
      top_le := le_rfl }
  have aux_sym_4786 : 100 ≤ T := P.sc.aux_sym_5686
  have aux_sym_1266 : 1 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [h_step_55032, aux_sym_3668]
    exact one_le_pow₀ this
  have hZT : (vr * (m : ℝ) ^ 2) ^ 2 ≤ T := P.aux_sym_3820
  have h_step_18664 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_step_16140 : ∀ Q ∈ (Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime,
      8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    intro Q hQ
    rw [Finset.mem_subtype, Finset.mem_Icc] at hQ
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, h_step_2211⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have h_step_32633 : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    aux_le_lem_7430 (hD α) (div_pos (mul_pos (by linarith [(aux_sym_7917 α).1]) ha0) (h_step_18664 Q))
  have h_step_3118 : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [h_step_2211]; split_ifs with h
    · exact Or.inr ⟨h, ((h_step_32633 α Q).2.trans (min_le_right _ _)).trans h_step_3118⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [h_step_2211]; split_ifs
    exacts [(h_step_32633 α Q).1, le_rfl]
  have h_step_35520 : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [h_step_2211]; split_ifs
    · have h := (h_step_32633 α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (aux_sym_7917 α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (h_step_18664 Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (h_step_18664 Q).le
  have h_step_49658 : 0 ≤ Real.log ((P.q₀ : ℕ) : ℝ) := Real.log_nonneg aux_sym_1386
  have hlg : ∀ α, Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) =
      (((aux_sym_8806 α).n + P.aux_sym_4444 + P.b : ℕ) : ℝ) * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [← Real.log_pow, h_step_52882]
  have h_step_47795 : ∀ α, Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) ≤ P.k * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [hlg]; apply mul_le_mul_of_nonneg_right _ h_step_49658
    exact_mod_cast (by have := (aux_sym_7917 α).2.2.1; have := P.aux_sym_4204; omega)
  have h_step_18960 : ∀ α, 0 ≤ Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) := fun α => by
    rw [hlg]; positivity
  have h_step_54013 : ∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) ≤
      k * (2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (aux_sym_7917 α).2.1 ha0.le) (h_step_47795 α) (h_step_18960 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_52989 : 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.aux_sym_5031
  have h_step_6812 : 0 < ℓ := by linarith [P.fld_2106]
  have aux_sym_7333 : 0 < M := by positivity
  have hX1 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := by positivity
  have hX2 : 0 ≤ 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
  have h_step_31342 : 0 ≤ a * ℓ ^ c := by positivity
  have hDA : ∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle h_step_31342
    linarith only [e1, e2, h_step_54013, h_step_52989, hX1]
  have h_step_35767 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (by positivity : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
    have aux_sym_7858 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := by positivity
    linarith only [e1, e2, aux_sym_7858, h_step_52989]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.fld_2764 P.q₀ P.fld_2985 (Fin k)
    (by rw [Fintype.card_fin]; exact hkle.trans P.fld_403) P.L aux_sym_8806 iA aux_sym_6470 P.aux_sym_8480 P.exp_fld_15
    (fun α => (aux_sym_7917 α).2.2.2) h1 h0 (fun α => (aux_sym_7917 α).2.2.1.trans_eq P.n_eq.symm)
    (fun α => (aux_sym_8806 α).n + P.aux_sym_4444) P.b P.k (P.k * Real.log ((P.q₀ : ℕ) : ℝ))
    (fun α => Nat.le_add_right _ _) (fun α => by have := (aux_sym_7917 α).2.2.1; have := P.aux_sym_4204; omega) P.fld_723
    (fun α => P.fld_2399.trans (h_step_15364 _ _ (Nat.le_add_left _ _))) le_rfl P.log_fld_67
    (fun α => aux_sym_5088 (aux_sym_8806 α).n + 1) ((P.q₀ : ℕ) ^ P.k) (fun α => hgq _) rfl
    (by rw [P.n_eq]; push_cast; exact P.fld_282)
    aux_sym_4873 JB ((m : ℝ) ^ c') _ _ ((m : ℝ) ^ 2)⁻¹ h_step_13420 h_step_55255 (one_le_pow₀ (by linarith))
    (by rw [← pow_mul]; exact P.aux_sym_5563) hDA h_step_35767 (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [aux_sym_3668])))
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ => (h_step_16140 Q hQ).2.trans hZT) s (fun Q => 2 * m * a / ((Q : ℕ) : ℝ)) hs1 h_step_35520
    (fun Q => div_nonneg (by nlinarith [mul_pos hm0 ha0]) (h_step_18664 Q).le)
  have h_step_18868 : 0 ≤ aux_sym_6518 := le_trans (by positivity) h_step_11201
  have h_step_1144 : aux_sym_6518 * j₀ / wd ≤ 1 := by
    rw [div_le_one h_step_45511, h_step_40688]
    have e1 : (m : ℝ) ≤ (m : ℝ) ^ c := le_self_pow₀ (by linarith only [aux_sym_3668]) (by omega)
    have e2 : 0 < j₀ := by positivity
    have aux_sym_7858 := mul_le_mul_of_nonneg_right (h_step_53625.trans e1) e2.le
    linarith only [aux_sym_7858]
  have hS := exp_log_le_of_finset_lem_6 aux_sym_8806 iA aux_sym_6470 P.aux_sym_8480 (fun α => (aux_sym_7917 α).2.2.2) h1 h0 (r := r) (F := F)
    (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (aux_sym_6518 := aux_sym_6518) (B := ℓ ^ c)
    (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_step_35348 h_step_45511 hm0 rfl h_step_18868 h_step_1144 (by positivity)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
    (by rw [Fintype.card_fin]; linarith only [hn])
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ α => by
      have h_step_27082 := (h_step_16140 Q hQ).1
      have aux_sym_7610 : 0 < (c : ℝ) * m := by positivity
      calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
            div_le_div₀ (by linarith only [ha0]) (by have e1 := mul_le_mul_of_nonneg_right (aux_sym_7917 α).2.1 ha0.le; linarith only [e1]) (by positivity) h_step_27082
        _ = M / c := by rw [← hmM]; field_simp
        _ ≤ _ := (h_step_2835 α).1)
    (div_nonneg hβ.le (by linarith only [aux_sym_4786])) s
    (fun α Q _ => by
      rw [h_step_2211]; split_ifs with h
      exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  have h_step_40414 : ∀ α, r α * a = P.g.β * Real.exp ((aux_sym_6470 α : ℝ) * P.g.η) := h_step_35348
  simp only [← h_step_40414] at hI
  have key := hS.trans hI
  simp only [Fintype.card_fin] at key
  have hvm : (m : ℝ) ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [h_step_55032, aux_sym_3668]
  have h_step_18795 : vr * (m : ℝ) ^ 2 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by nlinarith only [hvm, aux_sym_3668]
  have h_step_25893 : (m : ℝ) ≤ T := hvm.trans (h_step_18795.trans hZT)
  have h_step_39925 : vr ≤ T := by
    have : vr ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith only [h_step_55032]) (by nlinarith only [aux_sym_3668])
    linarith only [this, h_step_18795, hZT]
  have h_step_8625 : Real.log T ≤ ℓ := P.aux_sym_4668
  have h_step_12244 : (P.L : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.L : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) h_step_39925).trans h_step_8625
  have h_step_55398 : Real.log ((vr * (m : ℝ) ^ 2) ^ 2) ≤ ℓ :=
    (Real.log_le_log (by positivity) hZT).trans h_step_8625
  obtain ⟨hS0, hS1⟩ := prime_log_le_lem_4 ⌈8 * (c : ℝ) * m⌉₊ aux_sym_1266
  have hlq : Real.log ((P.q₀ : ℕ) : ℝ) ≤ P.L * P.g.η + 3 / m := P.log_fld_48
  have h_step_2716 : 3 / (m : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) aux_sym_3668
  have hDA := sum_le_lem_359 (r := r) (nn := fun α => ((aux_sym_8806 α).n : ℝ)) (a := a) (aux_sym_6518 := aux_sym_6518) (ℓ := ℓ)
    (lq := Real.log ((P.q₀ : ℕ) : ℝ)) (h_step_37787 := P.L * P.g.η) (m := m) (nb := ((P.aux_sym_4444 + P.b : ℕ) : ℝ)) ha0.le
    (fun α => ⟨by linarith only [(aux_sym_7917 α).1], (aux_sym_7917 α).2.1⟩) P.fld_2106 h_step_49658 hlq
    (by linarith only [hlq, h_step_12244, h_step_2716, P.fld_2106]) P.log_fld_61 hn h_step_18868
  have h_step_47407 : ∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * aux_sym_6518 * a) * (P.L * P.g.η + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
    refine le_of_eq_of_le ?_ hDA
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hlg]; push_cast; ring
  have h_step_29504 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.fld_373 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have h_step_27655 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.aux_sym_8480
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, h_step_12244]
  have h_step_12318 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have h : (m : ℝ) ^ 4 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
      have : (m : ℝ) ^ 2 ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [h_step_55032])
      nlinarith only [this, aux_sym_3668]
    have := (Real.log_le_log (by positivity) h).trans h_step_55398
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hY : 16 * (c : ℝ) * (4 + 2 * Real.log m) / m ≤ 48 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [h_step_12318, P.fld_2106]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith only [this]
  have h_step_37761 : β ≤ j₀ := by rw [aux_sym_1391]; nlinarith only [h_step_55032, hβ]
  exact le_of_log_sqrt_lem_2 hc aux_sym_6142 P.fld_2106 P.fld_2246 h_step_11201 ha0 hβ (by linarith only [h_step_37761, h_step_38634, hβ]) h_step_25893
    (fun α => ⟨(aux_sym_7917 α).1, (aux_sym_7917 α).2.1⟩)
    (fun α => ⟨by positivity, by exact_mod_cast (aux_sym_7917 α).2.2.1⟩)
    (fun α => ⟨by positivity, ((h_step_2835 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, h_step_35520 α Q⟩) hη.le h_step_29504 (by positivity) h_step_27655 P.log_fld_24
    (hS0.trans (by linarith only [hZT])) (hS1.trans (by linarith only [h_step_55398])) h_step_47407
    (le_of_eq (by rw [← hmM]; ring)) key
    (prime_log_le_lem_6 (by positivity) (by linarith only [aux_sym_3668]) (by positivity)) hY

end aux_sym_9833
