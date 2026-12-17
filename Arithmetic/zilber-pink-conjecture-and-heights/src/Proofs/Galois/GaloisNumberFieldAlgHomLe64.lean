module
public import Proofs.Measure.MeasureGaloisNumberFieldLe394
public import Proofs.Galois.GaloisNumberFieldFinrankDefs2
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty5
public import Proofs.Finset.LogSqrtFinsetLe4
public import Proofs.Galois.GaloisNumberFieldFinrankLe10
public import Proofs.Galois.GaloisNumberFieldExpLe8
public import Proofs.Prime.PrimeExpLogLe8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_9833.Field aux_sym_9833.AuxNs1021 aux_sym_9833.Field.AuxNs305.AuxNs686

set_option maxHeartbeats 800000 in
theorem alg_hom_prime_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : expNnrealDef_4 L)
    (h_step_8071 : measurableExpLogDef L) (hC : distLogSqrtDef_2 L) (hR : zmodDistExpDef L) (h_step_17198 : galoisNumberFieldAlgHomDef_7 L) :
    ∃ c c' aux_sym_9789 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : AuxNs1686 L) (m : ℕ) (q₀ : Nat.Primes)
      (P : ExpLogFinsetStruct w c c' aux_sym_9789 cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, idealAlgHomPrimeDef L σ p * Real.log p *
          (integralDef_11 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integralDef_11 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := by
  obtain ⟨c, c', hc, aux_sym_446⟩ := h_step_8071
  obtain ⟨aux_sym_9789, hineq⟩ := exp_card_eq_zero_lem L hH hC hR h_step_17198
  obtain ⟨cH, h_step_20624⟩ := nnreal_le_lem_34 L hH
  refine ⟨c, c', aux_sym_9789, cH, hc, 10 ^ 7 * ((c : ℝ) + aux_sym_9789 + 1) ^ 2, fun w m q₀ P σ => ?_⟩
  obtain ⟨k, r, aux_sym_8806, iA, aux_sym_6470, F, aux_sym_6518, aux_sym_6142, hkle, h_step_11201, h_step_53625, aux_sym_7917, h_step_35348, h1, h0, h_step_2835, h_step_6425, h_step_9688, hFa, h_step_51195,
    h_step_14620, hsum, hn, h_step_47666⟩ := aux_sym_446 w m P.ℓ P.sc P.sc₁ P.g P.Lp P.fld_1553 P.fld_2106 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.aux_sym_3345 P.fld_111 P.aux_sym_5715 P.aux_sym_433 P.fld_2246 P.fld_1123 P.fld_1681 P.fld_1398 P.exp_fld_14
    P.fld_403
  clear aux_sym_446
  have aux_sym_3668 : (2 : ℝ) ≤ m := P.fld_2106.trans P.fld_2246
  have hm0 : (0 : ℝ) < m := by linarith only [aux_sym_3668]
  have hβ := P.g.fld_2271
  have hη := P.g.fld_2681
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have aux_sym_2239 : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have aux_sym_1386 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_step_21006 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast h_step_21006
  obtain ⟨aux_sym_1266, h_step_21250, hZT, h_step_55398, h_step_43684, -, -, h_step_42748, h_step_2236, -, h_step_25893, h_step_22645, h_step_54082, h_step_6526, h_step_12943, -, h_step_8977, h_step_29504,
    h_step_27655, h_step_9658, hlq, h_step_35407, hY⟩ := exp_log_le_lem_85 P hc
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_step_28129
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with h_step_714
  have h_step_55032 : 2 ≤ vr := P.exp_fld_10
  set j₀ := β * vr with aux_sym_1391
  set wd := j₀ * (m : ℝ) ^ c with h_step_40688
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with aux_sym_5944
  have h_step_45511 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  have aux_sym_4786 : 100 ≤ T := P.sc.aux_sym_5686
  have h_step_13062 : (4 * Z) ^ Fintype.card w.D ≤ T := P.card_fld_3
  have h_step_30079 : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_fld_14
  have h_step_41320 : 32 * (c : ℝ) * m ≤ Z := P.fld_272
  have : NeZero P.aux_sym_9753 := ⟨by omega⟩
  have h_step_38356 : 0 ≤ Real.log (P.aux_sym_9753 : ℝ) := Real.log_nonneg (by exact_mod_cast h_step_54082)
  obtain ⟨aux_sym_5088, hgq⟩ : ∃ aux_sym_5088 : ℕ → ℕ, ∀ n, aux_sym_5088 n + 1 = P.aux_sym_3147 n :=
    ⟨fun n => P.aux_sym_3147 n - 1, fun n => Nat.sub_add_cancel (P.fld_1226 n)⟩
  have h_step_52882 : ∀ n, (↑(aux_sym_5088 n) + 1 : ℝ) = (P.aux_sym_3147 n : ℝ) := fun n => by rw [← hgq]; push_cast; ring
  obtain ⟨h_step_30259, h_step_54585, aux_sym_10160⟩ := log_card_le_lem_56 P hc
  have h_step_46586 : ∀ n ≤ 2 * m, (Fintype.card w.D : ℝ) * Real.log ((aux_sym_5088 n + 1 : ℕ) : ℝ) ≤ T := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)) h_step_6526
    rw [hgq]; exact_mod_cast h_step_22645 n hn
  have h_step_24249 : w.AuxNs5751 cH P.sc₁ P.g P.T' := by
    have h := P.fld_2398; unfold AuxNs1686.AuxNs5751 aux_sym_4585 at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have h_step_46070 : ∀ α, Nonempty (w.AuxNs3805 P.sc₁ 1 (aux_sym_5088 (aux_sym_8806 α).n + 1) (P.g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α))) := by
    intro α
    have hb := aux_sym_7917 α
    rw [← P.g.aux_eq_lem_14381 hb.2.2.2.2.2]
    refine h_step_20624 w 1 P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.fld_475) (by rw [P.e₁]; exact P.fld_2441) h_step_24249
      (by rw [P.G₁]; exact P.fld_2012) (by rw [P.τ₁]; exact P.fld_409) (by rw [P.τ₁]; exact P.fld_1092) _ _
      (AuxNs38.aux_lem_32991 _ (fun i => ?_)) (AuxNs38.aux_lem_25197 _) (AuxNs38.aux_le_lem_2961 _) ?_ ?_
    · rw [P.n₁]; unfold aux_sym_6503.aux_sym_4361; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; exact P.fld_1088 _ hb.2.2.1
    · rw [P.T₁]; exact h_step_46586 _ hb.2.2.1
  have hJB : ∀ α, Nonempty (w.AuxNs3805 P.sc σ P.aux_sym_9753 ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α))) := by
    intro α
    have hb := aux_sym_7917 α
    rw [← (aux_sym_8806 α).aux_eq_lem_8015 (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_step_20624 w σ P.sc P.g P.T' P.fld_475 P.fld_2441 P.fld_2398 P.fld_2012 P.fld_409 P.fld_1092 _ _
      (AuxNs38.aux_lem_32991 _ (fun i => ?_)) (AuxNs38.aux_lem_25197 _) (AuxNs38.aux_le_lem_2961 _) ?_ h_step_6526
    · rw [P.n_eq]; unfold AuxStruct14.auxDef_13255 AuxStruct14.aux_sym_8131; dsimp only
      have := (aux_sym_8806 α).anti (Nat.zero_le i); have := hb.2.2.1; unfold AuxStruct14.n at *; split_ifs <;> omega
    · rw [P.n_eq]; exact P.fld_1411
  have aux_sym_4873 := fun α => (h_step_46070 α).some
  have JB := fun α => (hJB α).some
  obtain ⟨h_step_13420, h_step_55255⟩ := h_step_47666 1 σ P.aux_sym_9753 aux_sym_5088 P.fld_769 P.log_fld_24
    (fun α => by
      have hb := aux_sym_7917 α
      obtain ⟨hA1, hA2⟩ := P.fld_1450 (aux_sym_8806 α).n hb.2.2.1
      refine ⟨by rw [h_step_52882]; exact hA1, ?_, by rw [h_step_52882]; exact hA2⟩
      rw [hgq]; exact h_step_22645 _ hb.2.2.1) aux_sym_4873 JB
  have htA : ∀ α, aux_sym_6470 α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (aux_sym_6470 α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (aux_sym_7917 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_step_35348 α
    linarith only [h2, h3, h4, h_step_30079, ha0]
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
  have h_step_18664 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  set S := (Finset.Icc ⌈8 * (4 * (c : ℝ)) * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime with hS
  have h_step_34360 : ∀ Q ∈ S, 32 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ Z := by
    intro Q hQ
    rw [hS, Finset.mem_subtype, Finset.mem_Icc] at hQ
    have e : 8 * (4 * (c : ℝ)) * m = 32 * c * m := by ring
    exact ⟨e ▸ (Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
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
  have h_step_34892 : ∀ (Q : ℝ), 32 * (c : ℝ) * m ≤ Q → ∀ α, 16 * (β * Real.exp (aux_sym_6470 α * P.g.η)) ≤
      Q * (β * Real.exp (iA α * P.g.η)) := fun Q hQ α =>
    aux_le_lem_5890 hc1 hm0 hmM ha0 (aux_sym_7917 α).2.1 (h_step_2835 α).1 (h_step_35348 α) hQ
  obtain ⟨p₀, hp₀⟩ := aux_eq_lem_12966 (L := L) P.fld_364
  have hQs : ∀ Q ∈ P.Qs, aux_sym_8606 L Q ∧ Q ≠ q₀ ∧ ((Q : ℕ) : ℝ) ≤ T ∧ ∀ α,
      3 * (β * Real.exp (aux_sym_6470 α * P.g.η)) ≤ ((Q : ℕ) : ℝ) * (β * Real.exp (iA α * P.g.η)) := by
    intro Q hQ
    obtain ⟨hlo, hhi⟩ := P.fld_344 Q hQ
    refine ⟨P.fld_956 Q hQ, fun h => ?_, by linarith only [hhi, h_step_21250], fun α => ?_⟩
    · rw [h] at hlo; linarith only [hlo, h_step_43684]
    · have h_step_17156 := h_step_34892 _ (h_step_41320.trans hlo.le) α
      have : 0 ≤ β * Real.exp (aux_sym_6470 α * P.g.η) := by positivity
      linarith only [h_step_17156, this]
  have hPs : ∀ p ∈ aux_decl_966 σ S, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧
      w.aux_sym_9065 < (p.1.P : ℕ) ∧ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ T ∧
      (∀ α, 16 * (β * Real.exp (aux_sym_6470 α * P.g.η)) ≤ (p.1.P : ℕ) * (β * Real.exp (iA α * P.g.η))) ∧
      p.1.P ∉ P.Qs := by
    intro p hp
    obtain ⟨hpS, hfr⟩ := (iff_of_alg_hom_finset_lem_2 σ S p).1 hp
    obtain ⟨h32, h_step_50881⟩ := h_step_34360 _ hpS
    refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [h_step_50881, aux_sym_1266]) _).trans h_step_13062,
      h_step_34892 _ h32, fun hmem => ?_⟩
    · have e1 : (m : ℝ) < 32 * c * m := by nlinarith only [hc1, hm0]
      have e2 : w.aux_sym_9065 ≤ ℓ := P.aux_sym_5715
      have aux_sym_7858 : ℓ ≤ m := P.fld_2246
      linarith only [e2, aux_sym_7858, e1, h32]
    · have := (P.fld_344 _ hmem).1; linarith only [this, h_step_50881]
  have h_step_51670 : ∀ α, aux_sym_5088 (aux_sym_8806 α).n + 1 = w.m0 * (∏ Q ∈ P.Qs, (Q : ℕ)) * 2 ^ P.e (aux_sym_8806 α).n * P.v₁ :=
    fun α => by rw [hgq, P.fld_1219, P.fld_74]
  have h_step_8083 : ∀ α, P.aux_sym_9753 = (aux_sym_5088 (aux_sym_8806 α).n + 1) * 2 ^ (P.e (2 * m) - P.e (aux_sym_8806 α).n) := fun α => by
    rw [hgq]; exact h_step_30259 _ (aux_sym_7917 α).2.2.1
  have hu : ∀ α, T ^ aux_sym_9789 * ((q₀ : ℕ) : ℝ) ^ ((((aux_sym_8806 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤
      ((2 ^ P.e (aux_sym_8806 α).n : ℕ) : ℝ) := fun α => by push_cast; exact P.fld_2973 _ (aux_sym_7917 α).2.2.1
  have hv₁ : T ^ aux_sym_9789 ≤ (P.v₁ : ℝ) := by rw [P.fld_106]; exact Nat.le_ceil _
  have hN₀ : P.sc.Y ^ P.sc.n * (β * T) ^ (aux_sym_9789 * (P.sc.n + 2)) ≤ ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    rw [P.n_eq, ← P.fld_74]; exact P.fld_2682
  have aux_sym_10234 : (Fintype.card w.D : ℝ) * Real.log (P.aux_sym_9753 : ℝ) ≤ (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left P.log_fld_24 (by positivity)
  have h_step_44942 : ((m : ℝ) ^ c') ^ aux_sym_9789 ≤ β := by rw [← pow_mul]; exact P.aux_sym_5563
  have h_step_52989 : 2 * (m : ℝ) ^ c' * a * Real.log (P.aux_sym_9753 : ℝ) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.aux_sym_5031
  have h_step_24782 : ∀ α, Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) ≤ Real.log (P.aux_sym_9753 : ℝ) := fun α => by
    rw [h_step_52882]; exact (aux_sym_10160 _ (aux_sym_7917 α).2.2.1).2
  have h_step_39858 : ∀ α, 0 ≤ Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1 : ℝ) := fun α => by
    rw [h_step_52882]; exact (aux_sym_10160 _ (aux_sym_7917 α).2.2.1).1
  have h_step_6812 : (0 : ℝ) ≤ ℓ := by linarith [P.fld_2106]
  have h_step_1867 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg h_step_6812 c
  have hX2 : 0 ≤ 2 * a * Real.log (P.aux_sym_9753 : ℝ) := mul_nonneg (by positivity) h_step_38356
  have h_step_54013 : ∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) ≤ k * (2 * a * Real.log (P.aux_sym_9753 : ℝ)) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * Real.log (P.aux_sym_9753 : ℝ) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (aux_sym_7917 α).2.1 ha0.le) (h_step_24782 α) (h_step_39858 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDA : ∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle (mul_nonneg ha0.le h_step_1867 : (0 : ℝ) ≤ a * ℓ ^ c)
    have aux_sym_7858 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := mul_nonneg (by positivity) h_step_1867
    linarith only [e1, e2, aux_sym_7858, h_step_54013, h_step_52989]
  have h_step_35767 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (mul_nonneg (by positivity) h_step_1867 : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * Real.log (P.aux_sym_9753 : ℝ) := mul_nonneg (by positivity) h_step_38356
    have aux_sym_7858 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := mul_nonneg (by positivity) h_step_1867
    linarith only [e1, e2, aux_sym_7858, h_step_52989]
  have h_step_37761 : β ≤ j₀ := by rw [aux_sym_1391]; nlinarith only [h_step_55032, hβ]
  have h_step_29591 : β ≤ a := by linarith only [h_step_37761, h_step_38634, hβ]
  have h_step_13875 : β / T ≤ 2 * a := by
    have : β / T ≤ β := div_le_self hβ.le (by linarith only [aux_sym_4786])
    linarith only [this, h_step_29591, ha0]
  have h_step_51397 : 2 * a ≤ β * T := by
    have := mul_le_mul_of_nonneg_left h_step_2236 hβ.le
    linarith only [this, h_step_30079, ha0]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.fld_2764 P.fld_2507 σ q₀ p₀ hp₀
    P.fld_364 P.fld_2985 (Fin k) (by rw [Fintype.card_fin]; exact hkle.trans P.fld_403) P.Lp aux_sym_8806 iA aux_sym_6470
    P.aux_sym_8480 P.exp_fld_15 (fun α => (aux_sym_7917 α).2.2.2) h1 h0 (fun α => (aux_sym_7917 α).2.2.1.trans_eq P.n_eq.symm) P.Qs hQs
    (fun α => 2 ^ P.e (aux_sym_8806 α).n) (fun α => 2 ^ (P.e (2 * m) - P.e (aux_sym_8806 α).n)) P.v₁ (fun α => aux_sym_5088 (aux_sym_8806 α).n + 1)
    P.aux_sym_9753 ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) h_step_51670 h_step_8083 hu hv₁ hN₀ aux_sym_10234 P.card_fld aux_sym_4873 JB ((m : ℝ) ^ c') _ _
    ((m : ℝ) ^ 2)⁻¹ h_step_13420 h_step_55255 (one_le_pow₀ (by linarith)) h_step_44942 hDA h_step_35767 (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [aux_sym_3668]))) (aux_decl_966 σ S) hPs
    (fun α p => s α p.1.P) (fun p => 2 * m * a / ((p.1.P : ℕ) : ℝ)) (fun α p => hs1 α p.1.P)
    (fun α p => h_step_35520 α p.1.P) (fun p => div_nonneg (by positivity) (h_step_18664 _).le) (2 * a) h_step_13875 h_step_51397
    (fun α => le_of_eq_of_le (h_step_35348 α).symm (mul_le_mul_of_nonneg_right (aux_sym_7917 α).2.1 ha0.le))
  have h_step_40414 : ∀ α, r α * a = P.g.β * Real.exp ((aux_sym_6470 α : ℝ) * P.g.η) := h_step_35348
  simp only [← h_step_40414, Fintype.card_fin] at hI
  let aux_sym_4202 : Nat.Primes → ℝ := fun Q => ∑ α, ((P.g.aux_sym_4361 (iA α) (aux_sym_6470 α)).aux_sym_5421 (r α * a) (s α Q) (Q : ℕ) +
    ((aux_sym_8806 α).auxDef_13255 (iA α)).aux_sym_5421 (P.g.β * Real.exp (iA α * P.g.η)) (s α Q) (Q : ℕ) -
    s α Q * Real.log (Q : ℕ))
  let HH : Nat.Primes → ℝ := fun Q => ∑ α, (3 * P.g.β / T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * ((m : ℝ) ^ 2)⁻¹ *
    (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
    aux_sym_9789 * P.sc.n * Real.log (P.g.β * T) * (P.g.β * Real.exp (iA α * P.g.η)) / (Q : ℕ))
  have hI' : ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * aux_sym_4202 Q ≤
      (∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
        (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
        ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q +
        k * (10 ^ 4 * w.aux_sym_9065 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
          Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := by
    have e1 := log_sum_eq_of_alg_hom_lem w σ S aux_sym_4202
    have e2 := log_sum_eq_of_alg_hom_lem w σ S HH
    calc _ = ∑ p ∈ aux_decl_966 σ S, w.logCardDef_9 p * aux_sym_4202 p.1.P := e1.symm
      _ ≤ (∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
          (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) *
            ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
          ∑ p ∈ aux_decl_966 σ S, w.logCardDef_9 p * HH p.1.P +
          k * (10 ^ 4 * w.aux_sym_9065 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) *
            Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
            Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := hI
      _ = _ := by rw [e2] <;> rfl
  rw [← P.fld_74] at hI'
  let aux_sym_4889 : Nat.Primes → ℝ := fun Q => integralDef_11 ((m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (m : ℝ) ^ 2 -
    integralDef_11 (vr * (m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (vr * (m : ℝ) ^ 2)
  let aux_sym_6546 : Nat.Primes → ℝ := fun Q => ∑ α, (4 * ((aux_sym_8806 α).n : ℝ) * (P.g.β * Real.exp (iA α * P.g.η)) /
    ((Q : ℕ) : ℝ) + P.g.β / T * Real.log (r α * a / P.g.β) + 4 * P.g.η * s α Q * (P.g.K * P.g.η)) +
    (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)
  have h_step_18868 : 0 ≤ aux_sym_6518 := le_trans (div_nonneg hm0.le h_step_1867) h_step_11201
  have h_step_1144 : aux_sym_6518 * j₀ / wd ≤ 1 := aux_le_lem_3926 hc aux_sym_3668 (by positivity) h_step_53625
  have hg1 : ∀ Q ∈ S, (∑ α, r α) * aux_sym_6518 * a * (Real.log (Q : ℕ) * aux_sym_4889 Q) - Real.log (Q : ℕ) * aux_sym_6546 Q ≤
      Real.log (Q : ℕ) * aux_sym_4202 Q := by
    intro Q hQ
    have h_step_27082 : 8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) := by
      have := (h_step_34360 Q hQ).1; nlinarith only [this, hc1, hm0]
    have h := exp_log_le_of_finset_lem_6 aux_sym_8806 iA aux_sym_6470 P.aux_sym_8480 (fun α => (aux_sym_7917 α).2.2.2) h1 h0 (r := r) (F := F)
      (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (aux_sym_6518 := aux_sym_6518)
      (B := ℓ ^ c) (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_step_35348 h_step_45511 hm0 rfl h_step_18868 h_step_1144 h_step_1867
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
      (by rw [Fintype.card_fin]; linarith only [hn])
      {Q} (fun Q' hQ' α => by
        rw [Finset.mem_singleton.1 hQ']
        calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
              div_le_div₀ (by linarith only [ha0])
                (by have e1 := mul_le_mul_of_nonneg_right (aux_sym_7917 α).2.1 ha0.le; linarith only [e1])
                (by positivity) h_step_27082
          _ = M / c := by rw [← hmM]; field_simp
          _ ≤ _ := (h_step_2835 α).1)
      (div_nonneg hβ.le (by linarith only [aux_sym_4786])) s
      (fun α Q' _ => by
        rw [h_step_2211]; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
    erw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
    rw [Fintype.card_fin] at h
    exact h
  have h_step_45126 : ∀ Q : Nat.Primes, 0 ≤ idealAlgHomPrimeDef L σ (Q : ℕ) ∧ idealAlgHomPrimeDef L σ (Q : ℕ) ≤ 1 :=
    fun Q => le_of_alg_hom_lem σ _
  have h_step_24194 : (∑ α, r α) * aux_sym_6518 * a * ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * aux_sym_4889 Q -
      ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * aux_sym_6546 Q ≤
      ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * aux_sym_4202 Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have h := mul_le_mul_of_nonneg_left (hg1 Q hQ) (h_step_45126 Q).1
    calc _ = idealAlgHomPrimeDef L σ (Q : ℕ) * ((∑ α, r α) * aux_sym_6518 * a * (Real.log (Q : ℕ) * aux_sym_4889 Q) -
          Real.log (Q : ℕ) * aux_sym_6546 Q) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have h_step_33604 : ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q ≤
      ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) * ∑ α, (3 * P.g.β / T +
        10 ^ 4 * w.aux_sym_9065 ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) *
          Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
        aux_sym_9789 * (2 * m) * ℓ * (P.g.β * Real.exp (iA α * P.g.η)) / ((Q : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_)
      (mul_nonneg (h_step_45126 Q).1 (Real.log_natCast_nonneg _))
    have hn2 : ((P.sc.n : ℕ) : ℝ) = 2 * m := by rw [P.n_eq]; push_cast; ring
    rw [hn2]
    have hl : Real.log (P.g.β * T) ≤ ℓ := P.log_fld_23
    gcongr
  have hX := prime_log_le_lem_8 (c := 4 * (c : ℝ)) (m := (m : ℝ)) (vr := vr) (Z := Z)
    (sh := idealAlgHomPrimeDef L σ) (by positivity) (by linarith only [aux_sym_3668]) (by positivity) (fun p => le_of_alg_hom_lem σ p)
  obtain ⟨h_step_18775, h_step_24237⟩ := prime_log_le_lem_4 ⌈8 * (4 * (c : ℝ)) * m⌉₊ aux_sym_1266
  have hS0 : ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum fun Q _ => mul_le_of_le_one_left (Real.log_natCast_nonneg _)
      (h_step_45126 Q).2) ?_
    linarith only [h_step_18775, hZT]
  have hS1 : ∑ Q ∈ S, idealAlgHomPrimeDef L σ (Q : ℕ) * Real.log (Q : ℕ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2 := by
    refine le_trans (Finset.sum_le_sum fun Q _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (h_step_45126 Q).2) (h_step_18664 Q).le) ?_
    linarith only [h_step_24237, h_step_55398]
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_step_12943
  have h_step_2706 : 0 ≤ Real.log (P.N₀ : ℝ) := Real.log_nonneg hN1
  have h_step_7420 : ∑ α, r α * a * Real.log (↑(aux_sym_5088 (aux_sym_8806 α).n) + 1) + k * a * ℓ ^ c ≤
      ∑ α, r α * a * (Real.log (P.N₀ : ℝ) + (((aux_sym_8806 α).n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) /
        (Fintype.card w.D : ℝ) + (2 * (aux_sym_9789 : ℝ) + 3) * ℓ) + k * a * ℓ ^ c := by
    refine add_le_add (Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by linarith only [(aux_sym_7917 α).1]) ha0.le)) le_rfl
    rw [h_step_52882]; exact h_step_54585 _ (aux_sym_7917 α).2.2.1
  have h_step_49658 : 0 ≤ Real.log ((q₀ : ℕ) : ℝ) := Real.log_nonneg aux_sym_1386
  refine (LogSqrtNs.le_of_log_sqrt_lem (Ps := S) (sh := fun Q => idealAlgHomPrimeDef L σ (Q : ℕ)) (r := r)
    (n := fun α => ((aux_sym_8806 α).n : ℝ)) (E := fun α => P.g.β * Real.exp (iA α * P.g.η))
    (hi := fun α => P.g.β * Real.exp (iA α * P.g.η)) (s := s) (f := aux_sym_4889) (aux_sym_6518 := aux_sym_6518) (a := a) (m := m)
    (ℓ := ℓ) (β := P.g.β) (T := T) (η := P.g.η) (K := P.g.K) (z := (Fintype.card w.D : ℝ) * (m * ℓ ^ 2))
    (lq := Real.log ((q₀ : ℕ) : ℝ)) (d := Fintype.card w.D) (ce := aux_sym_9789) (aux_sym_9065 := w.aux_sym_9065)
    (aux_sym_9989 := Real.log (P.N₀ : ℝ)) hc aux_sym_6142 P.fld_2106 P.fld_2246 h_step_11201 ha0 hβ h_step_29591 h_step_25893
    (fun α => ⟨(aux_sym_7917 α).1, (aux_sym_7917 α).2.1⟩) (fun α => ⟨by positivity, by exact_mod_cast (aux_sym_7917 α).2.2.1⟩) hn
    (fun α => ⟨by positivity, ((h_step_2835 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α => ⟨by positivity, ((h_step_2835 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, h_step_35520 α Q⟩) h_step_45126 hη.le h_step_29504 (by positivity) h_step_27655 (by positivity) h_step_9658 aux_sym_1538 h_step_49658 hlq
    (by positivity) h_step_35407 P.aux_sym_5715 h_step_2706 h_step_8977 hS0 hS1 h_step_7420 (show (k : ℝ) * m * M * ℓ ^ c ≤ k * a * ℓ ^ c from le_of_eq (by rw [← hmM] <;> ring)) ?_ hX hY).trans
    (le_of_eq (by ring))
  exact h_step_24194.trans (hI'.trans (add_le_add (add_le_add le_rfl h_step_33604) le_rfl))

end aux_sym_9833.Field.AuxNs305
