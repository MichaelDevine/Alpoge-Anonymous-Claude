module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Finset.ExpLogNnrealEq5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

variable {w : aux_sym_9833.AuxNs1686}

theorem of_nnreal_lem_411 {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {a b : σ → aux_sym_2427} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ}
    (S : SqrtNnrealCardStruct w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em) {D' R' o' ν' e' U' δ' h_step_32918 h_step_53829 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ h_step_32918) (hΛ : h_step_45206 ≤ h_step_53829) (hem : em ≤ em') :
    ∃ S' : SqrtNnrealCardStruct w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' h_step_32918 aux_sym_10453 h_step_53829 em', S'.y = S.y := by
  obtain ⟨ζ, hζ, h_step_42453⟩ := S.aux_sym_3679
  refine ⟨{ y := S.y
            rat := AuxNs207.aux_lem_32701 S.rat hR hD ho
            aux_sym_9458 := S.aux_sym_9458.trans hν
            aux_sym_3679 := ⟨ζ, hζ, fun X hX => (h_step_42453 X hX).trans
              (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
            abv := aux_sym_5838.of_nnreal_lem_6 hU hδ S.abv
            upper := fun ζ₁ hζ₁ => AuxNs207.aux_lem_29511 (S.upper ζ₁ hζ₁)
              (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
            mod := AuxNs207.aux_lem_4921 S.mod hΛ hem }, rfl⟩

theorem aux_nonempty_lem_63 {sc : AuxStruct286} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} (S : AuxStruct309 w sc h η σ₀ g q D R o ε lo U δ) {D' R' o' ε' U' δ' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ') :
    Nonempty (AuxStruct309 w sc h η σ₀ g q D' R' o' ε' lo U' δ') := by
  obtain ⟨s', hs'⟩ := aux_sym_5838.AuxStruct23.mono hD hR ho hε S.st
  exact ⟨{ st := s', abv := by rw [hs']; exact aux_sym_5838.of_nnreal_lem_6 hU hδ S.abv }⟩

theorem aux_lem_15758 {c c' : ℕ} {Θ aux_sym_2771 : ℝ} {sc : AuxStruct286} {h η : ℝ} {M M' : ℕ} (S : LogStruct c Θ sc h η M)
    (hc : c' ≤ c) (hΘ : Θ ≤ aux_sym_2771) (h_step_42604 : aux_sym_2771 ^ c' ≤ sc.T) (hM : (M' : ℝ) ≤ aux_sym_2771) : LogStruct c' aux_sym_2771 sc h η M' := by
  exact ⟨S.ge.trans hΘ, h_step_42604, hM, S.eta.trans hΘ, S.aux_sym_4386.trans hΘ, S.hT.trans hΘ, S.aux_sym_10092, S.aux_sym_6187,
    S.fld_2754⟩

theorem card_eq_lem_42 (m r : ℕ) (Λ : Type) [Fintype Λ] (hr : r < m) :
    Fintype.card (AuxNs5398 m r Λ) = Fintype.card Λ * (r + 1) := by
  have e : AuxNs5398 m r Λ ≃ Λ × Fin (r + 1) :=
    { toFun := fun α => (α.1.1, ⟨(α.1.2 : ℕ) + r - m, by have := α.1.2.isLt; omega⟩)
      invFun := fun β => ⟨(β.1, ⟨(β.2 : ℕ) + m - r, by have := β.2.isLt; omega⟩), by
        have := β.2.isLt
        show m ≤ (β.2 : ℕ) + m - r + r
        omega⟩
      left_inv := fun α => by
        obtain ⟨⟨l, s⟩, hs⟩ := α
        have hs' : m ≤ (s : ℕ) + r := hs
        have := s.isLt
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)))
      right_inv := fun β => by
        obtain ⟨l, t⟩ := β
        have := t.isLt
        exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem card_sum_le_lem_3 {σ : Type} [Fintype σ] (a : σ → aux_sym_2427) (ha : ∀ α j k, a α j k ≤ 1) {η : ℝ} (hη : 0 < η)
    (h_step_21851 : η ≤ 1 / 10000) (m : ℕ) : ∑ α, aux_sym_2427.wt (a α) η m 0 (logDef_54 η) ≤ Fintype.card σ * m := by
  have hw : (logDef_54 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold logDef_54
    exact (Int.ceil_lt_add_one _).le
  have h2 : (logDef_54 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hw hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  have aux_sym_4200 : Real.exp (logDef_54 η * η) ≤ 2 := by
    calc Real.exp (logDef_54 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]
  have hnn : (0 : ℤ) ≤ logDef_54 η := by
    unfold logDef_54
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have aux_sym_3753 : ∀ α, aux_sym_2427.wt (a α) η m 0 (logDef_54 η) ≤ m := fun α => by
    have h := exp_le_lem_275 (a α) (ha α) hη.le m hnn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  calc ∑ α, aux_sym_2427.wt (a α) η m 0 (logDef_54 η) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => aux_sym_3753 α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem aux_le_lem_8799 {ce c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hs : AuxNs4777.LogStruct9 ce c B x sc h) : 1 ≤ sc.Y := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_23650 : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans hs.fld_2143
  have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.aux_sym_7409
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_step_5984 : sc.lo ≤ sc.Y := le_trans (sc.aux_sym_7862 P hP).1 (sc.aux_sym_7862 P hP).2
  exact ((one_le_pow₀ h_step_36435).trans hs.aux_sym_4805).trans h_step_5984

theorem log_le_lem_745 {ce c : ℕ} {B x Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M : ℕ} (hs : AuxNs4777.LogStruct9 ce c B x sc h)
    (hS : LogStruct c Θ sc h η M) (hc : 1 ≤ c) :
    100 ≤ sc.T ∧ sc.T ≤ h ∧ Real.exp 1 ≤ sc.Y ∧ (sc.n : ℝ) ≤ Θ ∧ Real.log sc.T ≤ Θ := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have h_step_6216 : sc.T ≤ h := (le_self_pow₀ aux_sym_9572 hc0).trans hs.fld_2143
  have h_step_23650 : 1 ≤ h := aux_sym_9572.trans h_step_6216
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.aux_sym_7409
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_step_5984 : sc.lo ≤ sc.Y := le_trans (sc.aux_sym_7862 P hP).1 (sc.aux_sym_7862 P hP).2
  have h_step_36435 : 100 ≤ h * sc.T := by nlinarith [sc.aux_sym_5686]
  have aux_sym_5406 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) hc0
  have hY : 100 ≤ sc.Y := by linarith [hs.aux_sym_4805]
  have he : Real.exp 1 ≤ sc.Y := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hY
  have h_step_8188 : 1 ≤ Real.log sc.Y := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hn : (sc.n : ℝ) ≤ Θ := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_8188).trans hS.aux_sym_4386
  have h_step_10141 : Real.log sc.T ≤ Θ := (Real.log_le_log aux_sym_4786 (by nlinarith)).trans hS.hT
  exact ⟨sc.aux_sym_5686, h_step_6216, he, hn, h_step_10141⟩

theorem aux_le_lem_3165 {c : ℕ} {Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M : ℕ} (hS : LogStruct c Θ sc h η M) (k : ℕ)
    (hk : 19683 * k ≤ c) : aux_sym_7357.aux_decl_302 sc 9 ≤ Θ ^ (-(k : ℝ)) := by
  have h_step_23845 : 0 < Θ := by linarith [hS.ge]
  have h_step_36657 : 1 ≤ Θ := by linarith [hS.ge]
  have h_step_41210 : 0 < Θ ^ c := pow_pos h_step_23845 c
  unfold aux_sym_7357.aux_decl_302
  have aux_sym_5406 : ((1 / 3 : ℝ) ^ 9) = 1 / 19683 := by norm_num
  rw [aux_sym_5406]
  calc sc.T ^ (-(1 / 19683 : ℝ)) ≤ (Θ ^ c) ^ (-(1 / 19683 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h_step_41210 hS.pow_le (by norm_num)
    _ = Θ ^ (-((c : ℝ) / 19683)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845.le]
        congr 1
        ring
    _ ≤ Θ ^ (-(k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le h_step_36657
        have : (19683 * k : ℝ) ≤ c := by exact_mod_cast hk
        linarith

end aux_sym_10207.AuxNs259.AuxNs1498
