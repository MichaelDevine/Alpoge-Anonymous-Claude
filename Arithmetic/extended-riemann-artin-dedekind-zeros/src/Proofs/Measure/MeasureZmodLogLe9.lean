module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207


private theorem zmod_finset_le_lem_8 (q p : ℕ) [NeZero q] [NeZero p] :
    (Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val).card ≤ p * p := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val)
    (t := Finset.range p ×ˢ Finset.range p)
    (fun x : ZMod q × ZMod p => (x.2.val, x.1.val + x.2.val - q)) (by
      intro x hx
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have h1 := ZMod.val_lt x.1
      have h2 := ZMod.val_lt x.2
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega) (by
      intro x hx y hy hxy
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have hy' : q ≤ y.1.val + y.2.val := (Finset.mem_filter.1 hy).2
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h3 : x.1.val = y.1.val := by omega
      exact Prod.ext (ZMod.val_injective _ h3) (ZMod.val_injective _ h1))
  simpa [Finset.card_product] using h

private theorem zmod_finset_le_lem_20 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] (α : σ) :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) ≤
      (p α : ℝ) / q α *
        (Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) : ℝ) := by
  classical
  let f : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) →+ ZMod (q α) × ZMod (p α) :=
    ((Pi.evalAddMonoidHom (fun β => ZMod (q β)) α).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))).prod
      ((Pi.evalAddMonoidHom (fun β => ZMod (p β)) α).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
  have hf : ∀ t, f t = (t.2.1 α, t.2.2 α) := fun t => rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(0, Pi.single α x, Pi.single α y), by simp [hf]⟩
  set k := (Finset.univ.filter fun t => f t = 0).card with hk
  have h_step_23817 : ∀ h, (Finset.univ.filter fun t => f t = h).card = k := fun h =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj h) (hsurj 0)
  have hG : Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) =
      q α * p α * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [h_step_23817, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
  have hS : (Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card =
      (Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val) (by
        intro t ht
        simpa [hf] using ht)]
    rw [Finset.sum_const_nat]
    intro h hh
    rw [← h_step_23817 h, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      have := (Finset.mem_filter.1 hh).2
      rw [hf] at h'
      subst h'
      exact this
  have hB := zmod_finset_le_lem_8 (q α) (p α)
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [hS, hG]
  push_cast
  have hB' : ((Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card : ℝ)
      ≤ p α * p α := by exact_mod_cast hB
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc _ ≤ (p α * p α : ℝ) * k := mul_le_mul_of_nonneg_right hB' aux_sym_6142
    _ = _ := by field_simp

private theorem zmod_finset_le_lem_28 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        zmodDef_292 (zmodDef_292 t.1 t.2.2) t.2.1 ≠ zmodDef_292 t.1 (zmodDef_292 t.2.1 t.2.2)).card : ℝ) ≤
      (∑ α, (p α : ℝ) / q α) * (Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
        Fintype.card (∀ α, ZMod (p α))) := by
  classical
  set G := (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))
  have hsub : (Finset.univ.filter fun t : G =>
        zmodDef_292 (zmodDef_292 t.1 t.2.2) t.2.1 ≠ zmodDef_292 t.1 (zmodDef_292 t.2.1 t.2.2)) ⊆
      Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply ht.2
    funext α
    have hlt : (t.2.1 α).val + (t.2.2 α).val < q α := by
      have := hno α (Finset.mem_univ _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      exact this
    have hc : (t.2.2 α).val < q α := by omega
    simp only [zmodDef_292]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hcard : Fintype.card G = Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
      Fintype.card (∀ α, ZMod (p α)) := by
    simp only [G, Fintype.card_prod, mul_assoc]
  calc ((Finset.univ.filter fun t : G =>
        zmodDef_292 (zmodDef_292 t.1 t.2.2) t.2.1 ≠ zmodDef_292 t.1 (zmodDef_292 t.2.1 t.2.2)).card : ℝ)
      ≤ ((Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
          q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((Finset.univ.filter fun t : G => q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ α, (p α : ℝ) / q α * (Fintype.card G : ℝ) :=
        Finset.sum_le_sum fun α _ => zmod_finset_le_lem_20 α
    _ = _ := by
        rw [← Finset.sum_mul, hcard]
        push_cast
        ring


variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem aux_le_lem_6187 (hT : auxDef_12108 sc) : 6 * aux_decl_302 sc 1 ≤ auxDef_10536 sc := by
  have aux_sym_2708 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) aux_sym_2708
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) aux_sym_2708
  have e1 : aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold aux_decl_302; norm_num
  have aux_sym_7858 : auxDef_10536 sc = sc.T ^ (8 / 27 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
    unfold auxDef_10536 aux_decl_302
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  have aux_sym_10106 : (6 : ℝ) ≤ sc.T ^ (8 / 27 : ℝ) := by
    have aux_sym_5406 : (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) = sc.T ^ (32 / 27 : ℝ) := by
      rw [← Real.rpow_mul_natCast aux_sym_4786.le]
      norm_num
    have aux_sym_1561 : (6 : ℝ) ^ (4 : ℕ) ≤ (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) := by
      rw [aux_sym_5406]
      calc (6 : ℝ) ^ (4 : ℕ) ≤ sc.T := le_trans (by norm_num) aux_sym_2708
        _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (32 / 27 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 aux_sym_1561
  rw [e1, aux_sym_7858]
  exact mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)

private theorem aux_le_lem_6061 (hT : auxDef_12108 sc) {M τ S : ℝ} (hM : M = 0 ∨ 1 ≤ M) (h_step_31128 : 0 ≤ τ)
    (hτ : τ ≤ M * (sc.T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    8 * aux_sym_406 τ S ≤ aux_decl_302 sc 1 * √M := by
  have aux_sym_2708 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) aux_sym_2708
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) aux_sym_2708
  have he0 : 0 ≤ aux_decl_302 sc 1 := by unfold aux_decl_302; positivity
  have aux_sym_7333 : 0 ≤ M := by rcases hM with h | h <;> linarith
  have hinner : 64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ aux_decl_302 sc 1 ^ 2 * M := by
    rcases hM with h0 | h1
    · have : τ = 0 := le_antisymm (by rw [h0] at hτ; simpa using hτ) h_step_31128
      rw [this, h0, Real.zero_rpow (by norm_num)]
      simp
    · have hinv : (sc.T ^ 10)⁻¹ = sc.T ^ (-10 : ℝ) := by
        rw [Real.rpow_neg aux_sym_4786.le]
        norm_cast
      have h_step_29910 : τ ^ ((3 : ℝ) / 4) ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ ^ ((3 : ℝ) / 4) ≤ (M * sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow h_step_31128 (by rw [← hinv]; exact hτ) (by norm_num)
          _ = M ^ ((3 : ℝ) / 4) * (sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow aux_sym_7333 (by positivity)
          _ = M ^ ((3 : ℝ) / 4) * sc.T ^ (-15 / 2 : ℝ) := by
              rw [← Real.rpow_mul aux_sym_4786.le]
              norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc M ^ ((3 : ℝ) / 4) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
                _ = M := Real.rpow_one M
      have htS : τ * S ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ * S ≤ (M * sc.T ^ (-10 : ℝ)) * sc.T :=
              mul_le_mul (by rw [← hinv]; exact hτ) hS hS0 (by positivity)
          _ = M * sc.T ^ (-9 : ℝ) := by
              rw [mul_assoc]
              congr 1
              calc sc.T ^ (-10 : ℝ) * sc.T = sc.T ^ (-10 : ℝ) * sc.T ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = sc.T ^ (-9 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)) aux_sym_7333
      have aux_sym_5187 : aux_decl_302 sc 1 ^ 2 = sc.T ^ (41 / 6 : ℝ) * sc.T ^ (-15 / 2 : ℝ) := by
        unfold aux_decl_302
        rw [← Real.rpow_mul_natCast aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]
        norm_num
      have h_step_34892 : (256 : ℝ) ≤ sc.T ^ (41 / 6 : ℝ) := by
        calc (256 : ℝ) ≤ sc.T := le_trans (by norm_num) aux_sym_2708
          _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (41 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      have hp : 0 ≤ sc.T ^ (-15 / 2 : ℝ) := by positivity
      rw [aux_sym_5187]
      have hMp : 0 ≤ M * sc.T ^ (-15 / 2 : ℝ) := mul_nonneg aux_sym_7333 hp
      nlinarith [mul_le_mul_of_nonneg_right h_step_34892 hMp]
  unfold aux_sym_406
  have h_step_504 : (8 : ℝ) = √64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h_step_504, ← Real.sqrt_mul (by norm_num)]
  calc √(64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) ≤ √(aux_decl_302 sc 1 ^ 2 * M) := Real.sqrt_le_sqrt hinner
    _ = aux_decl_302 sc 1 * √M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0]

theorem log_of_zmod_nnreal_lem_3 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} (hp : ∀ α m μ, p' α m μ ≤ p α m μ)
    (hU : U ≤ sc.T ^ (1 / 1000 : ℝ)) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧ Nonempty (w.AuxNs3805 sc (Q α) (p' α)))
    (h : AuxNs6750 sc p y lo U δ) : AuxNs6750 sc p' y lo (U - 5 * Real.log sc.T) (2 * δ + auxDef_10536 sc) := by

  classical
  intro Q _ hQq h_step_37700 J'
  set T := sc.T with h_step_53689
  have aux_sym_2708 : (10 : ℝ) ^ 4 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by norm_num) aux_sym_2708
  have aux_sym_9572 : 1 ≤ T := le_trans (by norm_num) aux_sym_2708
  have h_step_8625 : 0 ≤ Real.log T := Real.log_nonneg aux_sym_9572
  have h_step_11388 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_step_47979 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one T
  have h_step_18664 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm1 : ∀ α, 1 ≤ (Q α : ℝ) * T ^ 4 := fun α =>
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      (one_le_pow₀ aux_sym_9572)
  let Q₀ : σ → ℕ := fun α => ⌈(Q α : ℝ) * T ^ 4⌉₊
  have h_step_34288 : ∀ α, (Q α : ℝ) * T ^ 4 ≤ Q₀ α := fun α => Nat.le_ceil _
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨by
    have : (0 : ℝ) < Q₀ α := lt_of_lt_of_le (by linarith [hm1 α]) (h_step_34288 α)
    exact_mod_cast this.ne'⟩
  have h_step_2841 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (h_step_18664 α).le (one_le_pow₀ aux_sym_9572)) (h_step_34288 α)
  have h_step_54957 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have aux_sym_10764 : (Q₀ α : ℝ) ≤ 2 * ((Q α : ℝ) * T ^ 4) := by
      have := (Nat.ceil_lt_add_one (by linarith [hm1 α] : (0 : ℝ) ≤ (Q α : ℝ) * T ^ 4)).le
      linarith [hm1 α]
    calc Real.log (Q₀ α) ≤ Real.log (2 * ((Q α : ℝ) * T ^ 4)) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) aux_sym_10764
      _ = Real.log 2 + (Real.log (Q α) + 4 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (mul_pos (h_step_18664 α) (pow_pos aux_sym_4786 4)).ne',
            Real.log_mul (h_step_18664 α).ne' (pow_pos aux_sym_4786 4).ne',
            Real.log_pow]
          push_cast
          ring
      _ ≤ U := by linarith [(h_step_37700 α).2]
  have h_step_43500 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_step_37700 α).1.trans (Real.log_le_log (h_step_18664 α) (h_step_2841 α))
  have h_step_35862 : ∀ α, (q α : ℝ) * T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_step_2841 α)
  have h_step_183 : ∀ α, Real.log (Q₀ α) ≤ T ^ (1 / 1000 : ℝ) := fun α => (h_step_54957 α).trans hU
  have h_step_7095 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [(h_step_37700 α).2]
  have J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (p' α) := fun α =>
    Classical.choice (hex Q₀ h_step_35862 (fun α => ⟨h_step_43500 α, h_step_54957 α⟩) α).2
  have aux_sym_3377 : ∀ α, w.AuxNs3805 sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQq (fun α => ⟨(h_step_37700 α).1, h_step_7095 α⟩) α).1
  have h₂ := h Q hQq (fun α => ⟨(h_step_37700 α).1, h_step_7095 α⟩) aux_sym_3377
  have h₁ : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (aux_sym_3377 α).toAuxStruct96.toAuxStruct302)
      (Real.sqrt (∑ _α : σ, aux_decl_302 sc 1 ^ 2)) :=
    aux_sym_10207.AuxNs207.sqrt_sum_lem_2 fun α => of_log_lem_23 (hp α) (J₀ α) (aux_sym_3377 α) (h_step_34288 α) hT (h_step_183 α)
  set M : ℝ := (Fintype.card σ : ℝ) with h_step_20107
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_step_38171
  set τ : ℝ := ∑ α, (q α : ℝ) / Q α with h_step_20118
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_26114 : M ≤ T := hσ.trans h_step_47979
  have h_step_3981 : ∀ α, (q α : ℝ) / Q α ≤ (T ^ 10)⁻¹ := fun α => by
    rw [div_le_iff₀ (h_step_18664 α), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQq α
  have h_step_31128 : 0 ≤ τ := Finset.sum_nonneg fun α _ => by positivity
  have h_step_34731 : τ ≤ M * (T ^ 10)⁻¹ := by
    calc τ ≤ ∑ _α : σ, (T ^ 10)⁻¹ := Finset.sum_le_sum fun α _ => h_step_3981 α
      _ = M * (T ^ 10)⁻¹ := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : τ ≤ 1 := by
    refine h_step_34731.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc M ≤ T := h_step_26114
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hST : S ≤ T := by
    calc S ≤ ∑ _α : σ, T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_step_183 α
      _ = M * T ^ (1 / 1000 : ℝ) := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one T
  have aux_sym_3024 := card_of_log_nnreal_lem_13 hT hσ h_step_183 J₀ (S := S) le_rfl
  have h_step_40890 := zmod_finset_le_lem_28 (Q := Q₀) (q := Q) (p := q)
  have hc := aux_sym_10207.AuxNs207.aux_lem_18612 (act := zmodDef_292) (aux_sym_9388 := zmodDef_292) (h_step_36454 := zmodDef_292) h₁ h₂
    (fun d => (Equiv.addRight (fun α => (((d α).val : ℕ) : ZMod (Q₀ α)))).bijective) h_step_31128 hτ1
    (by
      convert h_step_40890 using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) aux_sym_3024
  have hq4 : ∀ α, (q α : ℝ) * T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)) (hQq α)
  have h_step_28705 : M = 0 ∨ 1 ≤ M := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · left; simp [M, h0]
    · right
      show (1 : ℝ) ≤ (Fintype.card σ : ℝ)
      exact_mod_cast h0
  have hk := aux_le_lem_6061 hT h_step_28705 h_step_31128 h_step_34731 hS0 hST
  have he0 : 0 ≤ aux_decl_302 sc 1 := by unfold aux_decl_302; positivity
  have hsq : Real.sqrt (∑ _α : σ, aux_decl_302 sc 1 ^ 2) = aux_decl_302 sc 1 * √M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul aux_sym_7333, Real.sqrt_sq he0,
      mul_comm]
  have h₀ : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) y
      ((2 * δ + 4 * aux_decl_302 sc 1) * √M) := by
    refine aux_sym_10207.AuxNs207.aux_lem_29511 hc ?_
    rw [hsq]
    nlinarith [hk]
  have hd := aux_sym_10207.aux_sym_7357.aux_lem_32676 hT hσ y h_step_183 J₀ h₀ hq4 h_step_34288 J'
  refine aux_sym_10207.AuxNs207.aux_lem_29511 hd ?_
  have aux_sym_10106 := aux_le_lem_6187 hT
  have h_step_35520 : 0 ≤ √M := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_10106 h_step_35520]

end aux_sym_10207.aux_sym_7357
