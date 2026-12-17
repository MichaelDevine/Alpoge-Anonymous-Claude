module

public import Proofs.ZMod.ZmodNnreal2
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Finset.ExpLogNnreal10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

open Classical

variable (w : aux_sym_9833.AuxNs1686)

def AuxNs2680 (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U zc : ℝ) : Prop :=
  ∀ P : aux_sym_2427, P.AuxNs149 m k₀ k₁ →
    (∀ (Q : ℕ) [NeZero Q], lo ≤ Real.log Q → Real.log Q ≤ U → Nonempty (w.AuxNs3805 sc Q (P.aux_sym_3831 h η))) ∧
      ∀ (q : ℕ) [NeZero q], zc ≤ Real.log q → Real.log q ≤ U →
        ∃ ζ : ZmodDistLogStruct2 w sc q (P.aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure AuxStruct23 (sc : AuxStruct286) (h η : ℝ) (P : σ → aux_sym_2427) (q : σ → ℕ) [∀ α, NeZero (q α)] (D R o ε : ℝ) where
  ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) ((P α).aux_sym_3831 h η)
  good : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)
  y : AuxStruct302 w (Box q)
  rat : AuxNs243 y R D o
  aux_sym_3679 : aux_sym_7087 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (ε * Real.sqrt (Fintype.card σ))

variable {w}

def AuxNs144 (sc : AuxStruct286) (h η : ℝ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : AuxStruct302 w (Box q)) (P₁ : σ → aux_sym_2427)
    (q₁ : σ → ℕ) [∀ α, NeZero (q₁ α)] (δ₁ : ℝ) : Prop :=
  ∀ J : ∀ α, w.AuxNs3805 sc (q₁ α) ((P₁ α).aux_sym_3831 h η),
    Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))

namespace aux_sym_6449

variable {Pl h_step_43816 : Type} [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ}

def aux_sym_30 (v : ℤ) (X : Box q) (π : Pl) : ℤ :=
  (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ)

def aux_sym_6877 (v : ℤ) (X : Box q) : Pl → Fin 2 := fun π => if e.aux_sym_30 v X π = 0 then 0 else 1

def aux_sym_4055 (a : ℕ) (q : σ → ℕ) : σ → ℕ := fun α =>
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then a * q α else q α / a
  | Sum.inr _ => q α

def AuxNs1035 (a : ℕ) (q : σ → ℕ) : Prop := 1 ≤ a ∧ ∀ π, a ∣ q (e.lo π)

def auxDef_2378 (a : ℕ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) : ℕ :=
  a * (X' (e.lo π)).val + (X' (e.up π)).val % a

def auxDef_11200 (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) : ℤ :=
  (((X' (e.up π)).val / a : ℕ) : ℤ) - ((X' (e.lo π)).val : ℤ) - w * (e.auxDef_2378 a X' π : ℤ)

def ex (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then ((e.auxDef_11200 a w X' π : ℤ) : ZMod (q α)) else ((e.auxDef_2378 a X' π : ℕ) : ZMod (q α))
  | Sum.inr _ => ((X' α).val : ZMod (q α))

theorem card_eq_lem_45 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) :
    Fintype.card (Box (e.aux_sym_4055 a q)) = Fintype.card (Box q) := by
  haveI : Fintype h_step_43816 := Fintype.ofInjective (fun j => e (Sum.inr j)) fun j j' h => Sum.inr_injective (e.injective h)
  simp only [Box, Fintype.card_pi, ZMod.card]
  rw [← e.prod_comp (fun α => e.aux_sym_4055 a q α), ← e.prod_comp (fun α => q α), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [aux_sym_4055, Equiv.symm_apply_apply, Fin.prod_univ_two]
  congr 1
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : a ∣ q (e (Sum.inl (π, 1))) := ha.2 π
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  rw [mul_comm a, mul_assoc, Nat.mul_div_cancel' hd]

theorem aux_injective_lem_245 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q)
    (w : ℤ) : Function.Injective (e.ex (q := q) a w) := by
  intro X Y hXY
  have ha0 : 0 < a := ha.1
  have h_step_5671 : ∀ π, e.aux_sym_4055 a q (e.lo π) = q (e.lo π) / a := fun π => by
    simp [aux_sym_4055, lo, Equiv.symm_apply_apply]
  have h_step_36625 : ∀ π, e.aux_sym_4055 a q (e.up π) = a * q (e.up π) := fun π => by
    simp [aux_sym_4055, up, Equiv.symm_apply_apply]
  have aux_sym_8976 : ∀ (Z : Box (e.aux_sym_4055 a q)) (π : Pl), e.auxDef_2378 a Z π < q (e.lo π) := fun Z π => by
    have h1 : (Z (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (h_step_5671 π)
    have h2 : (Z (e.up π)).val % a < a := Nat.mod_lt _ ha0
    have h3 : a * ((Z (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a h1
    have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    simp only [auxDef_2378]
    nlinarith
  have hL : ∀ π, e.auxDef_2378 a X π = e.auxDef_2378 a Y π := fun π => by
    have h := congrFun hXY (e.lo π)
    have hs : e.symm (e.lo π) = Sum.inl (π, 1) := e.symm_apply_apply _
    simp only [ex, hs, show (1 : Fin 2) ≠ 0 from by decide, if_false] at h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (aux_sym_8976 X π), ZMod.val_cast_of_lt (aux_sym_8976 Y π)] at h'
  have h_step_15150 : ∀ π, (X (e.lo π)).val = (Y (e.lo π)).val ∧ (X (e.up π)).val % a = (Y (e.up π)).val % a :=
    fun π => by
      have h := hL π
      simp only [auxDef_2378] at h
      have hx : (X (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hy : (Y (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have e1 : (a * (X (e.lo π)).val + (X (e.up π)).val % a) / a = (X (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hx, add_zero]
      have e2 : (a * (Y (e.lo π)).val + (Y (e.up π)).val % a) / a = (Y (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hy, add_zero]
      have aux_sym_7858 : (X (e.lo π)).val = (Y (e.lo π)).val := by rw [← e1, ← e2, h]
      refine ⟨aux_sym_7858, ?_⟩
      rw [aux_sym_7858] at h
      omega
  have hU : ∀ π, (X (e.up π)).val = (Y (e.up π)).val := fun π => by
    have h := congrFun hXY (e.up π)
    have hs : e.symm (e.up π) = Sum.inl (π, 0) := e.symm_apply_apply _
    simp only [ex, hs, if_true] at h
    have h_step_45958 := hL π
    obtain ⟨hlo, aux_sym_3024⟩ := h_step_15150 π
    simp only [auxDef_11200, h_step_45958, hlo, Int.cast_sub] at h
    have h2 : (((X (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) = (((Y (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) := by
      have h3 := sub_left_injective (sub_left_injective h)
      exact_mod_cast h3
    have h_step_21517 : (X (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_step_36625 π))
    have h_step_24107 : (Y (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_step_36625 π))
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt h_step_21517, ZMod.val_cast_of_lt h_step_24107] at h4
    rw [← Nat.div_add_mod (X (e.up π)).val a, ← Nat.div_add_mod (Y (e.up π)).val a, h4, aux_sym_3024]
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact ZMod.val_injective _ (hU π)
    · exact ZMod.val_injective _ (h_step_15150 π).1
  · have h := congrFun hXY (e (Sum.inr j))
    simp only [ex, Equiv.symm_apply_apply] at h
    have hq : e.aux_sym_4055 a q (e (Sum.inr j)) = q (e (Sum.inr j)) := by simp [aux_sym_4055, Equiv.symm_apply_apply]
    have hx : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have hy : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have h4 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at h4
    exact ZMod.val_injective _ h4

theorem aux_lem_5235 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (w : ℤ) :
    AuxNs234 (e.ex (q := q) a w) := by
  have hb : Function.Bijective (e.ex (q := q) a w) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.aux_injective_lem_245 ha w, e.card_eq_lem_45 ha⟩
  exact aux_sym_4249.aux_sym_1256.aux_lem_18682 (Equiv.ofBijective _ hb)

def auxDef_13210 (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) : ℤ :=
  ((a : ℤ) * (((e.ex a w X' (e.up π)).val : ℤ) + w * ((e.ex a w X' (e.lo π)).val : ℤ)) +
      ((e.ex a w X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ)) / ((a : ℤ) * q (e.up π))

def aux_sym_9978 (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) : Pl → Fin 3 := fun π =>
  if e.auxDef_13210 a w X' π = 0 then 0 else if e.auxDef_13210 a w X' π = 1 then 1 else 2

def auxDef_439 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.auxDef_6190 α then 0 else X α

def aux_sym_1769 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.auxDef_6190 α then X α else 0

def auxDef_15 [∀ α, NeZero (q α)] (v : ℤ) (y : AuxStruct302 w (Box q)) : AuxStruct302 w (Box q) :=
  nnreal_aux 1 (e.aux_sym_6877 v) (aux_sym_254 (e.aux_sym_4519 v) (e.aux_lem_9120 v) y)

def nnrealDef_8 [∀ α, NeZero (q α)] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) (t : ℝ≥0)
    (R : ℕ) {a : ℕ} (ha : e.AuxNs1035 a q) [∀ α, NeZero (e.aux_sym_4055 a q α)] (y : AuxStruct302 w (Box q)) :
    AuxStruct302 w (Box (e.aux_sym_4055 a q)) :=
  aux_sym_314 1 e.auxDef_439 e.aux_sym_1769
    (nnreal_aux 1 (e.aux_sym_9978 a wi)
      (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi)
        (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.auxDef_15 (ν v) y)))

def aux_decl_26 (h η lam : ℝ) (k : ℤ) : ℝ≥0 := Real.toNNReal (h * Real.exp ((k + 1) * η) / lam)

def nnrealDef_46 (P : σ → aux_sym_2427) (f : σ → ℤ → ℕ) (φ : ℤ → ℝ≥0) : σ → aux_sym_2427 := fun α j k =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        (if i = 0 then P α j k - φ k else P α j k + φ k)
      else P α j k
  | Sum.inr _ => P α j k

end aux_sym_6449

end aux_sym_10207.aux_sym_5838
