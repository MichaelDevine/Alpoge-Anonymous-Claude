module

public import Proofs.Measure.MeasureZmodPrime46
import Proofs.LinearMap.LinearMapZmodPrimeEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
open Classical in
def aux_sym_9676 (a : ℕ) (u : aux_sym_7019 p m) (D : ℕ) (t : aux_sym_7932 p) : AuxNs723 (Ω.Sub Unit) :=
  if h : t = 0 then 1 else auxDef_4375 ((X.aux_sym_1545 a).tor p D (Units.mk0 t h))⁻¹ * X.a (aux_sym_6009 a u) *
    auxDef_4375 ((X.aux_sym_1545 a).tor p D (Units.mk0 t h))
theorem aux_sym_10530 (a : ℕ) (u : aux_sym_7019 p m) (D : ℕ) : X.aux_sym_9676 a u D 0 = 1 := dite_eq_left rfl
private theorem aux_lem_11474 (a : ℕ) (u : aux_sym_7019 p m) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    X.aux_sym_9676 a u D t = auxDef_4375 ((X.aux_sym_1545 a).tor p D t)⁻¹ * X.a (aux_sym_6009 a u) * auxDef_4375 ((X.aux_sym_1545 a).tor p D t) := by
  rw [aux_sym_9676, dite_eq_right t.ne_zero, Units.mk0_val]
theorem aux_eq_lem_1235 (a D : ℕ) (t : aux_sym_7932 p) : X.aux_sym_9676 a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.aux_sym_10530 a 0 D
  · rw [aux_lem_11474, aux_eq_lem_4014, map_one, mul_one, map_inv, inv_mul_cancel]
theorem aux_eq_lem_3737 (a : ℕ) (u u' : aux_sym_7019 p m) (D : ℕ) (t : aux_sym_7932 p) :
    X.aux_sym_9676 a (u + u') D t = X.aux_sym_9676 a u D t * X.aux_sym_9676 a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [aux_sym_10530, mul_one]
  · simp only [aux_lem_11474, aux_eq_lem_789, map_mul, map_inv auxDef_4375]
    group
theorem aux_lem_9033 (a : ℕ) (u : aux_sym_7019 p m) (D : ℕ) (r : (aux_sym_7932 p)ˣ) (t : aux_sym_7932 p) :
    auxDef_4375 ((X.aux_sym_1545 a).tor p D r)⁻¹ * X.aux_sym_9676 a u D t * auxDef_4375 ((X.aux_sym_1545 a).tor p D r) = X.aux_sym_9676 a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, aux_sym_10530, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [aux_lem_11474, map_mul, map_inv auxDef_4375]
    group
private theorem aux_eq_lem_1261 (a : ℕ) (u : aux_sym_7019 p m) (D : ℕ) (t : (aux_sym_7932 p)ˣ) {N : aux_sym_10453 p m} (h : AuxNs3625 N)
    (hN : AuxNs5223 (Finsupp.single a 1) N) :
    X.aux_sym_9676 a u D t • X.ζ N = auxDef_4375 ((X.aux_sym_1545 a).tor p D t)⁻¹ • X.ζ (aux_sym_192 (aux_sym_6009 a u) N) := by
  rw [aux_lem_11474, mul_smul, mul_smul, AuxNs2871.aux_eq_lem_352 (n := X.aux_sym_1545 a) (X.aux_lem_28082 h hN), X.aux_eq_lem_3935 _ h]
theorem aux_eq_lem_10232 (a : ℕ) (u : aux_sym_7019 p m) (D : ℕ) (t : aux_sym_7932 p) {N : aux_sym_10453 p m} (h : AuxNs3625 N) (hN : N ≤ hyp 1 a) :
    X.aux_sym_9676 a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [aux_sym_10530, one_smul]
  · rw [X.aux_eq_lem_1261 a u D t h (AuxNs2871.finsupp_lem_43 hN), AuxNs2871.aux_eq_lem_9323 u hN]
    exact AuxNs2871.aux_eq_lem_3495 (X.aux_lem_28082 h (AuxNs2871.finsupp_lem_43 hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem aux_eq_lem_9411 (D : ℕ) (t : (aux_sym_7932 p)ˣ) : X.aux_sym_9676 a (aux_sym_253 b) D t • X.ζ (aux_sym_4184 i a b 0) = X.auxDef_12523 i a b 1 D t ∧
    (X.aux_sym_9676 a (aux_sym_253 b) D t)⁻¹ • X.ζ (aux_sym_4184 i a b 0) = X.auxDef_12523 i a b (-1) D t := by
  have key : ∀ q, X.aux_sym_9676 a (q • aux_sym_253 b) D t • X.ζ (aux_sym_4184 i a b 0) = X.auxDef_12523 i a b q D t := fun q => by
    rw [X.aux_eq_lem_1261 _ _ _ _ (.inl (AuxNs2871.of_zmod_lem_187 _ _ _ _)) (AuxNs2871.zmod_lem_41 _), AuxNs2871.eq_of_zmod_lem_122 h, zero_add, auxDef_12523]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← aux_eq_lem_3737, add_neg_cancel, aux_eq_lem_1235]
private theorem eq_of_zmod_lem_45 (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (aux_sym_7932 p)ˣ) :
    X.auxDef_12523 i a b s D (t * r) = auxDef_4375 ((X.aux_sym_1545 a).tor p D r)⁻¹ • X.auxDef_12523 i a b s D t := by
  simp only [auxDef_12523, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem finsupp_lem_37 {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.AuxNs4544 (Finsupp.single a 1) (aux_sym_4184 i a b s) := AuxNs2871.finsupp_lem_37 X h hs
theorem aux_lem_17295 : X.auxDef_1318 i a b := AuxNs2871.aux_lem_17295 X hi h
private theorem aux_lem_4404 (s t r : ι → (aux_sym_7932 p)ˣ) (hr : ∀ x, (s x : aux_sym_7932 p) + t x = r x) :
    AuxNs2139 p (fun D x => ((X.aux_sym_9676 a (aux_sym_253 b) D (t x))⁻¹ * X.aux_sym_9676 a (aux_sym_253 b) D (r x) * (X.aux_sym_9676 a (aux_sym_253 b) D (s x))⁻¹) •
      X.ζ (aux_sym_4184 i a b 0)) fun _ _ => X.ζ (aux_sym_4184 i a b 0) := by
  have one : ∀ x, ((s x / r x : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) + (t x / r x : (aux_sym_7932 p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.aux_lem_17295 hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => auxDef_4375 ((X.aux_sym_1545 a).tor p D (r x))⁻¹).smul fun D x => (X.aux_sym_9676 a (aux_sym_253 b) D (t x))⁻¹
  refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans (base.trans (.aux_lem_439 fun D x => ?_))
  · have e := X.eq_of_zmod_lem_45 (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.aux_eq_lem_9411 h D (s x)).2, e, X.aux_lem_11474 a _ D (r x), mul_smul, mul_smul, map_inv auxDef_4375,
      smul_inv_smul]
  · rw [← eq_of_zmod_lem_45, div_mul_cancel, ← (X.aux_eq_lem_9411 h D (t x)).1, inv_smul_smul]
theorem aux_lem_6154 (s t : ι → aux_sym_7932 p) (hst : ∀ x, s x + t x ≠ 0) :
    AuxNs2139 p (fun D x => ((X.aux_sym_9676 a (aux_sym_253 b) D (t x))⁻¹ * X.aux_sym_9676 a (aux_sym_253 b) D (s x + t x) * (X.aux_sym_9676 a (aux_sym_253 b) D (s x))⁻¹) •
      X.ζ (aux_sym_4184 i a b 0)) fun _ _ => X.ζ (aux_sym_4184 i a b 0) := by
  refine AuxNs2139.aux_lem_31278 (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases aux_sym_5952 : J
  · refine .aux_lem_439 fun D x => ?_
    rcases x.2.mpr aux_sym_5952 with e | e <;> simp [e, aux_sym_10530]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => aux_sym_5952 (x.2.mp e)
    exact X.aux_lem_4404 hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end AuxNs2134

end aux_sym_4249.AuxNs4096
