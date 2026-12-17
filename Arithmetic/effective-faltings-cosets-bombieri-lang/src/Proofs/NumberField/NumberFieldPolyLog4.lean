module
public import Proofs.NumberField.NumberFieldPolyCoeff2

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

private lemma of_number_field_poly_lem_12 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (h : C ≤ C')
    (H : numberFieldDef_225 F f ε C) : numberFieldDef_225 F f ε C' :=
  fun x hx => (H x hx).trans (by linarith)

private lemma of_number_field_lem_21 {F : Type} [Field F] [NumberField F] {δ K : ℝ} (hδ : 0 < δ)
    (H : ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * finrankIdealLogDef_6 y + K) : numberFieldDef_147 F δ (K / (1 + δ)) := by
  intro y hy0 hy1
  have h1 : (1 + δ) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ K h1]
  exact H y hy0 hy1

private lemma log_le_lem_384 (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma aux_lt_lem_1344 (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

def auxDef_13606 (D C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := A d (D e H n) + C e H n

def auxDef_9369 (D C : ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := C' d (D e H n) + C e H n

def auxDef_11952 (D C : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ) (e H n : ℕ) : ℕ := K (D e H n) + C e H n

theorem aux_lem_20487 {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hM : numberFieldPolyCoeffDef_7 D C)
    (hA : ∀ d m : ℕ, aux_sym_6738 d (1 / ((m : ℝ) + 1)) (A d m)) : polyCoeffDef_18 (auxDef_13606 D C A) := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_52427
  have hδ : 0 < δ := aux_lt_lem_1344 m
  set L := log |(discr F : ℝ)|
  have hL : 0 ≤ L := log_le_lem_384 F
  have habc : numberFieldDef_147 F δ ((A d m : ℝ) * (1 + L) / (1 + δ)) := of_number_field_lem_21 hδ (hA d m F hd)
  refine of_number_field_poly_lem_12 ?_ (hM f hf H n hH F _ habc)
  have h1 : (A d m : ℝ) * (1 + L) / (1 + δ) ≤ (A d m : ℝ) * (1 + L) :=
    div_le_self (by positivity) (by linarith)
  have h2 : (C f.natDegree H n : ℝ) ≤ (C f.natDegree H n : ℝ) * (1 + L) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [auxDef_13606, Nat.cast_add]
  nlinarith

theorem aux_lem_19687 {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ} (hM : numberFieldPolyCoeffDef_7 D C)
    (hC : ∀ d m : ℕ, SharpInequalityAtInternal d (1 / ((m : ℝ) + 1)) (C' d m)) : polyCoeffDef_19 (auxDef_9369 D C C') := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_52427
  have hδ : 0 < δ := aux_lt_lem_1344 m
  set L := log |(discr F : ℝ)|
  have habc : numberFieldDef_147 F δ (L / d + (C' d m : ℝ) / (1 + δ)) := by
    intro y hy0 hy1
    have h1 : (1 + δ) ≠ 0 := by positivity
    have := hC d m F hd y hy0 hy1
    rw [← add_assoc, mul_add (1 + δ) _ ((C' d m : ℝ) / (1 + δ)), mul_div_cancel₀ _ h1]
    linarith
  refine of_number_field_poly_lem_12 ?_ (hM f hf H n hH F _ habc)
  have h1 : (C' d m : ℝ) / (1 + δ) ≤ (C' d m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [auxDef_9369, Nat.cast_add]
  linarith

theorem of_number_field_lem_84 {D C : ℕ → ℕ → ℕ → ℕ} (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ}
    (hM : numberFieldPolyCoeffDef_7 D C) (hK : auxDef_289 F K) : numberFieldPolyCoeffDef F (auxDef_11952 D C K) := by
  intro f hf H n hH
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_52427
  have hδ : 0 < δ := aux_lt_lem_1344 m
  have habc : numberFieldDef_147 F δ ((K m : ℝ) / (1 + δ)) := of_number_field_lem_21 hδ (hK m)
  refine of_number_field_poly_lem_12 ?_ (hM f hf H n hH F _ habc)
  have h1 : (K m : ℝ) / (1 + δ) ≤ (K m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [auxDef_11952, Nat.cast_add]
  linarith

private lemma computable_lem_92 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ) := by
  have h3 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  exact Computable.fst.pair (h2.pair h3)

theorem computable_lem_467 {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_13606 D C A p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computable_lem_92
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computable_lem_92
  have hA' : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hA.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hA' hC''

theorem computable_lem_223 {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hC' : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_9369 D C C' p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computable_lem_92
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computable_lem_92
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => C' p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hC'.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hS hC''

theorem computable_lem_323 {D C : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_11952 D C K p.1 p.2.1 p.2.2 := by
  exact (Primrec.nat_add.to_comp).comp (hK.comp hD) hC

end AuxNs3019
