module
public import Proofs.ArtinGalois.CurveReductionIff396

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]

section Construction

variable {A : Subring L} (ρ : A →+* MatrixLinearNs380)

def artinGaloisDef_106 : Subring L where
  carrier := {f | ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, matrix_linear_mem_lem_2216⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : f * g * ((b * c : A) : L) = (f * b) * (g * c) := by push_cast; ring
    rw [e]
    exact mul_mem hfb matrix_linear_mem_lem_2216
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, matrix_linear_mem_lem_2216⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : (f + g) * ((b * c : A) : L) = (f * b) * c + (g * c) * b := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem hfb c.2) (mul_mem matrix_linear_mem_lem_2216 b.2)
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨b, hb, hfb⟩
    exact ⟨b, hb, by rw [neg_mul]; exact neg_mem hfb⟩

theorem artin_galois_ne_zero_lem_556 {f : L} : f ∈ artinGaloisDef_106 ρ ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A :=
  Iff.rfl

def absDef_340 (f : artinGaloisDef_106 ρ) : MatrixLinearNs380 :=
  ρ ⟨f * (artin_galois_ne_zero_lem_556 ρ |>.1 f.2).choose, (artin_galois_ne_zero_lem_556 ρ |>.1 f.2).choose_spec.2⟩ /
    ρ (artin_galois_ne_zero_lem_556 ρ |>.1 f.2).choose

theorem artin_galois_eq_lem_9806 (f : artinGaloisDef_106 ρ) (b : A) (hb : ρ b ≠ 0) (h : (f : L) * b ∈ A) :
    absDef_340 ρ f = ρ ⟨f * b, h⟩ / ρ b := by
  obtain ⟨hb₀, h₀⟩ := (artin_galois_ne_zero_lem_556 ρ |>.1 f.2).choose_spec
  set b₀ := (artin_galois_ne_zero_lem_556 ρ |>.1 f.2).choose
  have e : (⟨f * b₀, h₀⟩ : A) * b = ⟨f * b, h⟩ * b₀ := Subtype.ext (by push_cast; ring)
  have e' := congrArg ρ e
  rw [map_mul, map_mul] at e'
  rw [absDef_340, div_eq_div_iff hb₀ hb, e']

def artinGaloisDef_1482 : artinGaloisDef_106 ρ →+* MatrixLinearNs380 where
  toFun := absDef_340 ρ
  map_one' := by
    rw [artin_galois_eq_lem_9806 ρ 1 1 (by simp) (by simp)]
    have e : (⟨((1 : artinGaloisDef_106 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 1 := Subtype.ext (by simp)
    rw [e, map_one, div_one]
  map_mul' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (artin_galois_ne_zero_lem_556 ρ).1 f.2
    obtain ⟨c, hc, matrix_linear_mem_lem_2216⟩ := (artin_galois_ne_zero_lem_556 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f * g : artinGaloisDef_106 ρ) : L) * ((b * c : A) : L) = (f * b) * (g * c) := by
      push_cast; ring
    have hm : ((f * g : artinGaloisDef_106 ρ) : L) * ((b * c : A) : L) ∈ A := e ▸ mul_mem hfb matrix_linear_mem_lem_2216
    rw [artin_galois_eq_lem_9806 ρ _ _ hbc hm, artin_galois_eq_lem_9806 ρ f b hb hfb, artin_galois_eq_lem_9806 ρ g c hc matrix_linear_mem_lem_2216,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * ⟨_, matrix_linear_mem_lem_2216⟩ from Subtype.ext e, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [artin_galois_eq_lem_9806 ρ 0 1 (by simp) (by simp)]
    have e : (⟨((0 : artinGaloisDef_106 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 0 := Subtype.ext (by simp)
    rw [e, map_zero, zero_div]
  map_add' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (artin_galois_ne_zero_lem_556 ρ).1 f.2
    obtain ⟨c, hc, matrix_linear_mem_lem_2216⟩ := (artin_galois_ne_zero_lem_556 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f + g : artinGaloisDef_106 ρ) : L) * ((b * c : A) : L) = (f * b) * c + b * (g * c) := by
      push_cast; ring
    have hm : ((f + g : artinGaloisDef_106 ρ) : L) * ((b * c : A) : L) ∈ A :=
      e ▸ add_mem (mul_mem hfb c.2) (mul_mem b.2 matrix_linear_mem_lem_2216)
    rw [artin_galois_eq_lem_9806 ρ _ _ hbc hm, artin_galois_eq_lem_9806 ρ f b hb hfb, artin_galois_eq_lem_9806 ρ g c hc matrix_linear_mem_lem_2216,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * c + b * ⟨_, matrix_linear_mem_lem_2216⟩ from Subtype.ext e, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hb hc]

end Construction

theorem artin_galois_prop_of_surj_val_lem (V : ValuationSubring k) (r : V →+* coreArithmeticDef_352) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) (A : Subring L) (ρ : A →+* MatrixLinearNs380)
    (h_le_hyp_4984 : ∀ a : V, algebraMap k L a ∈ A) (hρ : ∀ a : V, ρ ⟨algebraMap k L a, h_le_hyp_4984 a⟩ = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (r a))
    (hL : ∀ f : L, f ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ f = algebraMap k L c * a / b)
    (h_ne_zero_hyp_1758 : ∀ g : MatrixLinearNs380, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b) :
    ∃ R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380, R.matrixLinearDef_1540 = V ∧ (∀ a : V, R.submoduleDef_212 a = r a) ∧
      ∀ a : A, (a : L) ∈ R.W ∧ R.combinatoricsGraphDef_30 a = ρ a := by
  classical
  have artin_galois_exists_lem_382 : ∀ {b : A}, ρ b ≠ 0 → (b : L) ≠ 0 := fun {b} hb h => hb (by
    rw [show b = 0 from Subtype.ext h, map_zero])
  let W : ValuationSubring L :=
    { toSubring := artinGaloisDef_106 ρ
      mem_or_inv_mem' := by
        intro f
        by_cases hf : f = 0
        · left
          rw [hf]
          exact (artinGaloisDef_106 ρ).zero_mem
        obtain ⟨c, a, b, ha, hb, rfl⟩ := hL f hf
        have hc0 : c ≠ 0 := by rintro rfl; simp at hf
        rcases V.mem_or_inv_mem c with hc | hc
        · left
          refine ⟨b, hb, ?_⟩
          have e : algebraMap k L c * a / b * b = algebraMap k L ((⟨c, hc⟩ : V) : k) * a := by
            rw [div_mul_cancel₀ _ (artin_galois_exists_lem_382 hb)]
          rw [e]
          exact mul_mem (h_le_hyp_4984 _) a.2
        · right
          refine ⟨a, ha, ?_⟩
          have e : (algebraMap k L c * a / b)⁻¹ * a = algebraMap k L ((⟨c⁻¹, hc⟩ : V) : k) * b := by
            have := artin_galois_exists_lem_382 ha
            have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
            simp only [map_inv₀]
            field_simp
          rw [e]
          exact mul_mem (h_le_hyp_4984 _) b.2 }
  have h_mem_hyp_2280 : ∀ {f : L}, f ∈ W ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A := Iff.rfl
  have h_mem_hyp_1310 : W.comap (algebraMap k L) = V := by
    ext c
    rw [ValuationSubring.mem_comap]
    constructor
    · rintro ⟨b, hb, hcb⟩
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem V)
      have hci : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hc
      have hr0 : r ⟨c⁻¹, hci⟩ = 0 := (hr₀ _).2 ((V.valuation.one_lt_val_iff hc0).1
        (lt_of_not_ge (fun h => hc ((V.valuation_le_one_iff c).1 h))))
      apply hb
      have e : b = (⟨algebraMap k L ((⟨c⁻¹, hci⟩ : V) : k), h_le_hyp_4984 _⟩ : A) * ⟨_, hcb⟩ := Subtype.ext (by
        have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
        simp only [Subring.coe_mul, map_inv₀]
        field_simp)
      rw [e, map_mul, hρ, hr0, map_zero, zero_mul]
    · intro hc
      exact ⟨1, by simp, by simpa using h_le_hyp_4984 ⟨c, hc⟩⟩
  have h_step_hyp_54384 : ∀ (a : A) (h : (a : L) ∈ W), artinGaloisDef_1482 ρ ⟨a, h⟩ = ρ a := by
    intro a h
    change absDef_340 ρ ⟨a, h⟩ = ρ a
    rw [artin_galois_eq_lem_9806 ρ _ 1 (by simp) (by simp), map_one, div_one]
    congr 1
    exact Subtype.ext (by simp)
  let R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380 :=
    { W := W
      zmodDef_186 := artinGaloisDef_1482 ρ
      polynomialRingsDef_1218 := r.comp (ValuationSubring.inclusion _ _ h_mem_hyp_1310.le)
      surj_prop_lem_10 := by
        intro g
        obtain ⟨a, b, hb, rfl⟩ := h_ne_zero_hyp_1758 g
        have hm : (a : L) / b * b ∈ A := by rw [div_mul_cancel₀ _ (artin_galois_exists_lem_382 hb)]; exact a.2
        refine ⟨⟨(a : L) / b, b, hb, hm⟩, ?_⟩
        change absDef_340 ρ ⟨(a : L) / b, b, hb, hm⟩ = _
        rw [artin_galois_eq_lem_9806 ρ _ b hb hm]
        congr 2
        exact Subtype.ext (div_mul_cancel₀ _ (artin_galois_exists_lem_382 hb))
      prop_fld_240 := by
        intro f
        rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro h hu
          exact (hu.map (artinGaloisDef_1482 ρ)).ne_zero h
        · intro hu
          by_contra h
          obtain ⟨b, hb, hfb⟩ := (h_mem_hyp_2280).1 f.2
          change absDef_340 ρ f ≠ 0 at h
          rw [artin_galois_eq_lem_9806 ρ f b hb hfb] at h
          have ha : ρ ⟨_, hfb⟩ ≠ 0 := fun h' => h (by rw [h', zero_div])
          have core_arithmetic_eq_zero_lem_46 : (f : L) ≠ 0 := fun h' => ha (by
            rw [show (⟨_, hfb⟩ : A) = 0 from Subtype.ext (by simp [h']), map_zero])
          have hinv : (f : L)⁻¹ ∈ W := ⟨⟨_, hfb⟩, ha, by
            rw [show (f : L)⁻¹ * (((⟨_, hfb⟩ : A)) : L) = b by
              simp only; rw [← mul_assoc, inv_mul_cancel₀ core_arithmetic_eq_zero_lem_46, one_mul]]
            exact b.2⟩
          exact hu (isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46)⟩)
      surj_fld_6 := by
        intro y
        obtain ⟨x, rfl⟩ := hr y
        exact ⟨⟨x, h_mem_hyp_1310.ge x.2⟩, rfl⟩
      prop_fld_214 := by
        intro a
        change artinGaloisDef_1482 ρ ⟨_, _⟩ = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (r ⟨a, _⟩)
        rw [← hρ ⟨a, h_mem_hyp_1310.le a.2⟩]
        exact h_step_hyp_54384 ⟨_, h_le_hyp_4984 ⟨a, h_mem_hyp_1310.le a.2⟩⟩ _ }
  refine ⟨R, h_mem_hyp_1310, fun a => ?_, fun a => ?_⟩
  · have h : (a : k) ∈ R.matrixLinearDef_1540 := h_mem_hyp_1310.ge a.2
    exact MatrixLinearNs112.artin_galois_eq_zero_lem_194 (R := R) ⟨(a : k), h⟩
  · have h : (a : L) ∈ R.W := ⟨1, by simp, by simp⟩
    refine ⟨h, ?_⟩
    rw [show (a : L) = ((⟨a, h⟩ : R.W) : L) from rfl, MatrixLinearNs112.artin_galois_eq_zero_lem_502]
    exact h_step_hyp_54384 a h

end Arithmetic2.CurveReduction
