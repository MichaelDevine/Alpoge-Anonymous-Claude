module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleIff

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]

section Construction

variable {A : Subring L} (ρ : A →+* aux_sym_1288)

def subringDef_4 : Subring L where
  carrier := {f | ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, aux_sym_8786⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : f * g * ((b * c : A) : L) = (f * b) * (g * c) := by push_cast; ring
    rw [e]
    exact mul_mem hfb aux_sym_8786
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, aux_sym_8786⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : (f + g) * ((b * c : A) : L) = (f * b) * c + (g * c) * b := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem hfb c.2) (mul_mem aux_sym_8786 b.2)
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨b, hb, hfb⟩
    exact ⟨b, hb, by rw [neg_mul]; exact neg_mem hfb⟩

theorem aux_iff_lem_1356 {f : L} : f ∈ subringDef_4 ρ ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A :=
  Iff.rfl

def auxDef_7983 (f : subringDef_4 ρ) : aux_sym_1288 :=
  ρ ⟨f * (aux_iff_lem_1356 ρ |>.1 f.2).choose, (aux_iff_lem_1356 ρ |>.1 f.2).choose_spec.2⟩ /
    ρ (aux_iff_lem_1356 ρ |>.1 f.2).choose

theorem aux_eq_lem_15424 (f : subringDef_4 ρ) (b : A) (hb : ρ b ≠ 0) (h : (f : L) * b ∈ A) :
    auxDef_7983 ρ f = ρ ⟨f * b, h⟩ / ρ b := by
  obtain ⟨hb₀, h₀⟩ := (aux_iff_lem_1356 ρ |>.1 f.2).choose_spec
  set b₀ := (aux_iff_lem_1356 ρ |>.1 f.2).choose
  have e : (⟨f * b₀, h₀⟩ : A) * b = ⟨f * b, h⟩ * b₀ := Subtype.ext (by push_cast; ring)
  have e' := congrArg ρ e
  rw [map_mul, map_mul] at e'
  rw [auxDef_7983, div_eq_div_iff hb₀ hb, e']

def ringHomDef_163 : subringDef_4 ρ →+* aux_sym_1288 where
  toFun := auxDef_7983 ρ
  map_one' := by
    rw [aux_eq_lem_15424 ρ 1 1 (by simp) (by simp)]
    have e : (⟨((1 : subringDef_4 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 1 := Subtype.ext (by simp)
    rw [e, map_one, div_one]
  map_mul' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (aux_iff_lem_1356 ρ).1 f.2
    obtain ⟨c, hc, aux_sym_8786⟩ := (aux_iff_lem_1356 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f * g : subringDef_4 ρ) : L) * ((b * c : A) : L) = (f * b) * (g * c) := by
      push_cast; ring
    have hm : ((f * g : subringDef_4 ρ) : L) * ((b * c : A) : L) ∈ A := e ▸ mul_mem hfb aux_sym_8786
    rw [aux_eq_lem_15424 ρ _ _ hbc hm, aux_eq_lem_15424 ρ f b hb hfb, aux_eq_lem_15424 ρ g c hc aux_sym_8786,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * ⟨_, aux_sym_8786⟩ from Subtype.ext e, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [aux_eq_lem_15424 ρ 0 1 (by simp) (by simp)]
    have e : (⟨((0 : subringDef_4 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 0 := Subtype.ext (by simp)
    rw [e, map_zero, zero_div]
  map_add' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (aux_iff_lem_1356 ρ).1 f.2
    obtain ⟨c, hc, aux_sym_8786⟩ := (aux_iff_lem_1356 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f + g : subringDef_4 ρ) : L) * ((b * c : A) : L) = (f * b) * c + b * (g * c) := by
      push_cast; ring
    have hm : ((f + g : subringDef_4 ρ) : L) * ((b * c : A) : L) ∈ A :=
      e ▸ add_mem (mul_mem hfb c.2) (mul_mem b.2 aux_sym_8786)
    rw [aux_eq_lem_15424 ρ _ _ hbc hm, aux_eq_lem_15424 ρ f b hb hfb, aux_eq_lem_15424 ρ g c hc aux_sym_8786,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * c + b * ⟨_, aux_sym_8786⟩ from Subtype.ext e, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hb hc]

end Construction

theorem eq_of_ring_hom_alg_hom_lem_11 (V : ValuationSubring k) (r : V →+* aux_sym_1352) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) (A : Subring L) (ρ : A →+* aux_sym_1288)
    (h_step_17920 : ∀ a : V, algebraMap k L a ∈ A) (hρ : ∀ a : V, ρ ⟨algebraMap k L a, h_step_17920 a⟩ = algebraMap aux_sym_1352 aux_sym_1288 (r a))
    (hL : ∀ f : L, f ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ f = algebraMap k L c * a / b)
    (h_step_47151 : ∀ g : aux_sym_1288, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b) :
    ∃ R : AuxNs353 k L aux_sym_1352 aux_sym_1288, R.algHomComapDef_15 = V ∧ (∀ a : V, R.auxDef_8635 a = r a) ∧
      ∀ a : A, (a : L) ∈ R.W ∧ R.aux_sym_269 a = ρ a := by
  classical
  have aux_sym_4572 : ∀ {b : A}, ρ b ≠ 0 → (b : L) ≠ 0 := fun {b} hb h => hb (by
    rw [show b = 0 from Subtype.ext h, map_zero])
  let W : ValuationSubring L :=
    { toSubring := subringDef_4 ρ
      mem_or_inv_mem' := by
        intro f
        by_cases hf : f = 0
        · left
          rw [hf]
          exact (subringDef_4 ρ).zero_mem
        obtain ⟨c, a, b, ha, hb, rfl⟩ := hL f hf
        have hc0 : c ≠ 0 := by rintro rfl; simp at hf
        rcases V.mem_or_inv_mem c with hc | hc
        · left
          refine ⟨b, hb, ?_⟩
          have e : algebraMap k L c * a / b * b = algebraMap k L ((⟨c, hc⟩ : V) : k) * a := by
            rw [div_mul_cancel₀ _ (aux_sym_4572 hb)]
          rw [e]
          exact mul_mem (h_step_17920 _) a.2
        · right
          refine ⟨a, ha, ?_⟩
          have e : (algebraMap k L c * a / b)⁻¹ * a = algebraMap k L ((⟨c⁻¹, hc⟩ : V) : k) * b := by
            have := aux_sym_4572 ha
            have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
            simp only [map_inv₀]
            field_simp
          rw [e]
          exact mul_mem (h_step_17920 _) b.2 }
  have h_step_29719 : ∀ {f : L}, f ∈ W ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A := Iff.rfl
  have h_step_15942 : W.comap (algebraMap k L) = V := by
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
      have e : b = (⟨algebraMap k L ((⟨c⁻¹, hci⟩ : V) : k), h_step_17920 _⟩ : A) * ⟨_, hcb⟩ := Subtype.ext (by
        have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
        simp only [Subring.coe_mul, map_inv₀]
        field_simp)
      rw [e, map_mul, hρ, hr0, map_zero, zero_mul]
    · intro hc
      exact ⟨1, by simp, by simpa using h_step_17920 ⟨c, hc⟩⟩
  have h_step_48157 : ∀ (a : A) (h : (a : L) ∈ W), ringHomDef_163 ρ ⟨a, h⟩ = ρ a := by
    intro a h
    change auxDef_7983 ρ ⟨a, h⟩ = ρ a
    rw [aux_eq_lem_15424 ρ _ 1 (by simp) (by simp), map_one, div_one]
    congr 1
    exact Subtype.ext (by simp)
  let R : AuxNs353 k L aux_sym_1352 aux_sym_1288 :=
    { W := W
      aux_sym_5004 := ringHomDef_163 ρ
      aux_sym_10811 := r.comp (ValuationSubring.inclusion _ _ h_step_15942.le)
      aux_sym_1472 := by
        intro g
        obtain ⟨a, b, hb, rfl⟩ := h_step_47151 g
        have hm : (a : L) / b * b ∈ A := by rw [div_mul_cancel₀ _ (aux_sym_4572 hb)]; exact a.2
        refine ⟨⟨(a : L) / b, b, hb, hm⟩, ?_⟩
        change auxDef_7983 ρ ⟨(a : L) / b, b, hb, hm⟩ = _
        rw [aux_eq_lem_15424 ρ _ b hb hm]
        congr 2
        exact Subtype.ext (div_mul_cancel₀ _ (aux_sym_4572 hb))
      fld_311 := by
        intro f
        rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro h hu
          exact (hu.map (ringHomDef_163 ρ)).ne_zero h
        · intro hu
          by_contra h
          obtain ⟨b, hb, hfb⟩ := (h_step_29719).1 f.2
          change auxDef_7983 ρ f ≠ 0 at h
          rw [aux_eq_lem_15424 ρ f b hb hfb] at h
          have ha : ρ ⟨_, hfb⟩ ≠ 0 := fun h' => h (by rw [h', zero_div])
          have aux_sym_706 : (f : L) ≠ 0 := fun h' => ha (by
            rw [show (⟨_, hfb⟩ : A) = 0 from Subtype.ext (by simp [h']), map_zero])
          have hinv : (f : L)⁻¹ ∈ W := ⟨⟨_, hfb⟩, ha, by
            rw [show (f : L)⁻¹ * (((⟨_, hfb⟩ : A)) : L) = b by
              simp only; rw [← mul_assoc, inv_mul_cancel₀ aux_sym_706, one_mul]]
            exact b.2⟩
          exact hu (isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ aux_sym_706)⟩)
      fld_1440 := by
        intro y
        obtain ⟨x, rfl⟩ := hr y
        exact ⟨⟨x, h_step_15942.ge x.2⟩, rfl⟩
      alg_hom_comap_fld := by
        intro a
        change ringHomDef_163 ρ ⟨_, _⟩ = algebraMap aux_sym_1352 aux_sym_1288 (r ⟨a, _⟩)
        rw [← hρ ⟨a, h_step_15942.le a.2⟩]
        exact h_step_48157 ⟨_, h_step_17920 ⟨a, h_step_15942.le a.2⟩⟩ _ }
  refine ⟨R, h_step_15942, fun a => ?_, fun a => ?_⟩
  · have h : (a : k) ∈ R.algHomComapDef_15 := h_step_15942.ge a.2
    exact AuxNs353.aux_eq_lem_3715 (R := R) ⟨(a : k), h⟩
  · have h : (a : L) ∈ R.W := ⟨1, by simp, by simp⟩
    refine ⟨h, ?_⟩
    rw [show (a : L) = ((⟨a, h⟩ : R.W) : L) from rfl, AuxNs353.aux_eq_lem_8651]
    exact h_step_48157 a h

end aux_sym_5167.aux_sym_3096
