module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open scoped NNReal

namespace IntermediateFieldValuationNs37

section Push

variable {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0)

open Classical in
def complexNnrealDef_3 (y : ℂ) : ℝ≥0 := if h : ∃ a, ι a = y then w h.choose else 0

theorem aux_eq_lem_5351 (a : F) : complexNnrealDef_3 ι w (ι a) = w a := by
  unfold complexNnrealDef_3
  split_ifs with h
  · rw [ι.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

end Push

variable {E : Type} [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0)

structure AuxNs3115 where
  K : Subfield ℂ
  f : ℂ → ℝ≥0
  fld_427 : ∀ x, j x ∈ K
  fld_32 : ∀ x, f (j x) = u x
  aux_sym_6420 : f 0 = 0
  aux_sym_6124 : f 1 = 1
  aux_sym_2407 : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y
  aux_sym_7784 : ∀ x ∈ K, ∀ y ∈ K, f (x + y) ≤ max (f x) (f y)

namespace AuxNs3115

variable {j u}

instance : Preorder (AuxNs3115 j u) where
  le a b := a.K ≤ b.K ∧ ∀ x ∈ a.K, a.f x = b.f x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩

def valuationDef (a : AuxNs3115 j u) : Valuation a.K ℝ≥0 where
  toFun x := a.f x
  map_zero' := a.aux_sym_6420
  map_one' := a.aux_sym_6124
  map_mul' x y := a.aux_sym_2407 x x.2 y y.2
  map_add_le_max' x y := a.aux_sym_7784 x x.2 y y.2

theorem aux_eq_lem_119 (a : AuxNs3115 j u) (x : a.K) : a.valuationDef x = a.f x := rfl

variable (j u) in
def valuationRingHomComplexDef_2 {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0) (hj : ∀ x, ∃ a, ι a = j x)
    (hw : ∀ a x, ι a = j x → w a = u x) : AuxNs3115 j u where
  K := ι.fieldRange
  f := complexNnrealDef_3 ι w
  fld_427 x := ι.mem_fieldRange.mpr (hj x)
  fld_32 x := by
    obtain ⟨a, ha⟩ := hj x
    rw [← ha, aux_eq_lem_5351]
    exact hw a x ha
  aux_sym_6420 := by rw [← map_zero ι, aux_eq_lem_5351, map_zero]
  aux_sym_6124 := by rw [← map_one ι, aux_eq_lem_5351, map_one]
  aux_sym_2407 x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_mul, aux_eq_lem_5351, aux_eq_lem_5351, aux_eq_lem_5351, map_mul]
  aux_sym_7784 x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_add, aux_eq_lem_5351, aux_eq_lem_5351, aux_eq_lem_5351]
    exact w.map_add a b

section Chain

variable (c : Set (AuxNs3115 j u)) (hc : IsChain (· ≤ ·) c) (aux_sym_8036 : c.Nonempty)

open Classical in
def complexNnrealDef_2 (y : ℂ) : ℝ≥0 := if h : ∃ a ∈ c, y ∈ a.K then h.choose.f y else 0

include hc

theorem eq_of_complex_lem_568 {a : AuxNs3115 j u} (ha : a ∈ c) {y : ℂ} (hy : y ∈ a.K) : complexNnrealDef_2 c y = a.f y := by
  unfold complexNnrealDef_2
  split_ifs with h
  swap
  · exact absurd ⟨a, ha, hy⟩ h
  obtain ⟨hb, hyb⟩ := h.choose_spec
  rcases hc.total hb ha with hba | hab
  · exact hba.2 y hyb
  · exact (hab.2 y hy).symm

theorem mem_of_complex_lem_137 {a b : AuxNs3115 j u} (ha : a ∈ c) (hb : b ∈ c) {x y : ℂ} (hx : x ∈ a.K)
    (hy : y ∈ b.K) : ∃ d ∈ c, x ∈ d.K ∧ y ∈ d.K := by
  rcases hc.total ha hb with hab | hba
  · exact ⟨b, hb, hab.1 hx, hy⟩
  · exact ⟨a, ha, hx, hba.1 hy⟩

include aux_sym_8036

theorem i_sup_iff_of_complex_lem {y : ℂ} : y ∈ ⨆ a : c, a.1.K ↔ ∃ a ∈ c, y ∈ a.K := by
  have := aux_sym_8036.to_subtype
  rw [Subfield.mem_iSup_of_directed]
  · exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · intro a b
    rcases hc.total a.2 b.2 with hab | hba
    · exact ⟨b, hab.1, le_rfl⟩
    · exact ⟨a, le_rfl, hba.1⟩

def iSupDef_3 : AuxNs3115 j u where
  K := ⨆ a : c, a.1.K
  f := complexNnrealDef_2 c
  fld_427 x := by
    obtain ⟨a, ha⟩ := aux_sym_8036
    exact (i_sup_iff_of_complex_lem c hc ⟨a, ha⟩).mpr ⟨a, ha, a.fld_427 x⟩
  fld_32 x := by
    obtain ⟨a, ha⟩ := aux_sym_8036
    rw [eq_of_complex_lem_568 c hc ha (a.fld_427 x), a.fld_32]
  aux_sym_6420 := by
    obtain ⟨a, ha⟩ := aux_sym_8036
    rw [eq_of_complex_lem_568 c hc ha a.K.zero_mem, a.aux_sym_6420]
  aux_sym_6124 := by
    obtain ⟨a, ha⟩ := aux_sym_8036
    rw [eq_of_complex_lem_568 c hc ha a.K.one_mem, a.aux_sym_6124]
  aux_sym_2407 x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (i_sup_iff_of_complex_lem c hc aux_sym_8036).mp hx
    obtain ⟨b, hb, hyb⟩ := (i_sup_iff_of_complex_lem c hc aux_sym_8036).mp hy
    obtain ⟨d, hd, hxd, h_step_33282⟩ := mem_of_complex_lem_137 c hc ha hb hxa hyb
    rw [eq_of_complex_lem_568 c hc hd (d.K.mul_mem hxd h_step_33282), eq_of_complex_lem_568 c hc hd hxd, eq_of_complex_lem_568 c hc hd h_step_33282]
    exact d.aux_sym_2407 x hxd y h_step_33282
  aux_sym_7784 x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (i_sup_iff_of_complex_lem c hc aux_sym_8036).mp hx
    obtain ⟨b, hb, hyb⟩ := (i_sup_iff_of_complex_lem c hc aux_sym_8036).mp hy
    obtain ⟨d, hd, hxd, h_step_33282⟩ := mem_of_complex_lem_137 c hc ha hb hxa hyb
    rw [eq_of_complex_lem_568 c hc hd (d.K.add_mem hxd h_step_33282), eq_of_complex_lem_568 c hc hd hxd, eq_of_complex_lem_568 c hc hd h_step_33282]
    exact d.aux_sym_7784 x hxd y h_step_33282

theorem aux_le_lem_8145 {a : AuxNs3115 j u} (ha : a ∈ c) : a ≤ iSupDef_3 c hc aux_sym_8036 :=
  ⟨fun _ hy => (i_sup_iff_of_complex_lem c hc aux_sym_8036).mpr ⟨a, ha, hy⟩, fun _ hy => (eq_of_complex_lem_568 c hc ha hy).symm⟩

end Chain

theorem intermediate_field_valuation_eq_of_complex_lem (k : AuxStruct341) (a : AuxNs3115 j u) (z : ℂ) :
    ∃ w : Valuation (IntermediateField.adjoin a.K {z}) ℝ≥0,
      ∀ x, w (algebraMap a.K (IntermediateField.adjoin a.K {z}) x) = a.valuationDef x := by
  by_cases hz : IsAlgebraic a.K z
  · have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    exact k.aux_sym_7665 _ _ a.valuationDef
  · let t : IntermediateField.adjoin a.K {z} := ⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩
    have hind : AlgebraicIndependent a.K fun _ : Fin 1 => t :=
      algebraicIndependent_unique_type_iff.mpr fun h => hz (h.algHom (IntermediateField.adjoin a.K {z}).val)
    have htop : IntermediateField.adjoin a.K (Set.range fun _ : Fin 1 => t) = ⊤ := by
      rw [Set.range_const]
      exact (IntermediateField.lift_inj _ _).mp
        (by rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top])
    obtain ⟨w, hw⟩ := k.aux_sym_7485 _ _ 1 _ a.valuationDef hind htop
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · classical
      have := hw (MvPolynomial.C x)
      rw [MvPolynomial.aeval_C, MvPolynomial.support_C] at this
      simpa [hx] using this

theorem le_of_complex_lem_112 (k : AuxStruct341) (a : AuxNs3115 j u) (z : ℂ) : ∃ b, a ≤ b ∧ z ∈ b.K := by
  obtain ⟨w, hw⟩ := intermediate_field_valuation_eq_of_complex_lem k a z
  let L := IntermediateField.adjoin a.K {z}
  have aux_sym_5060 (y : ℂ) (hy : y ∈ a.K) : algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩) = y := rfl
  refine ⟨valuationRingHomComplexDef_2 j u (algebraMap L ℂ) w (fun x => ⟨_, aux_sym_5060 _ (a.fld_427 x)⟩) fun b x hb => ?_, ⟨fun y hy =>
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨_, aux_sym_5060 y hy⟩, fun y hy => ?_⟩,
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩, rfl⟩⟩
  · rw [(algebraMap L ℂ).injective (hb.trans (aux_sym_5060 _ (a.fld_427 x)).symm), hw, aux_eq_lem_119, a.fld_32]
  · change a.f y = complexNnrealDef_3 (algebraMap L ℂ) w (algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩))
    rw [aux_eq_lem_5351, hw, aux_eq_lem_119]

end AuxNs3115

end IntermediateFieldValuationNs37

open IntermediateFieldValuationNs37 in
theorem aux_lem_26363 : AuxStruct341 → valuationRingHomComplexDef := by
  intro k E _ j u
  have : Nonempty (AuxNs3115 j u) :=
    ⟨AuxNs3115.valuationRingHomComplexDef_2 j u j u (fun x => ⟨x, rfl⟩) fun a x h => by rw [j.injective h]⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := AuxNs3115 j u) fun c hc aux_sym_8036 =>
    ⟨AuxNs3115.iSupDef_3 c hc aux_sym_8036, fun _ ha => AuxNs3115.aux_le_lem_8145 c hc aux_sym_8036 ha⟩
  have aux_sym_3246 (z : ℂ) : z ∈ m.K := by
    obtain ⟨b, hmb, hz⟩ := AuxNs3115.le_of_complex_lem_112 k m z
    exact (hm hmb).1 hz
  exact ⟨{ toFun := m.f
           map_zero' := m.aux_sym_6420
           map_one' := m.aux_sym_6124
           map_mul' := fun x y => m.aux_sym_2407 x (aux_sym_3246 x) y (aux_sym_3246 y)
           map_add_le_max' := fun x y => m.aux_sym_7784 x (aux_sym_3246 x) y (aux_sym_3246 y) }, m.fld_32⟩

end aux_sym_5167.aux_sym_6953.AuxNs108
