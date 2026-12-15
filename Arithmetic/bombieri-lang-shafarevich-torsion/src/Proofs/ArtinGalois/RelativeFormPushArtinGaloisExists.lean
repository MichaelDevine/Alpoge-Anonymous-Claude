module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open scoped NNReal

namespace ArtinGaloisPushNs2

section Push

variable {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0)

open Classical in
def IsArtinGaloisExistsPred416 (y : ℂ) : ℝ≥0 := if h : ∃ a, ι a = y then w h.choose else 0

theorem artin_galois_eq_lem_3282 (a : F) : IsArtinGaloisExistsPred416 ι w (ι a) = w a := by
  unfold IsArtinGaloisExistsPred416
  split_ifs with h
  · rw [ι.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

end Push

variable {E : Type} [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0)

structure ArtinGaloisPushNs where
  K : Subfield ℂ
  f : ℂ → ℝ≥0
  prop_fld_330 : ∀ x, j x ∈ K
  prop_fld_26 : ∀ x, f (j x) = u x
  core_arithmetic_eq_zero_lem_604 : f 0 = 0
  combinatorics_graph_eq_lem_3320 : f 1 = 1
  combinatorics_graph_eq_lem_1122 : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y
  combinatorics_graph_eq_lem_4378 : ∀ x ∈ K, ∀ y ∈ K, f (x + y) ≤ max (f x) (f y)

namespace ArtinGaloisPushNs

variable {j u}

instance : Preorder (ArtinGaloisPushNs j u) where
  le a b := a.K ≤ b.K ∧ ∀ x ∈ a.K, a.f x = b.f x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩

def artinGaloisDef_2 (a : ArtinGaloisPushNs j u) : Valuation a.K ℝ≥0 where
  toFun x := a.f x
  map_zero' := a.core_arithmetic_eq_zero_lem_604
  map_one' := a.combinatorics_graph_eq_lem_3320
  map_mul' x y := a.combinatorics_graph_eq_lem_1122 x x.2 y y.2
  map_add_le_max' x y := a.combinatorics_graph_eq_lem_4378 x x.2 y y.2

theorem artin_galois_exists_lem_10 (a : ArtinGaloisPushNs j u) (x : a.K) : a.artinGaloisDef_2 x = a.f x := rfl

variable (j u) in
def artinGaloisDef_1008 {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0) (hj : ∀ x, ∃ a, ι a = j x)
    (hw : ∀ a x, ι a = j x → w a = u x) : ArtinGaloisPushNs j u where
  K := ι.fieldRange
  f := IsArtinGaloisExistsPred416 ι w
  prop_fld_330 x := ι.mem_fieldRange.mpr (hj x)
  prop_fld_26 x := by
    obtain ⟨a, ha⟩ := hj x
    rw [← ha, artin_galois_eq_lem_3282]
    exact hw a x ha
  core_arithmetic_eq_zero_lem_604 := by rw [← map_zero ι, artin_galois_eq_lem_3282, map_zero]
  combinatorics_graph_eq_lem_3320 := by rw [← map_one ι, artin_galois_eq_lem_3282, map_one]
  combinatorics_graph_eq_lem_1122 x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_mul, artin_galois_eq_lem_3282, artin_galois_eq_lem_3282, artin_galois_eq_lem_3282, map_mul]
  combinatorics_graph_eq_lem_4378 x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_add, artin_galois_eq_lem_3282, artin_galois_eq_lem_3282, artin_galois_eq_lem_3282]
    exact w.map_add a b

section Chain

variable (c : Set (ArtinGaloisPushNs j u)) (hc : IsChain (· ≤ ·) c) (coeff_ne_zero_of_val_lem : c.Nonempty)

open Classical in
def IsArtinGaloisExistsPred364 (y : ℂ) : ℝ≥0 := if h : ∃ a ∈ c, y ∈ a.K then h.choose.f y else 0

include hc

theorem artin_galois_eq_lem_5510 {a : ArtinGaloisPushNs j u} (ha : a ∈ c) {y : ℂ} (hy : y ∈ a.K) : IsArtinGaloisExistsPred364 c y = a.f y := by
  unfold IsArtinGaloisExistsPred364
  split_ifs with h
  swap
  · exact absurd ⟨a, ha, hy⟩ h
  obtain ⟨hb, hyb⟩ := h.choose_spec
  rcases hc.total hb ha with hba | hab
  · exact hba.2 y hyb
  · exact (hab.2 y hy).symm

theorem artin_galois_exists_lem_708 {a b : ArtinGaloisPushNs j u} (ha : a ∈ c) (hb : b ∈ c) {x y : ℂ} (hx : x ∈ a.K)
    (hy : y ∈ b.K) : ∃ d ∈ c, x ∈ d.K ∧ y ∈ d.K := by
  rcases hc.total ha hb with hab | hba
  · exact ⟨b, hb, hab.1 hx, hy⟩
  · exact ⟨a, ha, hx, hba.1 hy⟩

include coeff_ne_zero_of_val_lem

theorem artin_galois_iff_lem_400 {y : ℂ} : y ∈ ⨆ a : c, a.1.K ↔ ∃ a ∈ c, y ∈ a.K := by
  have := coeff_ne_zero_of_val_lem.to_subtype
  rw [Subfield.mem_iSup_of_directed]
  · exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · intro a b
    rcases hc.total a.2 b.2 with hab | hba
    · exact ⟨b, hab.1, le_rfl⟩
    · exact ⟨a, le_rfl, hba.1⟩

def artinGaloisDef_1184 : ArtinGaloisPushNs j u where
  K := ⨆ a : c, a.1.K
  f := IsArtinGaloisExistsPred364 c
  prop_fld_330 x := by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    exact (artin_galois_iff_lem_400 c hc ⟨a, ha⟩).mpr ⟨a, ha, a.prop_fld_330 x⟩
  prop_fld_26 x := by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    rw [artin_galois_eq_lem_5510 c hc ha (a.prop_fld_330 x), a.prop_fld_26]
  core_arithmetic_eq_zero_lem_604 := by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    rw [artin_galois_eq_lem_5510 c hc ha a.K.zero_mem, a.core_arithmetic_eq_zero_lem_604]
  combinatorics_graph_eq_lem_3320 := by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    rw [artin_galois_eq_lem_5510 c hc ha a.K.one_mem, a.combinatorics_graph_eq_lem_3320]
  combinatorics_graph_eq_lem_1122 x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (artin_galois_iff_lem_400 c hc coeff_ne_zero_of_val_lem).mp hx
    obtain ⟨b, hb, hyb⟩ := (artin_galois_iff_lem_400 c hc coeff_ne_zero_of_val_lem).mp hy
    obtain ⟨d, hd, hxd, h_step_hyp_37684⟩ := artin_galois_exists_lem_708 c hc ha hb hxa hyb
    rw [artin_galois_eq_lem_5510 c hc hd (d.K.mul_mem hxd h_step_hyp_37684), artin_galois_eq_lem_5510 c hc hd hxd, artin_galois_eq_lem_5510 c hc hd h_step_hyp_37684]
    exact d.combinatorics_graph_eq_lem_1122 x hxd y h_step_hyp_37684
  combinatorics_graph_eq_lem_4378 x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (artin_galois_iff_lem_400 c hc coeff_ne_zero_of_val_lem).mp hx
    obtain ⟨b, hb, hyb⟩ := (artin_galois_iff_lem_400 c hc coeff_ne_zero_of_val_lem).mp hy
    obtain ⟨d, hd, hxd, h_step_hyp_37684⟩ := artin_galois_exists_lem_708 c hc ha hb hxa hyb
    rw [artin_galois_eq_lem_5510 c hc hd (d.K.add_mem hxd h_step_hyp_37684), artin_galois_eq_lem_5510 c hc hd hxd, artin_galois_eq_lem_5510 c hc hd h_step_hyp_37684]
    exact d.combinatorics_graph_eq_lem_4378 x hxd y h_step_hyp_37684

theorem artin_galois_exists_lem_784 {a : ArtinGaloisPushNs j u} (ha : a ∈ c) : a ≤ artinGaloisDef_1184 c hc coeff_ne_zero_of_val_lem :=
  ⟨fun _ hy => (artin_galois_iff_lem_400 c hc coeff_ne_zero_of_val_lem).mpr ⟨a, ha, hy⟩, fun _ hy => (artin_galois_eq_lem_5510 c hc ha hy).symm⟩

end Chain

theorem artin_galois_eq_lem_5534 (k : CoreArithmeticStruct526) (a : ArtinGaloisPushNs j u) (z : ℂ) :
    ∃ w : Valuation (IntermediateField.adjoin a.K {z}) ℝ≥0,
      ∀ x, w (algebraMap a.K (IntermediateField.adjoin a.K {z}) x) = a.artinGaloisDef_2 x := by
  by_cases hz : IsAlgebraic a.K z
  · have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    exact k.core_arithmetic_eq_lem_17754 _ _ a.artinGaloisDef_2
  · let t : IntermediateField.adjoin a.K {z} := ⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩
    have hind : AlgebraicIndependent a.K fun _ : Fin 1 => t :=
      algebraicIndependent_unique_type_iff.mpr fun h => hz (h.algHom (IntermediateField.adjoin a.K {z}).val)
    have htop : IntermediateField.adjoin a.K (Set.range fun _ : Fin 1 => t) = ⊤ := by
      rw [Set.range_const]
      exact (IntermediateField.lift_inj _ _).mp
        (by rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top])
    obtain ⟨w, hw⟩ := k.core_arithmetic_eq_lem_17382 _ _ 1 _ a.artinGaloisDef_2 hind htop
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · classical
      have := hw (MvPolynomial.C x)
      rw [MvPolynomial.aeval_C, MvPolynomial.support_C] at this
      simpa [hx] using this

theorem artin_galois_exists_lem_1036 (k : CoreArithmeticStruct526) (a : ArtinGaloisPushNs j u) (z : ℂ) : ∃ b, a ≤ b ∧ z ∈ b.K := by
  obtain ⟨w, hw⟩ := artin_galois_eq_lem_5534 k a z
  let L := IntermediateField.adjoin a.K {z}
  have mvpoly_poly_coeff_eq_lem_106 (y : ℂ) (hy : y ∈ a.K) : algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩) = y := rfl
  refine ⟨artinGaloisDef_1008 j u (algebraMap L ℂ) w (fun x => ⟨_, mvpoly_poly_coeff_eq_lem_106 _ (a.prop_fld_330 x)⟩) fun b x hb => ?_, ⟨fun y hy =>
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨_, mvpoly_poly_coeff_eq_lem_106 y hy⟩, fun y hy => ?_⟩,
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩, rfl⟩⟩
  · rw [(algebraMap L ℂ).injective (hb.trans (mvpoly_poly_coeff_eq_lem_106 _ (a.prop_fld_330 x)).symm), hw, artin_galois_exists_lem_10, a.prop_fld_26]
  · change a.f y = IsArtinGaloisExistsPred416 (algebraMap L ℂ) w (algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩))
    rw [artin_galois_eq_lem_3282, hw, artin_galois_exists_lem_10]

end ArtinGaloisPushNs

end ArtinGaloisPushNs2

open ArtinGaloisPushNs2 in
theorem artin_galois_eq_lem_8324 : CoreArithmeticStruct526 → ArtinGaloisStruct112 := by
  intro k E _ j u
  have : Nonempty (ArtinGaloisPushNs j u) :=
    ⟨ArtinGaloisPushNs.artinGaloisDef_1008 j u j u (fun x => ⟨x, rfl⟩) fun a x h => by rw [j.injective h]⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := ArtinGaloisPushNs j u) fun c hc coeff_ne_zero_of_val_lem =>
    ⟨ArtinGaloisPushNs.artinGaloisDef_1184 c hc coeff_ne_zero_of_val_lem, fun _ ha => ArtinGaloisPushNs.artin_galois_exists_lem_784 c hc coeff_ne_zero_of_val_lem ha⟩
  have core_arithmetic_eq_lem_7230 (z : ℂ) : z ∈ m.K := by
    obtain ⟨b, hmb, hz⟩ := ArtinGaloisPushNs.artin_galois_exists_lem_1036 k m z
    exact (hm hmb).1 hz
  exact ⟨{ toFun := m.f
           map_zero' := m.core_arithmetic_eq_zero_lem_604
           map_one' := m.combinatorics_graph_eq_lem_3320
           map_mul' := fun x y => m.combinatorics_graph_eq_lem_1122 x (core_arithmetic_eq_lem_7230 x) y (core_arithmetic_eq_lem_7230 y)
           map_add_le_max' := fun x y => m.combinatorics_graph_eq_lem_4378 x (core_arithmetic_eq_lem_7230 x) y (core_arithmetic_eq_lem_7230 y) }, m.prop_fld_26⟩

end Arithmetic2.AbelianHeights.RelativeForm
