import Mathlib
import Proofs.Weierstrass.WeierstrassPolyMatrixIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.V.WeierstrassPolyNs4

noncomputable section

section AuxStruct286

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def linIndepComplexDef_4 : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem iff_of_complex_lem_7 (z : ℂ) : z ∈ (linIndepComplexDef_4 L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, linIndepComplexDef_4]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def auxDef_13399 : L.lattice ≃ (linIndepComplexDef_4 L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (iff_of_complex_lem_7 L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (iff_of_complex_lem_7 L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem weierstrass_eq_of_complex_lem_21 (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (linIndepComplexDef_4 L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (auxDef_13399 L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [auxDef_13399, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem of_complex_lem_300 (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (linIndepComplexDef_4 L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (auxDef_13399 L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [auxDef_13399, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem aux_le_lem_3310 (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (linIndepComplexDef_4 L β hβ).lattice :=
  fun z hz => (iff_of_complex_lem_7 L β hβ z).mpr (h z hz)

end AuxStruct286

end

end aux_sym_8266.aux_sym_6392.AuxNs5462

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.V.WeierstrassPolyNs4

noncomputable section

section aux_sym_3590

variable (l : ℂ) (L : PeriodPair) (hf : aux_sym_1134 L (aux_decl_67 l) = f l) (β : ℂ)

def auxDef_12642 (P : (aux_sym_7379 l).toAffine.Point) : (aux_sym_7379 l).toAffine.Point :=
  weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (β * ((complex_iff_lem_27 l L hf).2.2 P).choose)

theorem eq_of_complex_lem_829 (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    auxDef_12642 l L hf β (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) = weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (β * z) := by
  obtain ⟨aux_sym_1264, aux_sym_5181, hsurj⟩ := complex_iff_lem_27 l L hf
  have hc := (hsurj (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z)).choose_spec
  unfold auxDef_12642
  rw [iff_of_complex_lem_23 l L aux_sym_1264 aux_sym_5181] at hc ⊢
  rw [← mul_sub]
  exact h_step_48468 _ hc

def aux_decl_26 (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 l).toAffine.Point :=
  AddMonoidHom.mk' (auxDef_12642 l L hf β) (by
    intro P Q
    obtain ⟨aux_sym_1264, aux_sym_5181, hsurj⟩ := complex_iff_lem_27 l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← aux_sym_1264, eq_of_complex_lem_829 l L hf β h_step_48468, eq_of_complex_lem_829 l L hf β h_step_48468, eq_of_complex_lem_829 l L hf β h_step_48468, mul_add,
      aux_sym_1264])

theorem eq_of_complex_lem_367 (h_step_48468 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    aux_decl_26 l L hf β h_step_48468 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) = weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (β * z) :=
  eq_of_complex_lem_829 l L hf β h_step_48468 z

end aux_sym_3590

end

end aux_sym_8266.aux_sym_6392.AuxNs5462

namespace aux_sym_8266.aux_sym_6392

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.aux_sym_6392.AuxNs5462 aux_sym_8266.V.WeierstrassPolyNs4

theorem aux_lem_3821 : aux_sym_8266.aux_sym_6392.U.polyComplexEvalDef_5 := by
  intro l L hf β hβ h_step_48468
  obtain ⟨aux_sym_1264, aux_sym_5181, hsurj⟩ := complex_iff_lem_27 l L hf
  obtain ⟨h_step_17229, aux_sym_2961⟩ := aux_ne_zero_lem_863 l L aux_sym_1264 aux_sym_5181
  set L' := linIndepComplexDef_4 L β hβ with hL'
  have h_step_14446 := aux_le_lem_3310 L β hβ h_step_48468
  have hfin := of_complex_lem_334 l L L' aux_sym_1264 aux_sym_5181 h_step_14446
  set aux_sym_2711 := weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) with h_step_21196
  refine ⟨aux_decl_26 l L hf β h_step_48468, eq_of_complex_lem_367 l L hf β h_step_48468, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (aux_sym_8266.V.aux_sym_3073 l aux_sym_2711 + algebraMap ℂ (RatFunc ℂ) (aux_decl_67 l / 3)) - algebraMap ℂ (RatFunc ℂ) (aux_decl_67 l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (aux_lem_24202 l aux_sym_2711).toFinset, (X - C (aux_sym_10735 T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, h_step_14152⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have h_step_45742 : z ∉ L.lattice := by
    intro hm
    rw [(aux_sym_5181 z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := eq_of_complex_lem_50 l L aux_sym_5181 z h_step_45742
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have h_step_45087 : z ∉ L'.lattice := by
    intro hm
    apply h_step_14152
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z)
    · rw [aux_iff_lem_1988]
      refine ⟨(iff_of_complex_lem_27 l L L' aux_sym_1264 _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact h_step_45742 ((aux_sym_5181 z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_step_23628 : β * z ∉ L.lattice := fun hm => h_step_45087 ((iff_of_complex_lem_7 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := eq_of_complex_lem_50 l L aux_sym_5181 (β * z) h_step_23628
  have hSC : ∀ T ∈ aux_sym_2711, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z ≠ aux_sym_8266.V.aux_sym_10091 l ℂ T := by
    intro T hT he
    rw [complex_eq_lem_751] at he
    obtain ⟨w, hw, rfl⟩ := (iff_of_complex_lem_27 l L L' aux_sym_1264 T).mp hT
    have := (iff_of_complex_lem_23 l L aux_sym_1264 aux_sym_5181 z w).mp he
    exact h_step_45087 (by have h3 := L'.lattice.add_mem (h_step_14446 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, h_step_2030⟩ := aux_sym_4228 l aux_sym_2711 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) hSC
  have hrep := alg_hom_eval_mem_lem l aux_sym_2711 (aux_sym_10735 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z)) (fun T hT => (h_step_2030 T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have aux_sym_398 := hrep.eval_lem_2.1
  obtain ⟨p, q, hq, h_step_12402, aux_sym_6589, -⟩ := hrep
  rw [e1] at hq aux_sym_6589 aux_sym_398
  simp only [aux_sym_10735] at hq aux_sym_6589 aux_sym_398
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq
  have h_step_32443 : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (aux_decl_67 l / 3) * q) - C (aux_decl_67 l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, h_step_12402]
    have := poly_alg_hom_ne_zero_lem_21 aux_sym_2439
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have h_step_36172 := poly_alg_hom_of_ring_hom_lem_2 (RingHom.id ℂ) (aux_sym_2846 L (aux_decl_67 l) z)
    (C (β⁻¹ ^ 2) * (p + C (aux_decl_67 l / 3) * q) - C (aux_decl_67 l / 3) * q) q hq
  rw [← h_step_32443] at h_step_36172
  have ha := (aux_lem_31213 l L L' hf h_step_14446).2 z h_step_45087
  have aux_sym_5729 : aux_sym_2846 L (aux_decl_67 l) (β * z) =
      (R.num * D).eval (aux_sym_2846 L (aux_decl_67 l) z) / (R.denom * D).eval (aux_sym_2846 L (aux_decl_67 l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ h_step_14152]
    have aux_sym_7858 : RatFunc.eval (RingHom.id ℂ) (aux_sym_2846 L (aux_decl_67 l) z) R =
        R.num.eval (aux_sym_2846 L (aux_decl_67 l) z) / R.denom.eval (aux_sym_2846 L (aux_decl_67 l) z) := rfl
    rw [← aux_sym_7858, h_step_36172]
    rw [← h_step_21196, aux_sym_398, aux_sym_6589] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show aux_sym_2846 L (aux_decl_67 l) (β * z) = PeriodPair.weierstrassP L (β * z) - aux_decl_67 l / 3 from rfl,
      weierstrass_eq_of_complex_lem_21 L β hβ z, ← hL']
    generalize eval (aux_sym_2846 L (aux_decl_67 l) z) p = P0 at *
    generalize eval (aux_sym_2846 L (aux_decl_67 l) z) q = aux_sym_9284 at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / aux_sym_9284 + aux_decl_67 l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨aux_sym_10031 L (β * z), aux_sym_5729 ▸ h2, ?_⟩
  have h_step_44587 : weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = Point.some _ _ h := e1
  rw [← h_step_44587, eq_of_complex_lem_367 l L hf β h_step_48468, e2]
  simp only [Point.some.injEq, and_true]
  exact aux_sym_5729

end aux_sym_8266.aux_sym_6392
