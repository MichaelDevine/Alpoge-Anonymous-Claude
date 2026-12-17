import Mathlib
import Proofs.Weierstrass.WeierstrassPolyMatrixEq
import Proofs.Polynomial.PolyMatrixDetEqZero
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep
import Proofs.Weierstrass.WeierstrassValuationPolyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.V.WeierstrassPolyNs4

noncomputable section

theorem complex_iff_lem_27 (l : ℂ) (L : PeriodPair) (hf : aux_sym_1134 L (aux_decl_67 l) = f l) :
    (∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) = weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b) ∧
      (∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l)) := by
  have h := aux_sym_8266.aux_sym_6392.aux_lem_31045 L (aux_decl_67 l)
  rw [eq_of_complex_lem_876 L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem weierstrass_sum_mem_of_complex_lem_2 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b)
    (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) (h_step_14446 : L.lattice ≤ L'.lattice)
    [Finite (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - aux_decl_67 l / 3 =
      aux_sym_10735 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) + ∑ T ∈ (aux_lem_24202 l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l))).toFinset,
        (aux_sym_10735 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z + T) - aux_sym_10735 T) := by
  set C := weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) with hC
  set S := weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z with hS
  have hfin : (C : Set (aux_sym_7379 l).toAffine.Point).Finite := Set.toFinite _
  have h_step_51729 : z ∉ L.lattice := fun h => hz (h_step_14446 h)
  have key := sum_eq_of_complex_lem_4 l L L' aux_sym_1264 aux_sym_5181 h_step_14446 hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [weierstrass_sum_of_complex_lem L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, sum_mem_lem_20 l C] at key
  obtain ⟨h_step_11345, h_step_54802⟩ := eq_of_complex_lem_10 l L L' aux_sym_1264 0 C.zero_mem
  have h_step_43243 : rep l L L' 0 ∈ L.lattice := (aux_sym_5181 _).mp h_step_54802
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, h_step_43243⟩,
    PeriodPair.weierstrassP_coe L ⟨_, h_step_43243⟩, sub_zero] at key
  have h_step_12338 : ∀ T ∈ (aux_lem_24202 l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        aux_sym_10735 (S - T) - aux_sym_10735 T := by
    intro T hT
    rw [aux_iff_lem_1988] at hT
    obtain ⟨hm, hψ⟩ := eq_of_complex_lem_10 l L L' aux_sym_1264 T hT.1
    have aux_sym_6924 : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (aux_sym_5181 _).mpr h)
    have h_step_45960 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_step_14446 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (eq_of_complex_lem_232 l L aux_sym_5181 _ h_step_45960).1
    have e2 := (eq_of_complex_lem_232 l L aux_sym_5181 _ aux_sym_6924).1
    rw [of_complex_lem_922 l L aux_sym_1264, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [aux_sym_2846]
    ring
  rw [Finset.sum_congr rfl h_step_12338] at key
  have hS' := (eq_of_complex_lem_232 l L aux_sym_5181 z h_step_51729).1
  have hr := sum_eq_lem_305 l C (fun T => aux_sym_10735 (S + T) - aux_sym_10735 T)
  simp only [aux_sym_2613, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [aux_sym_2846]
  ring

theorem sum_eq_of_complex_lem_25 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b)
    (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) (h_step_14446 : L.lattice ≤ L'.lattice)
    [Finite (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    aux_sym_10031 L' z = ∑ᶠ T ∈ (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) : Set (aux_sym_7379 l).toAffine.Point),
      aux_sym_8266.V.aux_sym_3429 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z + T) := by
  set C := weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) with hC
  set S := weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z with hS
  have hfin : (C : Set (aux_sym_7379 l).toAffine.Point).Finite := Set.toFinite _
  have key := sum_eq_of_complex_lem_4 l L L' aux_sym_1264 aux_sym_5181 h_step_14446 hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [sum_eq_of_complex_lem_52 L] at key
  have h_step_12338 : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = aux_sym_8266.V.aux_sym_3429 (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := eq_of_complex_lem_10 l L L' aux_sym_1264 T hT
    have h_step_45960 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_step_14446 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (eq_of_complex_lem_232 l L aux_sym_5181 _ h_step_45960).2
    rw [of_complex_lem_922 l L aux_sym_1264, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, aux_sym_8266.V.aux_sym_3429 (S + -T) = ∑ T ∈ hfin.toFinset, aux_sym_8266.V.aux_sym_3429 (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl h_step_12338,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end aux_sym_8266.aux_sym_6392.AuxNs5462

namespace aux_sym_8266.aux_sym_6392

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.aux_sym_6392.AuxNs5462

theorem aux_lem_31213 : aux_sym_8266.aux_sym_6392.U.weierstrassRingHomComplexDef := by
  intro l L L' hf h_step_14446
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_27 l L hf
  obtain ⟨h_step_17229, aux_sym_2961⟩ := aux_ne_zero_lem_863 l L aux_sym_1264 aux_sym_5181
  have := of_complex_lem_334 l L L' aux_sym_1264 aux_sym_5181 h_step_14446
  refine ⟨inferInstance, fun z hz => ?_⟩
  have h_step_51729 : z ∉ L.lattice := fun h => hz (h_step_14446 h)
  have hSC : ∀ T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l), weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z ≠ aux_sym_8266.V.aux_sym_10091 l ℂ T := by
    intro T hT he
    rw [complex_eq_lem_751] at he
    obtain ⟨w, hw, rfl⟩ := (iff_of_complex_lem_27 l L L' aux_sym_1264 T).mp hT
    have := (iff_of_complex_lem_23 l L aux_sym_1264 aux_sym_5181 z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_step_14446 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := aux_sym_8266.V.aux_lem_3056 ℂ l h_step_17229 aux_sym_2961 (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) ℂ
    (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) hSC
  simp only [complex_eq_lem_751, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (aux_sym_8266.V.WeierstrassPolyNs4.aux_lem_24202 l _)] at h1
  rw [weierstrass_sum_mem_of_complex_lem_2 l L L' aux_sym_1264 aux_sym_5181 h_step_14446 z hz, ← (eq_of_complex_lem_232 l L aux_sym_5181 z h_step_51729).1]
  exact h1.symm

theorem aux_lem_11324 : aux_sym_8266.aux_sym_6392.U.ringHomComplexEvalDef_5 := by
  intro l L L' hf h_step_14446 z hz
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_27 l L hf
  obtain ⟨h_step_17229, aux_sym_2961⟩ := aux_ne_zero_lem_863 l L aux_sym_1264 aux_sym_5181
  have := of_complex_lem_334 l L L' aux_sym_1264 aux_sym_5181 h_step_14446
  have h_step_51729 : z ∉ L.lattice := fun h => hz (h_step_14446 h)
  have hSC : ∀ T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l), weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z ≠ aux_sym_8266.V.aux_sym_10091 l ℂ T := by
    intro T hT he
    rw [complex_eq_lem_751] at he
    obtain ⟨w, hw, rfl⟩ := (iff_of_complex_lem_27 l L L' aux_sym_1264 T).mp hT
    have := (iff_of_complex_lem_23 l L aux_sym_1264 aux_sym_5181 z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_step_14446 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := aux_sym_8266.V.aux_lem_6843 ℂ l h_step_17229 aux_sym_2961 (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) ℂ
    (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) hSC
  simp only [complex_eq_lem_751, Algebra.algebraMap_self] at h1
  rw [sum_eq_of_complex_lem_25 l L L' aux_sym_1264 aux_sym_5181 h_step_14446 z hz, ← (eq_of_complex_lem_232 l L aux_sym_5181 z h_step_51729).1,
    ← (eq_of_complex_lem_232 l L aux_sym_5181 z h_step_51729).2]
  exact h1.symm

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.V.WeierstrassPolyNs4

noncomputable section

theorem eval_of_complex_lem_2 (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    aux_sym_10031 L z ^ 2 = (aux_sym_1134 L c).eval (aux_sym_2846 L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [aux_sym_10031, aux_sym_2846, aux_sym_1134, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem eval_eq_of_ring_hom_complex_lem (l : ℂ) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) (aux_sym_2711 : AddSubgroup (aux_sym_7379 l).toAffine.Point)
    [Finite aux_sym_2711] (a v w : ℂ) (h : AuxNs4076 (RingHom.id ℂ) a (aux_sym_8266.V.aux_sym_3073 l aux_sym_2711) v w) :
    (f l).eval a * w ^ 2 = (g l aux_sym_2711).eval v := by
  obtain ⟨p, q, hq, hz, aux_sym_6589, hw⟩ := h
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq
  have H := aux_sym_8266.V.aux_lem_24238 ℂ l h_step_17229 aux_sym_2961 aux_sym_2711
  rw [hz, of_poly_lem_40 p q aux_sym_2439] at H
  have hqa := poly_alg_hom_ne_zero_lem_21 aux_sym_2439
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (aux_decl_67 l) * p ^ 2 * q + C (l - 5 * aux_decl_162 l aux_sym_2711) * p * q ^ 2 +
        C (-4 * aux_decl_67 l * aux_decl_162 l aux_sym_2711 - 7 * aux_decl_177 l aux_sym_2711) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (poly_alg_hom_injective_lem_3 H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq aux_sym_6589 hw
  rw [aux_sym_6589, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end aux_sym_8266.aux_sym_6392.AuxNs5462

namespace aux_sym_8266.aux_sym_6392

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.aux_sym_6392.AuxNs5462 aux_sym_8266.V.WeierstrassPolyNs4

theorem aux_lem_22098 : aux_sym_8266.aux_sym_6392.U.complexDef_367 := by
  intro l L L' hf h_step_14446
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_27 l L hf
  obtain ⟨h_step_17229, aux_sym_2961⟩ := aux_ne_zero_lem_863 l L aux_sym_1264 aux_sym_5181
  have := of_complex_lem_334 l L L' aux_sym_1264 aux_sym_5181 h_step_14446
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (aux_sym_1134 L' (aux_decl_67 l)).eval (aux_sym_2846 L' (aux_decl_67 l) z) = (g l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l))).eval (aux_sym_2846 L' (aux_decl_67 l) z) := by
    intro z hz
    have h_step_51729 : z ∉ L.lattice := fun h => hz (h_step_14446 h)
    have hSC : ∀ T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l), weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z ≠ aux_sym_8266.V.aux_sym_10091 l ℂ T := by
      intro T hT he
      rw [complex_eq_lem_751] at he
      obtain ⟨w, hw, rfl⟩ := (iff_of_complex_lem_27 l L L' aux_sym_1264 T).mp hT
      have := (iff_of_complex_lem_23 l L aux_sym_1264 aux_sym_5181 z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (h_step_14446 this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, h_step_2030⟩ := aux_sym_4228 l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) hSC
    have hrep := alg_hom_eval_mem_lem l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) (aux_sym_10735 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z))
      (fun T hT => (h_step_2030 T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have aux_sym_6589 := eval_eq_of_ring_hom_complex_lem l h_step_17229 aux_sym_2961 _ _ _ _ hrep
    have ev := hrep.eval_lem_2
    have ha := (aux_lem_31213 l L L' hf h_step_14446).2 z hz
    have hb := aux_lem_11324 l L L' hf h_step_14446 z hz
    rw [← (eq_of_complex_lem_232 l L aux_sym_5181 z h_step_51729).1, ev.1] at ha
    rw [← (eq_of_complex_lem_232 l L aux_sym_5181 z h_step_51729).1, ev.2] at hb
    have hy := eval_of_complex_lem_2 L (aux_decl_67 l) z h_step_51729
    rw [hf, ← (eq_of_complex_lem_232 l L aux_sym_5181 z h_step_51729).1] at hy
    rw [← eval_of_complex_lem_2 L' (aux_decl_67 l) z hz, show aux_sym_2846 L' (aux_decl_67 l) z = PeriodPair.weierstrassP L' z - aux_decl_67 l / 3 from rfl,
      ha, hb, mul_pow, hy, aux_sym_6589]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := aux_sym_8266.aux_sym_6392.aux_lem_18034 L' (t + aux_decl_67 l / 3)
  have e : aux_sym_2846 L' (aux_decl_67 l) z = t := by simp only [aux_sym_2846, hzt]; ring
  rw [← e]
  exact key z hz

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

def linearMapDef_114 (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem complex_lem_140 (L : PeriodPair) (i : Fin 2) : ((linearMapDef_114 L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem complex_finsupp_eq_lem (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (linearMapDef_114 L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • linearMapDef_114 L 0 + b • linearMapDef_114 L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, complex_lem_140, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem det_eq_of_matrix_complex_lem_16 (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : aux_sym_1134 L (aux_decl_67 l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    aux_sym_8266.aux_sym_61 l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) = M.det.natAbs := by
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := complex_iff_lem_27 l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have h_step_14446 : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (aux_sym_7379 l).toAffine.Point :=
    (auxDef_6574 l L aux_sym_1264).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) = φ.range := by
    rw [eq_of_complex_lem_51 l L L' aux_sym_1264, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have h_step_42838 : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, auxDef_6574, AddMonoidHom.mk'_apply, aux_sym_5181]
    rfl
  show Nat.card (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, h_step_42838]
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => h_step_14446 hx) (linearMapDef_114 L) (linearMapDef_114 L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((linearMapDef_114 L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_step_14446 (linearMapDef_114 L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [complex_lem_140]; simp [h0])
  have v1 : (⟨((linearMapDef_114 L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_step_14446 (linearMapDef_114 L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [complex_lem_140]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [complex_finsupp_eq_lem, complex_finsupp_eq_lem]
  simp
  ring

end

end aux_sym_8266.aux_sym_6392.AuxNs5462

namespace aux_sym_8266.aux_sym_6392

theorem aux_lem_3737 : aux_sym_8266.aux_sym_6392.U.matrixDetComplexDef_56 := by
  intro l L L' M hf h0 h1
  exact AuxNs5462.det_eq_of_matrix_complex_lem_16 l L L' M hf h0 h1

theorem aux_lem_23957 : aux_sym_8266.aux_sym_6392.U.aux_sym_8256 :=
  ⟨aux_lem_31213, aux_lem_11324, aux_lem_22098, aux_lem_3737, aux_lem_29106⟩

end aux_sym_8266.aux_sym_6392
