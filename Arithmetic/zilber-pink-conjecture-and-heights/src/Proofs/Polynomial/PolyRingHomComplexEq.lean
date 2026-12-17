import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Analytic.ComplexAnalyticEventuallyEq
import Proofs.Polynomial.PolyComplexAnalytic
import Proofs.Polynomial.PolyLinearMapRingHomNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P
namespace AuxNs2207

open Polynomial Filter Topology

noncomputable section

theorem poly_multiset_eq_lem (n : ℕ) : ∀ F : AuxStruct4[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset AuxStruct4), F.map (aux_sym_5212 e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have h_step_6425 : (F.map ev).Monic := hF.map ev
    have aux_sym_8921 : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := h_step_6425.ne_zero
    obtain ⟨aux_sym_3129, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, aux_sym_8921]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := aux_lem_28369 F aux_sym_3129 hF0 hy0
    have h_step_46593 : (F.map (aux_sym_5212 e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have h_step_30683 : (F.map (aux_sym_5212 e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact h_step_46593)
    have h_step_17269 : (F.map (aux_sym_5212 e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, aux_sym_1112, aux_sym_3668⟩ := ih _ h_step_30683 h_step_17269
    refine ⟨e2 * e, aux_sym_5212 e2 y ::ₘ aux_sym_1112, ?_⟩
    rw [← aux_eq_lem_7520 aux_lem_14565, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, aux_sym_3668,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def polyRingHomComplexDef_6 : aux_sym_4746 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : aux_sym_4746) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : aux_sym_4746) = Germ.map _ (f : aux_sym_4746) * Germ.map _ (g : aux_sym_4746)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : aux_sym_4746) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : aux_sym_4746) = Germ.map _ (f : aux_sym_4746) + Germ.map _ (g : aux_sym_4746)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def polyRingHomComplexDef : AuxStruct4 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := polyRingHomComplexDef_6.comp AuxStruct4.subtype

theorem poly_complex_eq_lem_22 (b : AuxStruct4) :
    polyRingHomComplexDef b = ((fun s => C (aux_sym_262 b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : aux_sym_4746) = _
  rw [← complex_eq_lem_432 b, Germ.map_coe]
  rfl

theorem poly_complex_eq_lem_8 (e : ℕ+) (b : AuxStruct4) :
    polyRingHomComplexDef (aux_sym_5212 e b) = ((fun s => C (aux_sym_262 b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : aux_sym_4746).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (complex_tendsto_lem_4 e)) = _
  rw [← complex_eq_lem_432 b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem poly_complex_mem_of_ring_hom_lem (φ : AuxStruct4 →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : AuxStruct4 → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : AuxStruct4[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem poly_complex_of_multiset_lem (m : Multiset AuxStruct4) (h : AuxStruct4 → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem complex_eventually_ne_zero_lem (a : AuxStruct4) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), aux_sym_262 a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := aux_lem_23434 a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), aux_sym_262 a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← complex_eq_lem_432 a]
      show ((aux_sym_262 a : ℂ → ℂ) : aux_sym_4746) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : aux_sym_4746)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(complex_tendsto_lem_4 e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem aux_lem_2234 : polyComplexEventuallyDef := by
  classical
  intro F hF
  have hA := complex_eventually_ne_zero_lem F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (aux_decl_609 F (s ^ ((1 : ℕ+) : ℕ))).eval w = aux_sym_262 F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [aux_decl_609, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have aux_sym_1538 : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := poly_multiset_eq_lem _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul aux_sym_1538 (polyRingHomComplexDef.comp (aux_sym_5212 e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    poly_complex_mem_of_ring_hom_lem (polyRingHomComplexDef.comp (aux_sym_5212 e)) (fun b s => aux_sym_262 b (s ^ (e : ℕ)))
      (fun b => poly_complex_eq_lem_8 e b)] at key
  have aux_sym_8200 : (m.map ((eval₂ polyRingHomComplexDef ((polyRingHomComplexDef.comp (aux_sym_5212 e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (aux_sym_262 F.leadingCoeff (s ^ (e : ℕ))) * X - C (aux_sym_262 y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [poly_complex_eq_lem_8, poly_complex_eq_lem_22]
    rfl
  rw [aux_sym_8200, poly_complex_of_multiset_lem, RingHom.comp_apply, poly_complex_eq_lem_8] at key
  have aux_sym_398 := Germ.coe_eq.mp key
  filter_upwards [aux_sym_398.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (aux_sym_262 F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (aux_sym_262 (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (aux_sym_262 (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, aux_sym_6589, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at aux_sym_10642
  rw [eq_div_iff hAs]
  linear_combination aux_sym_10642

end

end AuxNs2207

theorem aux_lem_1157 : polyMultisetProdDef := fun F hF => AuxNs2207.poly_multiset_eq_lem _ F hF rfl

theorem aux_lem_29819 : polyComplexEventuallyDef := AuxNs2207.aux_lem_2234

theorem aux_lem_24437 : aux_sym_3199 := ⟨aux_lem_28369, aux_lem_1157, aux_lem_29819⟩

end aux_sym_1422.P
