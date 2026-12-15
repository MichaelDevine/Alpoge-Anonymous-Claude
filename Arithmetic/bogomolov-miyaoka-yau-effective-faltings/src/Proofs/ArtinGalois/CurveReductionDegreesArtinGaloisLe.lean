module
public import Proofs.CoreArithmetic.CurveReductionNatDegNe
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEq

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type}

section Degrees

variable {R : Type} [CommRing R] (hG : CoreArithmeticNs3170 G) (hb : s.CoreArithmeticNs3446 (G^[0] b)) (t : CoreArithmeticNs1012 s R)
include hG hb

private theorem artin_galois_le_lem_2992 (c : s.σ.Γ) : (coreArithmeticDef_2662 R).CombinatoricsGraphNs350.size (t.mvpolyPolyDef_636 c) ≤ G^[8] b :=
  (coreArithmeticDef_2662 R).combinatorics_graph_le_lem_432 hG (hb.model.core_arithmetic_le_lem_2126 hG) fun _ => nat_deg_le_lem_276 _

private theorem deriv_le_lem_18 (η : s.CoreArithmeticStruct60) : (coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.size (t.coreArithmeticDef_1302 η) ≤ G^[1] b :=
  (nat_deg_le_lem_46 _).trans_le ((t.abs_exists_lem_352 η).2.trans (hb.deg_abs_le_lem_2 hG η))

private theorem deriv_le_lem_4 (c : s.σ.Γ) :
    (coreArithmeticDef_2662 R).CombinatoricsGraphNs350.size (derivative (t.mvpolyPolyDef_636 c) ^ s.σ.coreArithmeticDef_362) ≤ G^[13] b :=
  (coreArithmeticDef_2662 R).CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG ((coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (artin_galois_le_lem_2992 hG hb t c))
    (hG.up (hb.model.core_arithmetic_le_lem_2126 hG) (by norm_num))

private theorem abs_le_lem_2260 (η : s.CoreArithmeticStruct60) : (coreArithmeticDef_2662 R).CombinatoricsGraphNs350.size (t.derivAbsDef_16 η) ≤ G^[13] b := by
  rcases η with c | v
  · exact deriv_le_lem_4 hG hb t c
  · have hc : (coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.size (t.mvpolyPolyDef_630 (.inr v)) ≤ G^[3] b :=
      (coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG ((coreArithmeticDef_2662 R).core_arithmetic_le_lem_4586 hG (nat_deg_le_lem_276 _))
        ((coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG (deriv_le_lem_18 hG hb t _) ((coreArithmeticDef_2662 R).core_arithmetic_le_lem_4586 hG (nat_deg_le_lem_276 _)))
    have core_arithmetic_eq_lem_15176 : (coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.size (coreArithmeticDef_1456 t.artin_galois_eq_lem_56 v) ≤ G^[5] b :=
      (coreArithmeticDef_2662 R).combinatorics_graph_le_of_card_lem_10 hG (hG.card_le_lem_784 hb.branch.values) (fun _ => nat_deg_le_lem_276 _) v
    exact hG.up ((coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG ((coreArithmeticDef_2662 R).sum_eq_lem_1878 hG core_arithmetic_eq_lem_15176 (hG.up hc (by norm_num))))
      (by norm_num)

end Degrees

namespace ArtinGaloisNs2982

private theorem deriv_exists_lem_16 (hG : CoreArithmeticNs3170 G) (hb : s.CoreArithmeticNs3446 b) (V : ArtinGaloisNs2982 s d Ω)
    (t : CoreArithmeticNs1012 s V.PolynomialRingsNs28) (h_cont_hyp_150 : ∀ c o, (t.mvpolyPolyDef_636 c).map (mapRingHom (V.value_2 o)) = (V.C o).G c)
    (hπ : ∀ o, (CoreArithmeticNs2576.coeffSumDef_10 t.branch).map (V.value_2 o) = (V.C o).π)
    (h_step_hyp_47926 : CoreArithmeticNs2576.MatrixLinearNs118 t.branch t.core) (η : s.CoreArithmeticStruct60) :
    ∃ (U : V.PolynomialRingsNs28[X][Y]) (D : V.PolynomialRingsNs28[X]), (∀ o, D.map (V.value_2 o) ≠ 0) ∧ t.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η) ∣
      U * (derivative (t.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * Polynomial.C (derivative (t.coreArithmeticDef_1302 η))) -
        Polynomial.C (D.comp (t.mvpolyPolyDef_630 η)) ∧
      (coreArithmeticDef_2662 _).CombinatoricsGraphNs350.size U ≤ (jump G)^[64] b ∧ D.natDegree ≤ (jump G)^[64] b := by
  have hH : CoreArithmeticNs3170 (jump G) := hG.abs_le_lem_2052 1
  have polynomial_rings_eq_lem_496 : s.CoreArithmeticNs3446 ((jump G)^[0] b) := hb
  have hρ : t.finrankExpDef η * t.coreArithmeticDef_2306 η = 1 := by
    rcases η with c | v
    · simp [CoreArithmeticNs1012.finrankExpDef, CoreArithmeticNs1012.coreArithmeticDef_2306]
    · exact h_step_hyp_47926.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.coreArithmeticDef_362 := lt_of_lt_of_le (by norm_num) s.σ.polynomial_rings_le_lem_472
  have coeff_ne_zero_of_val_lem : ∀ o, aevalAeval ((V.C o).artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) ((V.C o).artinGaloisDef_428 (s.coreArithmeticDef_2152 η))
      ((derivative (t.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * Polynomial.C (derivative (t.coreArithmeticDef_1302 η))).map
        (mapRingHom (V.value_2 o))) ≠ 0 := fun o => by
    have hP := ((V.C o).schemes_curves_mem_lem_198 (s.coreArithmeticDef_2152 η)).matrix_linear_ne_zero_lem_18.2.1
    rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, h_cont_hyp_150, map_mul, map_pow, Polynomial.map_C,
      aevalAeval_C]
    refine mul_ne_zero (pow_ne_zero _ hP) ?_
    rcases η with c | v
    · simp [CoreArithmeticNs1012.coreArithmeticDef_1302]
    · have h_eq_hyp_1562 : (t.coreArithmeticDef_1302 (.inr v)).map (V.value_2 o) = (V.C o).π := hπ o
      rw [coe_mapRingHom, ← derivative_map, h_eq_hyp_1562]
      intro h0
      have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
        (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
      have hD : derivative (V.C o).π = 0 :=
        transcendental_iff.1 ((V.C o).artin_galois_eq_lem_5852 s.σ.polynomial_rings_eq_lem_6236) _ h0
      have := derivative_eq_zero.1 hD
      have := s.β.d_pos
      omega
  have hE : (coreArithmeticDef_2662 _).CombinatoricsGraphNs350.size
      (derivative (t.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * Polynomial.C (derivative (t.coreArithmeticDef_1302 η))) ≤ (jump G)^[14] b :=
    (coreArithmeticDef_2662 _).CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hH (deriv_le_lem_4 hH polynomial_rings_eq_lem_496 t _)
      (hH.up ((coreArithmeticDef_2662 _).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hH ((coreArithmeticDef_2662 _).deriv_coeff_eq_lem_20 hH (deriv_le_lem_18 hH polynomial_rings_eq_lem_496 t η)))
        (by norm_num))
  obtain ⟨U, D, hU, h_exists_hyp_264, hdvd, hD⟩ := (coreArithmeticDef_2662 _).core_arithmetic_exists_lem_730 hH (c := t.polynomial_rings_prop_lem_22 η) hn (s.abs_lt_lem_340 η)
    (t.abs_eq_lem_1458 _) (t.abs_exists_lem_352 η) hρ (hH.up (polynomial_rings_eq_lem_496.model.core_arithmetic_le_lem_2126 hH) (by norm_num))
    (hH.up (polynomial_rings_eq_lem_496.deg_abs_le_lem_2 hH η) (by norm_num)) (hH.up (artin_galois_le_lem_2992 hH polynomial_rings_eq_lem_496 t _) (by norm_num)) hE
    (hH.up (deriv_le_lem_18 hH polynomial_rings_eq_lem_496 t η) (by norm_num)) (nat_deg_le_lem_276 _) (nat_deg_le_lem_276 _) (nat_deg_le_lem_276 _)
  exact ⟨U, D, fun o => hD _ _ (V.value_2 o) _ _ (by rw [h_cont_hyp_150]; exact ((V.C o).schemes_curves_mem_lem_198 _).artin_galois_eq_lem_3658) (coeff_ne_zero_of_val_lem o), hdvd,
    hU, (nat_deg_le_lem_46 D).symm.trans_le h_exists_hyp_264⟩

end ArtinGaloisNs2982

theorem ArtinGaloisNs388.artin_galois_eq_lem_9306 (hG : CoreArithmeticNs3170 G) (hs : s.MatrixLinearNs220) (hb : s.CoreArithmeticNs3446 b)
    (V : ArtinGaloisNs388 hT s d Ω) {U prop_fld_1488 q abs_eq_lem_636 : V.PolynomialRingsNs28} (hU : U * prop_fld_1488 = 1) (hq : q * abs_eq_lem_636 = 1) :
    ∃ t : CoreArithmeticNs1012 s V.PolynomialRingsNs28, t.U = U ∧ t.prop_fld_1488 = prop_fld_1488 ∧ t.q = q ∧ t.abs_eq_lem_636 = abs_eq_lem_636 ∧
      (∀ o, (V.C o).ArtinGaloisNs766 (V.f o) (t.schemesCurvesDef_528 (V.value_2 o))) ∧
      ∀ o, (t.schemesCurvesDef_528 (V.value_2 o)).CoreArithmeticNs3446 (coreArithmeticDef_2662 _) (jump^[2] G b) := by
  classical
  have hH : CoreArithmeticNs3170 (jump G) := hG.abs_le_lem_2052 1
  have polynomial_rings_eq_lem_496 : s.CoreArithmeticNs3446 ((jump G)^[0] b) := hb
  obtain ⟨x, y, SchemesCurvesNs922, w, W, h_norm_lt_hyp_26, h_step_hyp_3848, h_step_hyp_39566, h_cont_hyp_150, hπ, zmodDef_48, hw0, h_step_hyp_44912, h_cont_hyp_88, h_step_hyp_57336⟩ := V.artin_galois_exists_lem_78 hs
  let t₀ : CoreArithmeticNs1012 s V.PolynomialRingsNs28 := ⟨x, y, SchemesCurvesNs922, U, prop_fld_1488, q, abs_eq_lem_636, 0, 0, 0, 0⟩
  choose Uc D hD hUc h_step_hyp_56318 hDs using ArtinGaloisNs2982.deriv_exists_lem_16 hG hb V.toArtinGaloisNs2982 t₀ h_cont_hyp_150 hπ h_step_hyp_3848
  choose l hl hln using fun η => PolynomialRingsNs822.nat_deg_le_lem_40 (D η) (hD η)
  have key : ∀ η, t₀.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η) ∣
      (Polynomial.C (Polynomial.C (t₀.finrankExpDef η)) * t₀.derivAbsDef_16 η * Uc η) *
        (derivative (t₀.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * Polynomial.C (derivative (t₀.coreArithmeticDef_1302 η))) -
      Polynomial.C (Polynomial.C (t₀.finrankExpDef η)) * t₀.derivAbsDef_16 η * Polynomial.C ((D η).comp (t₀.mvpolyPolyDef_630 η)) := fun η => by
    have := (hUc η).mul_left (Polynomial.C (Polynomial.C (t₀.finrankExpDef η)) * t₀.derivAbsDef_16 η)
    convert this using 1
    ring
  let t : CoreArithmeticNs1012 s V.PolynomialRingsNs28 := ⟨x, y, SchemesCurvesNs922, U, prop_fld_1488, q, abs_eq_lem_636,
    fun η => Polynomial.C (Polynomial.C (t₀.finrankExpDef η)) * t₀.derivAbsDef_16 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_eq_hyp_6184 : t.ArtinGaloisNs2492 := ⟨h_norm_lt_hyp_26, h_step_hyp_3848, h_step_hyp_39566, hU, hq, hl, key⟩
  have h_eq_hyp_4600 : ∀ η, (coreArithmeticDef_2662 V.PolynomialRingsNs28).CombinatoricsGraphNs350.size (t.mvpolyPolyMvpolyDef_354 η) ≤ (jump G)^[66] b := fun η =>
    (coreArithmeticDef_2662 _).CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hH
      ((coreArithmeticDef_2662 _).CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hH ((coreArithmeticDef_2662 _).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hH ((coreArithmeticDef_2662 _).core_arithmetic_le_lem_4586 hH (nat_deg_le_lem_276 _)))
        (hH.up (abs_le_lem_2260 hH polynomial_rings_eq_lem_496 t₀ η) (by norm_num)))
      (hH.up (h_step_hyp_56318 η) (by norm_num))
  have hj : ∀ {n : ℕ}, n ≤ (jump G)^[66] b → n ≤ jump^[2] G b := fun h => hG.core_arithmetic_le_lem_1664 (k := 1) (by norm_num) h
  have h_norm_hyp_46 : ∀ η, (D η).natDegree ≤ (jump G)^[66] b := fun η => hH.up (hDs η) (by norm_num)
  refine ⟨t, rfl, rfl, rfl, rfl, fun o => ⟨h_eq_hyp_6184.map (V.value_2 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨w o, hw0 o, fun c c' j => ?_⟩⟩, fun o => ⟨fun _ => nat_deg_le_lem_276 _, fun _ => nat_deg_le_lem_276 _,
      fun _ _ _ => nat_deg_le_lem_276 _, nat_deg_le_lem_276 _, nat_deg_le_lem_276 _, nat_deg_le_lem_276 _, nat_deg_le_lem_276 _,
      fun η => hj ((core_arithmetic_le_lem_6204 (coreArithmeticDef_2662 V.PolynomialRingsNs28) _ _).trans (h_eq_hyp_4600 η)),
      fun η => hj ((core_arithmetic_le_lem_4576 (coreArithmeticDef_2662 V.PolynomialRingsNs28) _ _).trans ((nat_deg_le_lem_46 _).trans_le (h_norm_hyp_46 η))),
      fun η => hj ((core_arithmetic_le_lem_4576 (coreArithmeticDef_2662 V.PolynomialRingsNs28) _ _).trans
        ((nat_deg_le_lem_46 _).trans_le ((hln η).trans (h_norm_hyp_46 η)))),
      fun η => hj (h_norm_hyp_46 η)⟩⟩
  · exact (CoreArithmeticNs1012.core_arithmetic_eq_lem_1166 _ _ c).trans (h_cont_hyp_150 c o)
  · exact (CoreArithmeticNs2576.polynomial_rings_eq_lem_6918 _ _).trans (hπ o)
  · exact funext fun i => zmodDef_48 o i
  · have h := h_step_hyp_57336 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.prop_fld_62, h_step_hyp_44912] at h
    rw [CoreArithmeticNs1012.core_arithmetic_eq_lem_10068]
    exact h
  · have h := h_step_hyp_57336 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.core_arithmetic_eq_lem_5888.ne c' j l hl
    rw [s.σ.prop_fld_1860, h_cont_hyp_88] at h
    rw [CoreArithmeticNs1012.core_arithmetic_eq_lem_10068]
    exact h

end Arithmetic2.CurveReduction
