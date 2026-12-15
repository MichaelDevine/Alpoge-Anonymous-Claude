module
public import Proofs.ArtinGalois.CurveReductionDefsArtinGaloisNs3148
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPoly

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] {σ : WittSubspaceNs8}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.CoreArithmeticStepNs2 → B[X][Y]}

namespace CoreArithmeticNs2576

structure ConvexMeasureConeNs24 (β : CoreArithmeticNs2576 σ) : Prop where
  artin_galois_le_lem_1488 : β.r * β.d ≤ β.m
  le_top : ∀ i e, 4 * β.d + 2 ≤ σ.wt (β.top i e)
  prop_fld_1848 : ∀ i e, 4 * β.d + 4 ≤ σ.wt (β.val_fld_888 i e)

def IsInjNePred {r : ℕ} (ev : ∀ o, B →+* k o) (ξ : ∀ o, K o) (π : B[X]) (a : Fin r → B) : Prop :=
  ∀ o, (Function.Injective fun i => ev o (a i)) ∧ ∀ P : CoreArithmeticNs226 (k o) (K o), P.1 (ξ o) ≤ 1 →
    (∀ i, P.ev (aeval (ξ o) (π.map (ev o))) ≠ ev o (a i)) →
      P.nat_deg_exists_lem (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (P.ev (aeval (ξ o) (π.map (ev o))))) = 1

section Helpers

omit [∀ o, CharZero (k o)]

variable (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (o : Ω)
include h

omit [∀ o, IsAlgClosed (k o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] in
private theorem deriv_ne_zero_lem_28 :
    aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ≠ 0 :=
  (h o).nat_deg_eq_lem_198.deriv_ne_zero_lem_48.2.2

omit [∀ o, IsAlgClosed (k o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] in
private theorem artin_galois_eq_zero_lem_820 {p : B[X][Y]} (hp : G σ.polynomial_rings_eq_lem_6236 ∣ p) :
    aevalAeval (ξ o) (υ o) (p.map (mapRingHom (ev o))) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.map_mul, map_mul, (h o).nat_deg_eq_lem_198.deriv_ne_zero_lem_48.1.aeval_eq_zero, zero_mul]

omit [∀ o, IsAlgClosed (k o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] in
private theorem deriv_eq_lem_854 (w : ℕ) (u : B[X][Y]) :
    aevalAeval (ξ o) (υ o) (u.map (mapRingHom (ev o))) = σ.artinGaloisDef_856 ev ξ υ G o w u *
      (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ w := by
  rw [WittSubspaceNs8.artinGaloisDef_856, WittSubspaceNs8.artinGaloisDef_1272, derivDef_126, ← pow_mul',
    div_mul_cancel₀ _ (pow_ne_zero _ (deriv_ne_zero_lem_28 h o))]

private theorem artin_galois_eq_of_coeff_nat_deg_lem_4 {β : CoreArithmeticNs2576 σ} {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d)
    {a : Fin β.r → B} (ha : IsInjNePred ev ξ π a) :
    ArtinGaloisNs118 (ξ o) (σ.artinGaloisDef_856 ev ξ υ G o 4 (N (σ.s σ.polynomial_rings_eq_lem_6236 0))) (π.map (ev o)) β.d
      (fun i => ev o (a i)) := by
  have hA := h o
  have hc : (π.map (ev o)).coeff β.d = 1 := by rw [coeff_map, hπ, map_one]
  have heq : (π.map (ev o)).natDegree = β.d :=
    le_antisymm (natDegree_map_le.trans hd) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have mvpoly_poly_log_height_exists_lem_14 := (hA.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).combinatorics_graph_eq_lem_4602
  have hx : artinGaloisDef_278 (σ.artinGaloisDef_798 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) σ.polynomial_rings_eq_lem_6236) = ξ o := hA.prop_fld_1428
  rw [hx] at mvpoly_poly_log_height_exists_lem_14
  exact { matrix_linear_le_lem_1288 := hA.finrank_mem_lem_8 ▸ σ.two_le
          IsMvpolyPolyExistsPred114 := hA.nat_deg_eq_lem_198.deriv_ne_zero_lem_48.2.1
          ne_zero := (hA.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).matrix_linear_ne_zero_lem_18.1
          combinatorics_graph_eq_lem_4602 := mvpoly_poly_log_height_exists_lem_14
          discr_log_prime_le_lem := hA.discr_log_prime_le_lem
          monic := by rw [Monic, leadingCoeff, heq, hc]
          natDegree_eq := heq
          pos := β.d_pos
          injective := (ha o).1
          branch := (ha o).2 }

end Helpers

theorem artin_galois_exists_of_coeff_nat_deg_lem (β : CoreArithmeticNs2576 σ) (hβ : β.ConvexMeasureConeNs24) (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (hB : MatrixLinearHelpersNs ev)
    {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : IsInjNePred ev ξ π a) :
    ∃ (η : B[X][Y]) (T D E : Fin β.r → Fin (σ.coreArithmeticDef_362 * β.d) → B[X][Y]) (A : Fin β.r → B[X][Y]),
      σ.IsArtinGaloisMemPred4 ev ξ υ G (σ.wt β.eta) η ∧
      (∀ i e, σ.IsArtinGaloisMemPred4 ev ξ υ G (σ.wt (β.top i e)) (T i e)) ∧
      (∀ i e, σ.IsArtinGaloisMemPred4 ev ξ υ G (σ.wt (β.bot i e)) (D i e)) ∧
      (∀ i e, σ.IsArtinGaloisMemPred4 ev ξ υ G (σ.wt (β.val_fld_888 i e)) (E i e)) ∧
      (∀ i, σ.IsArtinGaloisMemPred4 ev ξ υ G (σ.wt (β.val_fld_4172 i)) (A i)) ∧
      G σ.polynomial_rings_eq_lem_6236 ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.m -
        η * (C (derivative π) * derivative (G σ.polynomial_rings_eq_lem_6236) ^ σ.coreArithmeticDef_362) ∧
      (∀ i e, G σ.polynomial_rings_eq_lem_6236 ∣ C (π - C (a i)) * D i e - T i e * η ^ (e.val + 1)) ∧
      ∀ i, G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.M -
        (C (π - C (a i)) * A i + ∑ e, E i e * (T i e * D i e)) := by
  classical
  have hy := fun o => deriv_ne_zero_lem_28 h o
  have hz : ∀ o, aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362 ≠ 0 :=
    fun o => pow_ne_zero _ (hy o)
  have hS := fun o => artin_galois_eq_of_coeff_nat_deg_lem_4 h o (β := β) hπ hd ha
  have h_step_hyp_7254 := fun o w u => deriv_eq_lem_854 h o w u
  have deriv_coeff_nat_deg_le_lem_6 : ∀ o (w : ℕ), aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^
      (w * σ.coreArithmeticDef_362) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^
        σ.coreArithmeticDef_362) ^ w := fun o w => pow_mul' _ _ _
  have h_mem_hyp_3354 : ∀ o i, aevalAeval (ξ o) (υ o) ((C (π - C (a i))).map (mapRingHom (ev o))) =
      aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)) := by
    intro o i
    simp [Polynomial.map_C]
  have h_eq_hyp_7304 : ∀ o, aevalAeval (ξ o) (υ o) ((C (derivative π)).map (mapRingHom (ev o))) =
      aeval (ξ o) (derivative (π.map (ev o))) := by
    intro o
    simp [Polynomial.map_C, Polynomial.derivative_map]
  have h_eq_hyp_7670 : ∀ o, aevalAeval (ξ o) (υ o) ((derivative (G σ.polynomial_rings_eq_lem_6236) ^ σ.coreArithmeticDef_362).map (mapRingHom (ev o))) =
      aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362 := by
    intro o
    rw [Polynomial.map_pow, map_pow, Polynomial.derivative_map]
  have hP : ∀ o, aevalAeval (ξ o) (υ o) ((∏ i, C (π - C (a i))).map (mapRingHom (ev o))) =
      ∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) := by
    intro o
    rw [Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => h_mem_hyp_3354 o i
  obtain ⟨h_step_hyp_28580, h_step_hyp_5934, h_norm_le_hyp_158⟩ := h.witt_subspace_prop_of_mvpoly_poly_lem_60 hB (J := Unit) (w := fun _ => σ.wt β.eta) (fun _ => σ.matrix_linear_lt_lem_62 _)
    ((∏ i, C (π - C (a i))) * N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.m)
    (fun _ => C (derivative π) * derivative (G σ.polynomial_rings_eq_lem_6236) ^ σ.coreArithmeticDef_362) (fun o => by
      have core_arithmetic_exists_lem_828 := (hS o).poly_deriv_ne_zero_of_mvpoly_lem
      have he := div_mul_cancel₀ ((∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.artinGaloisDef_856 ev ξ υ G o 4 (N (σ.s σ.polynomial_rings_eq_lem_6236 0)) ^ β.m) core_arithmetic_exists_lem_828
      refine ⟨fun _ => (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.artinGaloisDef_856 ev ξ υ G o 4 (N (σ.s σ.polynomial_rings_eq_lem_6236 0)) ^ β.m / aeval (ξ o) (derivative (π.map (ev o))),
        fun _ => ((hS o).artin_galois_ne_zero_of_deriv_prod_lem hβ.artin_galois_le_lem_1488 β.prop_fld_1804 he).2.1, ?_⟩
      have e1 := β.prop_fld_1804
      have h_step_hyp_11988 : (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^
          (4 * β.m) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^
            σ.coreArithmeticDef_362) ^ σ.wt β.eta * aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^
            σ.coreArithmeticDef_362 := by rw [← e1, pow_succ]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, h_step_hyp_7254 o 4, Polynomial.map_mul, map_mul, h_eq_hyp_7304,
        h_eq_hyp_7670, deriv_coeff_nat_deg_le_lem_6, mul_pow, ← pow_mul, h_step_hyp_11988]
      linear_combination (-((aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362))) * he)
  have h_step_hyp_5700 : ∀ o, σ.artinGaloisDef_856 ev ξ υ G o (σ.wt β.eta) (h_step_hyp_28580 ()) * aeval (ξ o) (derivative (π.map (ev o))) = (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) * σ.artinGaloisDef_856 ev ξ υ G o 4 (N (σ.s σ.polynomial_rings_eq_lem_6236 0)) ^ β.m := by
    intro o
    have h0 := artin_galois_eq_zero_lem_820 h o h_norm_le_hyp_158
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    rw [Polynomial.map_sub, map_sub, Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, h_step_hyp_7254 o 4,
      Polynomial.map_mul, map_mul, Polynomial.map_mul, map_mul, h_eq_hyp_7304, h_eq_hyp_7670, h_step_hyp_7254 o (σ.wt β.eta), mul_pow, ← pow_mul,
      ← β.prop_fld_1804, pow_succ] at h0
    have coeff_ne_zero_of_val_lem : (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz o)) (hz o)
    refine mul_right_cancel₀ coeff_ne_zero_of_val_lem ?_
    linear_combination -h0
  have hE := fun o => (hS o).artin_galois_ne_zero_of_deriv_prod_lem hβ.artin_galois_le_lem_1488 β.prop_fld_1804 (h_step_hyp_5700 o)
  have hfac : ∀ i (e : Fin (σ.coreArithmeticDef_362 * β.d)), ∃ u : Bool → B[X][Y],
      (∀ j, σ.IsArtinGaloisMemPred4 ev ξ υ G (bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (u j)) ∧
      G σ.polynomial_rings_eq_lem_6236 ∣ ∑ j, (bif j then -h_step_hyp_28580 () ^ (e.val + 1) else C (π - C (a i))) * u j ∧
      ∀ o, ∀ Q ∈ {Q : CoreArithmeticNs226 (k o) (K o) | Q.nat_deg_exists_lem (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1},
        ArtinGaloisNs998 ((σ.wt (β.top i e) : ℤ) • submoduleSuppDef (k o) (ξ o)) (σ.artinGaloisDef_856 ev ξ υ G o (σ.wt (β.top i e)) (u true))
          Q := by
    intro i e
    refine h.artin_galois_prop_of_deriv_card_lem hB (J := Bool)
      (w := fun j => bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (fun j => by cases j <;> exact σ.matrix_linear_lt_lem_62 _)
      (fun j => bif j then -h_step_hyp_28580 () ^ (e.val + 1) else C (π - C (a i))) true (σ.coreArithmeticDef_362 * β.d)
      (fun o => {Q : CoreArithmeticNs226 (k o) (K o) | Q.nat_deg_exists_lem (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1}) (fun o => ?_) (fun o Q hQ => ?_)
    · obtain ⟨coeff_ne_zero_of_val_lem, -, -, hfin, hcard⟩ := (hS o).abs_le_lem_6 (ev o (a i))
      rw [(h o).finrank_mem_lem_8] at hcard
      let f : {Q : CoreArithmeticNs226 (k o) (K o) | Q.nat_deg_exists_lem (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1} →
          {P : CoreArithmeticNs226 (k o) (K o) // P.1 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) < 1} :=
        fun Q => ⟨Q.1, (CoreArithmeticNs226.val_lt_lem_2 _ coeff_ne_zero_of_val_lem).1 (by rw [Q.2]; positivity)⟩
      have hf : Function.Injective f := fun Q Q' h_step_hyp_2524 => Subtype.ext (by have := congrArg Subtype.val h_step_hyp_2524; exact this)
      exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hcard⟩
    · have hQ' : Q.nat_deg_exists_lem (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = ((e.val + 1 : ℕ) : ℤ) := by push_cast; exact hQ
      obtain ⟨T, hT, D, hD, val_fld_256, h_step_hyp_55312⟩ := (hS o).factor_zeros_in_closed_ball (hE o).1 (hE o).2.1 i
        (fun P hP => (hE o).2.2 P i hP) (hβ.le_top i e) hQ' (Nat.succ_pos _)
      refine ⟨fun j => bif j then T else D, fun j => ?_, ?_, h_step_hyp_55312⟩
      · cases j
        · simp only [Bool.cond_false]
          rw [β.submodule_eq_zero_of_abs_lem]
          exact hD
        · exact hT
      · rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        rw [Polynomial.map_neg, map_neg, Polynomial.map_pow, map_pow, h_step_hyp_7254 o (σ.wt β.eta), h_mem_hyp_3354, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6,
          β.submodule_eq_zero_of_abs_lem]
        linear_combination ((aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362)        ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt β.eta) ^ (e.val + 1)) * val_fld_256
  choose IsMvpolyPolyMatrixExistsPred80 huF h_eq_hyp_4166 h_step_hyp_15214 using hfac
  have h_step_hyp_41834 : ∀ o i e, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) * σ.artinGaloisDef_856 ev ξ υ G o (σ.wt (β.bot i e)) (IsMvpolyPolyMatrixExistsPred80 i e false) = σ.artinGaloisDef_856 ev ξ υ G o (σ.wt (β.top i e)) (IsMvpolyPolyMatrixExistsPred80 i e true) * σ.artinGaloisDef_856 ev ξ υ G o (σ.wt β.eta) (h_step_hyp_28580 ()) ^ (e.val + 1) := by
    intro o i e
    have h0 := artin_galois_eq_zero_lem_820 h o (h_eq_hyp_4166 i e)
    rw [Fintype.sum_bool] at h0
    simp only [Bool.cond_true, Bool.cond_false, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, map_add, map_mul, map_neg, map_pow] at h0
    rw [h_step_hyp_7254 o (σ.wt β.eta) (h_step_hyp_28580 ()), h_step_hyp_7254 o (σ.wt (β.top i e)) (IsMvpolyPolyMatrixExistsPred80 i e true),
      h_step_hyp_7254 o (σ.wt (β.bot i e)) (IsMvpolyPolyMatrixExistsPred80 i e false), h_mem_hyp_3354] at h0
    have hb' : (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt (β.bot i e) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt β.eta) ^ (e.val + 1) := by
      rw [β.submodule_eq_zero_of_abs_lem]
      ring
    rw [hb'] at h0
    have hK : (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ σ.wt β.eta) ^ (e.val + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hz o)) (pow_ne_zero _ (pow_ne_zero _ (hz o)))
    refine mul_right_cancel₀ hK ?_
    linear_combination h0
  have h_step_hyp_22856 : ∀ i, ∃ u : Option (Fin (σ.coreArithmeticDef_362 * β.d)) → B[X][Y],
      (∀ j, σ.IsArtinGaloisMemPred4 ev ξ υ G (Option.elim j (σ.wt (β.val_fld_4172 i)) fun e => σ.wt (β.val_fld_888 i e)) (u j)) ∧
      G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.M -
        ∑ j, (Option.elim j (C (π - C (a i))) fun e => IsMvpolyPolyMatrixExistsPred80 i e true * IsMvpolyPolyMatrixExistsPred80 i e false) * u j := by
    intro i
    refine h.witt_subspace_prop_of_mvpoly_poly_lem_60 hB (w := fun j => Option.elim j (σ.wt (β.val_fld_4172 i)) fun e => σ.wt (β.val_fld_888 i e))
      (fun j => by cases j <;> exact σ.matrix_linear_lt_lem_62 _) _ _ (fun o => ?_)
    obtain ⟨α, hα, b, hb, hbz⟩ := (hS o).coeff_sum_eq_zero_of_nat_deg_lem_2 (hE o).1 i (fun P hP => (hE o).2.2 P i hP)
      (c := σ.coreArithmeticDef_362 * β.d) (M := β.M) (by rw [(h o).finrank_mem_lem_8]; rfl)
      (v := fun e => σ.wt (β.top i e)) (b := fun e => σ.wt (β.val_fld_888 i e))
      (T := fun e => σ.artinGaloisDef_856 ev ξ υ G o (σ.wt (β.top i e)) (IsMvpolyPolyMatrixExistsPred80 i e true)) (D := fun e => σ.artinGaloisDef_856 ev ξ υ G o (σ.wt (β.bot i e)) (IsMvpolyPolyMatrixExistsPred80 i e false))
      (fun e => (huF i e true).2 o) (fun e => by rw [← β.submodule_eq_zero_of_abs_lem]; exact (huF i e false).2 o)
      (fun e => h_step_hyp_41834 o i e) (fun e Q hQ => h_step_hyp_15214 i e o Q hQ) (fun e => hβ.prop_fld_1848 i e)
      (fun e => by rw [← β.submodule_eq_zero_of_abs_lem]; exact β.prop_fld_14 i e)
    refine ⟨fun j => Option.elim j α b, fun j => ?_, ?_⟩
    · cases j
      · simp only [Option.elim]
        rw [β.prop_fld_124]
        exact hα
      · exact hb _
    · have hsum : ∀ e : Fin (σ.coreArithmeticDef_362 * β.d),
          aevalAeval (ξ o) (υ o) ((IsMvpolyPolyMatrixExistsPred80 i e true * IsMvpolyPolyMatrixExistsPred80 i e false).map (mapRingHom (ev o))) *
            (b e * aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^
              (σ.wt (β.val_fld_888 i e) * σ.coreArithmeticDef_362)) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ (4 * β.M) * (b e * (σ.artinGaloisDef_856 ev ξ υ G o (σ.wt (β.top i e)) (IsMvpolyPolyMatrixExistsPred80 i e true) * σ.artinGaloisDef_856 ev ξ υ G o (σ.wt (β.bot i e)) (IsMvpolyPolyMatrixExistsPred80 i e false))) := by
        intro e
        rw [Polynomial.map_mul, map_mul, h_step_hyp_7254 o (σ.wt (β.top i e)), h_step_hyp_7254 o (σ.wt (β.bot i e)), deriv_coeff_nat_deg_le_lem_6,
          ← β.prop_fld_14 i e]
        ring
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [Finset.sum_congr rfl fun e _ => hsum e, ← Finset.mul_sum, Polynomial.map_pow, map_pow,
        h_step_hyp_7254 o 4, h_mem_hyp_3354, deriv_coeff_nat_deg_le_lem_6, β.prop_fld_124]
      linear_combination (aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ σ.coreArithmeticDef_362) ^ (4 * β.M) * hbz
  choose h_eq_hyp_9048 huB h_step_hyp_38314 using h_step_hyp_22856
  refine ⟨h_step_hyp_28580 (), fun i e => IsMvpolyPolyMatrixExistsPred80 i e true, fun i e => IsMvpolyPolyMatrixExistsPred80 i e false, fun i e => h_eq_hyp_9048 i (some e), fun i => h_eq_hyp_9048 i none,
    h_step_hyp_5934 (), fun i e => huF i e true, fun i e => huF i e false, fun i e => huB i (some e), fun i => huB i none,
    ?_, fun i e => ?_, fun i => ?_⟩
  · convert h_norm_le_hyp_158 using 2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · convert h_eq_hyp_4166 i e using 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    ring
  · have h1 := h_step_hyp_38314 i
    rw [Fintype.sum_option] at h1
    simp only [Option.elim] at h1
    convert h1 using 3
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end CoreArithmeticNs2576

end Arithmetic2.CurveReduction
