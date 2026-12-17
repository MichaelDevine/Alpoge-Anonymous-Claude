module
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix11
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe14

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, aux_sym_6047 (k o) (K o)] {σ : AuxNs38}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.aux_sym_4509 → B[X][Y]}

namespace AuxNs4401

structure AuxNs6177 (β : AuxNs4401 σ) : Prop where
  aux_sym_4744 : β.r * β.d ≤ β.m
  le_top : ∀ i e, 4 * β.d + 2 ≤ σ.wt (β.top i e)
  fld_2336 : ∀ i e, 4 * β.d + 4 ≤ σ.wt (β.fld_410 i e)

def polyRingHomAlgHomDef_2 {r : ℕ} (ev : ∀ o, B →+* k o) (ξ : ∀ o, K o) (π : B[X]) (a : Fin r → B) : Prop :=
  ∀ o, (Function.Injective fun i => ev o (a i)) ∧ ∀ P : aux_sym_360 (k o) (K o), P.1 (ξ o) ≤ 1 →
    (∀ i, P.ev (aeval (ξ o) (π.map (ev o))) ≠ ev o (a i)) →
      P.aux_sym_61 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (P.ev (aeval (ξ o) (π.map (ev o))))) = 1

section Helpers

omit [∀ o, CharZero (k o)]

variable (h : σ.AuxNs6811 ev ξ υ G N) (o : Ω)
include h

omit [∀ o, IsAlgClosed (k o)] [∀ o, aux_sym_6047 (k o) (K o)] in
private theorem aux_ne_zero_lem_620 :
    aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ≠ 0 :=
  (h o).aux_lem_30649.aux_ne_zero_lem_912.2.2

omit [∀ o, IsAlgClosed (k o)] [∀ o, aux_sym_6047 (k o) (K o)] in
private theorem eq_zero_of_poly_lem_37 {p : B[X][Y]} (hp : G σ.aux_decl_918 ∣ p) :
    aevalAeval (ξ o) (υ o) (p.map (mapRingHom (ev o))) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.map_mul, map_mul, (h o).aux_lem_30649.aux_ne_zero_lem_912.1.aeval_eq_zero, zero_mul]

omit [∀ o, IsAlgClosed (k o)] [∀ o, aux_sym_6047 (k o) (K o)] in
private theorem eq_of_poly_lem_300 (w : ℕ) (u : B[X][Y]) :
    aevalAeval (ξ o) (υ o) (u.map (mapRingHom (ev o))) = σ.polyDef_112 ev ξ υ G o w u *
      (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ w := by
  rw [AuxNs38.polyDef_112, AuxNs38.polyDef_167, aux_sym_10157, ← pow_mul',
    div_mul_cancel₀ _ (pow_ne_zero _ (aux_ne_zero_lem_620 h o))]

private theorem of_poly_coeff_lem_15 {β : AuxNs4401 σ} {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d)
    {a : Fin β.r → B} (ha : polyRingHomAlgHomDef_2 ev ξ π a) :
    AuxNs538 (ξ o) (σ.polyDef_112 ev ξ υ G o 4 (N (σ.s σ.aux_decl_918 0))) (π.map (ev o)) β.d
      (fun i => ev o (a i)) := by
  have hA := h o
  have hc : (π.map (ev o)).coeff β.d = 1 := by rw [coeff_map, hπ, map_one]
  have heq : (π.map (ev o)).natDegree = β.d :=
    le_antisymm (natDegree_map_le.trans hd) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have aux_sym_10215 := (hA.aux_sym_7565 σ.aux_decl_918).aux_sym_8112
  have hx : auxDef_2065 (σ.auxDef_6814 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) σ.aux_decl_918) = ξ o := hA.fld_1807
  rw [hx] at aux_sym_10215
  exact { aux_sym_5899 := hA.aux_sym_9579 ▸ σ.two_le
          aux_sym_4098 := hA.aux_lem_30649.aux_ne_zero_lem_912.2.1
          ne_zero := (hA.aux_sym_7565 σ.aux_decl_918).aux_sym_356.1
          aux_sym_8112 := aux_sym_10215
          aux_sym_6812 := hA.aux_sym_6812
          monic := by rw [Monic, leadingCoeff, heq, hc]
          natDegree_eq := heq
          pos := β.d_pos
          injective := (ha o).1
          branch := (ha o).2 }

end Helpers

theorem of_poly_lem_241 (β : AuxNs4401 σ) (hβ : β.AuxNs6177) (h : σ.AuxNs6811 ev ξ υ G N) (hB : AuxNs52 ev)
    {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : polyRingHomAlgHomDef_2 ev ξ π a) :
    ∃ (η : B[X][Y]) (T D E : Fin β.r → Fin (σ.auxDef_1669 * β.d) → B[X][Y]) (A : Fin β.r → B[X][Y]),
      σ.polyDef_25 ev ξ υ G (σ.wt β.eta) η ∧
      (∀ i e, σ.polyDef_25 ev ξ υ G (σ.wt (β.top i e)) (T i e)) ∧
      (∀ i e, σ.polyDef_25 ev ξ υ G (σ.wt (β.bot i e)) (D i e)) ∧
      (∀ i e, σ.polyDef_25 ev ξ υ G (σ.wt (β.fld_410 i e)) (E i e)) ∧
      (∀ i, σ.polyDef_25 ev ξ υ G (σ.wt (β.fld_1839 i)) (A i)) ∧
      G σ.aux_decl_918 ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.aux_decl_918 0) ^ β.m -
        η * (C (derivative π) * derivative (G σ.aux_decl_918) ^ σ.auxDef_1669) ∧
      (∀ i e, G σ.aux_decl_918 ∣ C (π - C (a i)) * D i e - T i e * η ^ (e.val + 1)) ∧
      ∀ i, G σ.aux_decl_918 ∣ N (σ.s σ.aux_decl_918 0) ^ β.M -
        (C (π - C (a i)) * A i + ∑ e, E i e * (T i e * D i e)) := by
  classical
  have hy := fun o => aux_ne_zero_lem_620 h o
  have hz : ∀ o, aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669 ≠ 0 :=
    fun o => pow_ne_zero _ (hy o)
  have hS := fun o => of_poly_coeff_lem_15 h o (β := β) hπ hd ha
  have h_step_6366 := fun o w u => eq_of_poly_lem_300 h o w u
  have aux_sym_5406 : ∀ o (w : ℕ), aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^
      (w * σ.auxDef_1669) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^
        σ.auxDef_1669) ^ w := fun o w => pow_mul' _ _ _
  have h_step_43722 : ∀ o i, aevalAeval (ξ o) (υ o) ((C (π - C (a i))).map (mapRingHom (ev o))) =
      aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)) := by
    intro o i
    simp [Polynomial.map_C]
  have h_step_41877 : ∀ o, aevalAeval (ξ o) (υ o) ((C (derivative π)).map (mapRingHom (ev o))) =
      aeval (ξ o) (derivative (π.map (ev o))) := by
    intro o
    simp [Polynomial.map_C, Polynomial.derivative_map]
  have h_step_43943 : ∀ o, aevalAeval (ξ o) (υ o) ((derivative (G σ.aux_decl_918) ^ σ.auxDef_1669).map (mapRingHom (ev o))) =
      aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669 := by
    intro o
    rw [Polynomial.map_pow, map_pow, Polynomial.derivative_map]
  have hP : ∀ o, aevalAeval (ξ o) (υ o) ((∏ i, C (π - C (a i))).map (mapRingHom (ev o))) =
      ∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) := by
    intro o
    rw [Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => h_step_43722 o i
  obtain ⟨h_step_25261, h_step_5192, h_step_51641⟩ := h.aux_lem_5800 hB (J := Unit) (w := fun _ => σ.wt β.eta) (fun _ => σ.aux_sym_1698 _)
    ((∏ i, C (π - C (a i))) * N (σ.s σ.aux_decl_918 0) ^ β.m)
    (fun _ => C (derivative π) * derivative (G σ.aux_decl_918) ^ σ.auxDef_1669) (fun o => by
      have aux_sym_6653 := (hS o).aux_ne_zero_lem_14
      have he := div_mul_cancel₀ ((∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.polyDef_112 ev ξ υ G o 4 (N (σ.s σ.aux_decl_918 0)) ^ β.m) aux_sym_6653
      refine ⟨fun _ => (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.polyDef_112 ev ξ υ G o 4 (N (σ.s σ.aux_decl_918 0)) ^ β.m / aeval (ξ o) (derivative (π.map (ev o))),
        fun _ => ((hS o).alg_hom_aeval_ne_zero_of_prod_lem hβ.aux_sym_4744 β.fld_2286 he).2.1, ?_⟩
      have e1 := β.fld_2286
      have h_step_10556 : (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^
          (4 * β.m) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^
            σ.auxDef_1669) ^ σ.wt β.eta * aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^
            σ.auxDef_1669 := by rw [← e1, pow_succ]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, h_step_6366 o 4, Polynomial.map_mul, map_mul, h_step_41877,
        h_step_43943, aux_sym_5406, mul_pow, ← pow_mul, h_step_10556]
      linear_combination (-((aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669))) * he)
  have h_step_4986 : ∀ o, σ.polyDef_112 ev ξ υ G o (σ.wt β.eta) (h_step_25261 ()) * aeval (ξ o) (derivative (π.map (ev o))) = (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) * σ.polyDef_112 ev ξ υ G o 4 (N (σ.s σ.aux_decl_918 0)) ^ β.m := by
    intro o
    have h0 := eq_zero_of_poly_lem_37 h o h_step_51641
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    rw [Polynomial.map_sub, map_sub, Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, h_step_6366 o 4,
      Polynomial.map_mul, map_mul, Polynomial.map_mul, map_mul, h_step_41877, h_step_43943, h_step_6366 o (σ.wt β.eta), mul_pow, ← pow_mul,
      ← β.fld_2286, pow_succ] at h0
    have aux_sym_8036 : (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz o)) (hz o)
    refine mul_right_cancel₀ aux_sym_8036 ?_
    linear_combination -h0
  have hE := fun o => (hS o).alg_hom_aeval_ne_zero_of_prod_lem hβ.aux_sym_4744 β.fld_2286 (h_step_4986 o)
  have hfac : ∀ i (e : Fin (σ.auxDef_1669 * β.d)), ∃ u : Bool → B[X][Y],
      (∀ j, σ.polyDef_25 ev ξ υ G (bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (u j)) ∧
      G σ.aux_decl_918 ∣ ∑ j, (bif j then -h_step_25261 () ^ (e.val + 1) else C (π - C (a i))) * u j ∧
      ∀ o, ∀ Q ∈ {Q : aux_sym_360 (k o) (K o) | Q.aux_sym_61 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1},
        AuxNs2323 ((σ.wt (β.top i e) : ℤ) • aux_sym_10661 (k o) (ξ o)) (σ.polyDef_112 ev ξ υ G o (σ.wt (β.top i e)) (u true))
          Q := by
    intro i e
    refine h.poly_sum_mem_of_card_lem hB (J := Bool)
      (w := fun j => bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (fun j => by cases j <;> exact σ.aux_sym_1698 _)
      (fun j => bif j then -h_step_25261 () ^ (e.val + 1) else C (π - C (a i))) true (σ.auxDef_1669 * β.d)
      (fun o => {Q : aux_sym_360 (k o) (K o) | Q.aux_sym_61 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1}) (fun o => ?_) (fun o Q hQ => ?_)
    · obtain ⟨aux_sym_8036, -, -, hfin, hcard⟩ := (hS o).aux_sym_124 (ev o (a i))
      rw [(h o).aux_sym_9579] at hcard
      let f : {Q : aux_sym_360 (k o) (K o) | Q.aux_sym_61 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1} →
          {P : aux_sym_360 (k o) (K o) // P.1 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) < 1} :=
        fun Q => ⟨Q.1, (aux_sym_360.aux_lem_281 _ aux_sym_8036).1 (by rw [Q.2]; positivity)⟩
      have hf : Function.Injective f := fun Q Q' h_step_2166 => Subtype.ext (by have := congrArg Subtype.val h_step_2166; exact this)
      exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hcard⟩
    · have hQ' : Q.aux_sym_61 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = ((e.val + 1 : ℕ) : ℤ) := by push_cast; exact hQ
      obtain ⟨T, hT, D, hD, aux_sym_812, h_step_48976⟩ := (hS o).aux_lem_6728 (hE o).1 (hE o).2.1 i
        (fun P hP => (hE o).2.2 P i hP) (hβ.le_top i e) hQ' (Nat.succ_pos _)
      refine ⟨fun j => bif j then T else D, fun j => ?_, ?_, h_step_48976⟩
      · cases j
        · simp only [Bool.cond_false]
          rw [β.aux_sym_10379]
          exact hD
        · exact hT
      · rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        rw [Polynomial.map_neg, map_neg, Polynomial.map_pow, map_pow, h_step_6366 o (σ.wt β.eta), h_step_43722, aux_sym_5406, aux_sym_5406,
          β.aux_sym_10379]
        linear_combination ((aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669)        ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt β.eta) ^ (e.val + 1)) * aux_sym_812
  choose aux_sym_6147 huF h_step_23571 h_step_13438 using hfac
  have h_step_36915 : ∀ o i e, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) * σ.polyDef_112 ev ξ υ G o (σ.wt (β.bot i e)) (aux_sym_6147 i e false) = σ.polyDef_112 ev ξ υ G o (σ.wt (β.top i e)) (aux_sym_6147 i e true) * σ.polyDef_112 ev ξ υ G o (σ.wt β.eta) (h_step_25261 ()) ^ (e.val + 1) := by
    intro o i e
    have h0 := eq_zero_of_poly_lem_37 h o (h_step_23571 i e)
    rw [Fintype.sum_bool] at h0
    simp only [Bool.cond_true, Bool.cond_false, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, map_add, map_mul, map_neg, map_pow] at h0
    rw [h_step_6366 o (σ.wt β.eta) (h_step_25261 ()), h_step_6366 o (σ.wt (β.top i e)) (aux_sym_6147 i e true),
      h_step_6366 o (σ.wt (β.bot i e)) (aux_sym_6147 i e false), h_step_43722] at h0
    have hb' : (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt (β.bot i e) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt β.eta) ^ (e.val + 1) := by
      rw [β.aux_sym_10379]
      ring
    rw [hb'] at h0
    have hK : (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ σ.wt β.eta) ^ (e.val + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hz o)) (pow_ne_zero _ (pow_ne_zero _ (hz o)))
    refine mul_right_cancel₀ hK ?_
    linear_combination h0
  have h_step_20222 : ∀ i, ∃ u : Option (Fin (σ.auxDef_1669 * β.d)) → B[X][Y],
      (∀ j, σ.polyDef_25 ev ξ υ G (Option.elim j (σ.wt (β.fld_1839 i)) fun e => σ.wt (β.fld_410 i e)) (u j)) ∧
      G σ.aux_decl_918 ∣ N (σ.s σ.aux_decl_918 0) ^ β.M -
        ∑ j, (Option.elim j (C (π - C (a i))) fun e => aux_sym_6147 i e true * aux_sym_6147 i e false) * u j := by
    intro i
    refine h.aux_lem_5800 hB (w := fun j => Option.elim j (σ.wt (β.fld_1839 i)) fun e => σ.wt (β.fld_410 i e))
      (fun j => by cases j <;> exact σ.aux_sym_1698 _) _ _ (fun o => ?_)
    obtain ⟨α, hα, b, hb, hbz⟩ := (hS o).aux_sym_7186 (hE o).1 i (fun P hP => (hE o).2.2 P i hP)
      (c := σ.auxDef_1669 * β.d) (M := β.M) (by rw [(h o).aux_sym_9579]; rfl)
      (v := fun e => σ.wt (β.top i e)) (b := fun e => σ.wt (β.fld_410 i e))
      (T := fun e => σ.polyDef_112 ev ξ υ G o (σ.wt (β.top i e)) (aux_sym_6147 i e true)) (D := fun e => σ.polyDef_112 ev ξ υ G o (σ.wt (β.bot i e)) (aux_sym_6147 i e false))
      (fun e => (huF i e true).2 o) (fun e => by rw [← β.aux_sym_10379]; exact (huF i e false).2 o)
      (fun e => h_step_36915 o i e) (fun e Q hQ => h_step_13438 i e o Q hQ) (fun e => hβ.fld_2336 i e)
      (fun e => by rw [← β.aux_sym_10379]; exact β.fld_21 i e)
    refine ⟨fun j => Option.elim j α b, fun j => ?_, ?_⟩
    · cases j
      · simp only [Option.elim]
        rw [β.fld_136]
        exact hα
      · exact hb _
    · have hsum : ∀ e : Fin (σ.auxDef_1669 * β.d),
          aevalAeval (ξ o) (υ o) ((aux_sym_6147 i e true * aux_sym_6147 i e false).map (mapRingHom (ev o))) *
            (b e * aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^
              (σ.wt (β.fld_410 i e) * σ.auxDef_1669)) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ (4 * β.M) * (b e * (σ.polyDef_112 ev ξ υ G o (σ.wt (β.top i e)) (aux_sym_6147 i e true) * σ.polyDef_112 ev ξ υ G o (σ.wt (β.bot i e)) (aux_sym_6147 i e false))) := by
        intro e
        rw [Polynomial.map_mul, map_mul, h_step_6366 o (σ.wt (β.top i e)), h_step_6366 o (σ.wt (β.bot i e)), aux_sym_5406,
          ← β.fld_21 i e]
        ring
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [Finset.sum_congr rfl fun e _ => hsum e, ← Finset.mul_sum, Polynomial.map_pow, map_pow,
        h_step_6366 o 4, h_step_43722, aux_sym_5406, β.fld_136]
      linear_combination (aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ σ.auxDef_1669) ^ (4 * β.M) * hbz
  choose h_step_51756 huB h_step_33835 using h_step_20222
  refine ⟨h_step_25261 (), fun i e => aux_sym_6147 i e true, fun i e => aux_sym_6147 i e false, fun i e => h_step_51756 i (some e), fun i => h_step_51756 i none,
    h_step_5192 (), fun i e => huF i e true, fun i e => huF i e false, fun i e => huB i (some e), fun i => huB i none,
    ?_, fun i e => ?_, fun i => ?_⟩
  · convert h_step_51641 using 2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · convert h_step_23571 i e using 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    ring
  · have h1 := h_step_33835 i
    rw [Fintype.sum_option] at h1
    simp only [Option.elim] at h1
    convert h1 using 3
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end AuxNs4401

end aux_sym_5167.aux_sym_3096
