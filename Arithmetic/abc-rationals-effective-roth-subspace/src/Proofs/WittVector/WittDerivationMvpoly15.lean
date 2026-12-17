import Proofs.WittVector.WittMvpolyPolyEq34
import Proofs.MvPolynomial.MvpolyEq4
import Proofs.WittVector.WittDerivationMvpolyEq6
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq14

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem aux_lem_9765 {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra aux_sym_8036
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact aux_sym_8036 (by rw [← hu, aux_eq_lem_8657]; exact h hu0)

private theorem of_mvpoly_lem_330 {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (aux_sym_9140 a j : ℤ)) e) :
    (aux_decl_236 K h).IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) e := by
  have hw : (fun v => (aux_sym_9031 a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (aux_sym_9140 a j : ℤ) := by
    funext j
    simp [aux_sym_9031]
  exact aux_lem_9765 (hw ▸ hh)

private theorem mvpoly_lem_276 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (aux_decl_236 K h) =
      aux_decl_236 K (MvPolynomial.pderiv i h) := by
  unfold aux_decl_236
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem mvpoly_eq_zero_lem_47 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (aux_decl_236 K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [aux_decl_236]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [aux_decl_236, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem mvpoly_eq_lem_192 (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    derivationMvpolyDef_3 p K (aux_decl_236 K h) = aux_decl_236 K (MvPolynomial.pderiv 1 h) := by
  rw [mvpoly_eq_lem_37, mvpoly_lem_276, mvpoly_eq_zero_lem_47, mul_zero, sub_zero]

private theorem mvpoly_sum_eq_lem_4 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_step_21744 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    derivationMvpolyDef_3 p K (∑ j, aux_decl_236 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      aux_decl_236 K C0) = -(aux_decl_236 K f ^ (p - 1) * derivationMvpolyDef_3 p K (aux_decl_236 K f)) := by
  have aux_sym_5406 (u : mvpolyDef_105 K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [mvpoly_eq_lem_192, mvpoly_eq_lem_37]
  simp only [map_add, Derivation.leibniz, mvpoly_lem_276, mvpoly_eq_zero_lem_47, h_step_21744,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, aux_sym_5406]
  simp [aux_decl_236]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem coeff_eq_zero_lem_35 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  coeff_eq_zero_lem_59 hG hi

private theorem mvpoly_eval_eq_lem_5 {φ : aux_sym_5167.D.AuxStruct153 K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (finsupp_eq_lem_137 d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem mvpoly_eval_of_coeff_lem_2 {H : (aux_sym_5167.D.AuxStruct153 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [mvpoly_eval_eq_lem_5 hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem mvpoly_poly_lem_45 (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem mvpoly_eval_eq_lem_43 (Δ : aux_sym_5167.D.AuxStruct153 K) (t0 : K) : (mvpolyPolyAevalDef_6 Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (mvpoly_poly_lem_45 t0) Δ

private theorem mvpoly_eval_eq_lem_22 (H : (aux_sym_5167.D.AuxStruct153 K)[X]) (t0 s0 : K) :
    polyEvalDef_24 (aux_sym_3584 H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [polyEvalDef_24, aux_sym_3584, eval_map, ← coe_evalRingHom, hom_eval₂, mvpoly_poly_lem_45,
    coe_evalRingHom, eval_C]

private theorem mvpoly_eval_lem_9 (ξ : Fin 3 × Fin 2 → K) (H : (aux_sym_5167.D.AuxStruct153 K)[X]) :
    MvPolynomial.eval ξ (aux_decl_236 K (mvpolyEvalDef_25 H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [aux_decl_236, MvPolynomial.eval_rename, mvpolyEvalDef_25, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem mvpoly_eq_zero_lem_6 (c : aux_sym_5167.D.AuxStruct153 K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem mvpoly_eq_lem_205 (H : (aux_sym_5167.D.AuxStruct153 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvpolyEvalDef_25 H) = mvpolyEvalDef_25 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mvpolyEvalDef_25, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [mvpolyEvalDef_25, mvpolyEvalDef_25, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_eq_zero_lem_6, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem mvpoly_eval_ne_zero_of_witt_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : AuxNs5571 p K a N aux_sym_5668 C0)
    (hw : (mvpolyEvalDef_25 aux_sym_5668).IsWeightedHomogeneous (aux_sym_9140 a) (a * N))
    (hA : PolyNormStruct p a N (aux_sym_3584 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))) b
      (mvpolyPolyAevalDef C0)
      (mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef)) (derivative
        (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))))
    (hΔ : (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef)) (derivative (aux_sym_5668.map
      (MvPolynomial.map wittRingHomPrimeDef)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    derivationMvpolyDef_3 p K (wittMvpolyPrimeDef_53 p K aux_sym_5668 1) = -(aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map
      (MvPolynomial.map wittRingHomPrimeDef))) ^ (p - 1) *
      derivationMvpolyDef_3 p K (aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))) ∧
    (derivationMvpolyDef_3 p K (aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map
      (MvPolynomial.map wittRingHomPrimeDef))))).IsWeightedHomogeneous
      (aux_sym_9031 a p) (a * (N - 1)) ∧
    (aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map
      (MvPolynomial.map wittRingHomPrimeDef)))).IsWeightedHomogeneous (aux_sym_9031 a p) (a * N) ∧
    (wittMvpolyPrimeDef_53 p K aux_sym_5668 1).IsWeightedHomogeneous (aux_sym_9031 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map
      (MvPolynomial.map wittRingHomPrimeDef)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map
        (MvPolynomial.map wittRingHomPrimeDef)) (derivative (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))
          ≠ 0 →
      polyEvalDef_24 (aux_sym_3584 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef)) (derivative
        (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (derivationMvpolyDef_3 p K (aux_decl_236 K (mvpolyEvalDef_25 (aux_sym_5668.map
        (MvPolynomial.map wittRingHomPrimeDef))))) ≠ 0) := by
  set G := aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef)
  obtain ⟨_, _, _, hD⟩ := hL.fld_1877
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.fld_2949
  have aux_sym_1276 := mvpoly_eq_of_ring_hom_lem_5 (wittRingHomPrimeDef (p := p) (K := K)) aux_sym_5668
  have hf : (MvPolynomial.map wittRingHomPrimeDef (mvpolyEvalDef_25 aux_sym_5668)).IsWeightedHomogeneous
      (fun j => (aux_sym_9140 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (iff_of_mvpoly_lem_34 _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have aux_sym_6200 : wittMvpolyPrimeDef_53 p K aux_sym_5668 1 = ∑ j, aux_decl_236 K (MvPolynomial.pderiv j
      (MvPolynomial.map wittRingHomPrimeDef (mvpolyEvalDef_25 aux_sym_5668)) ^ p) * MvPolynomial.X (j, 1) +
      aux_decl_236 K C0 := hL.witt_mvpoly_fld
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← aux_sym_1276, aux_sym_6200]
    exact mvpoly_sum_eq_lem_4 p _ C0 hL.mvpoly_fld_5
  · rw [← aux_sym_1276, mvpoly_eq_lem_192, ← iff_of_mvpoly_lem_34]
    convert of_mvpoly_lem_330 (p := p) (mvpoly_lem_265 hf 1) using 1
    simp [aux_sym_9140, Nat.cast_sub hN]
    ring
  · rw [← aux_sym_1276, ← iff_of_mvpoly_lem_34]
    exact of_mvpoly_lem_330 hf
  · rw [aux_sym_6200, ← iff_of_mvpoly_lem_34]
    refine (sum_mem_of_mvpoly_finset_lem_13 _ _ fun j _ => ?_).add
      (of_mvpoly_lem_330 ((iff_of_mvpoly_lem_34 _ _ _).2
        hL.aux_sym_10902))
    convert (of_mvpoly_lem_330 (p := p)
      ((mvpoly_lem_265 hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (aux_sym_9031 a p v : ℤ)) (j, 1))
      using 1
    simp [aux_sym_9031]
    ring
  · intro h0 hx h_step_13860
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have aux_sym_4071 : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have aux_sym_11024 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i aux_sym_11024, Nat.mul_le_mul_left a aux_sym_11024⟩
    have h_step_36264 : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨coeff_lem_54 hG i,
        not_lt.1 fun h => hi (coeff_eq_zero_lem_59 hG h)⟩
    have hat : polyEvalDef_24 (aux_sym_3584 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [mvpoly_eval_lem_9, hy, mvpoly_eval_of_coeff_lem_2 aux_sym_4071 hx] at h0
      rw [mvpoly_eval_eq_lem_22]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [mvpoly_eval_eq_lem_43]
      rw [mvpoly_eval_eq_lem_5 hΔ hx] at h_step_13860
      exact right_ne_zero_of_mul h_step_13860
    refine ⟨hat, hd, ?_⟩
    rw [mvpoly_eq_lem_192, mvpoly_eq_lem_205, mvpoly_eval_lem_9, hy,
      mvpoly_eval_of_coeff_lem_2 h_step_36264 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← mvpoly_eval_eq_lem_22, aux_sym_3584, ← derivative_map, ← aux_sym_3584]
    obtain ⟨q, hq⟩ := hA.fld_1742
    have hE := congrArg (fun u : K[X][X] => polyEvalDef_24 u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [polyEvalDef_24, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end aux_sym_4781.AuxNs6255
