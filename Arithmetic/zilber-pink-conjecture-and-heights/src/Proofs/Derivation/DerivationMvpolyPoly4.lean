import Proofs.WittVector.WittMvpolyPolyEq6
import Proofs.MvPolynomial.MvpolySubmodulePrimeIff2
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq4

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem aux_lem_9765 {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra aux_sym_8036
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact aux_sym_8036 (by rw [← hu, aux_eq_lem_8657]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem aux_injective_lem_232 : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem of_mvpoly_lem_250 {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (aux_sym_9490 a j : ℤ)) e) :
    (mvpolyAlgHomDef_11 K h).IsWeightedHomogeneous (fun v => (aux_sym_2875 a p v : ℤ)) e :=
  aux_lem_9765 (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [aux_sym_2875])

theorem mvpoly_eq_lem_193 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (mvpolyAlgHomDef_11 K h) = mvpolyAlgHomDef_11 K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename aux_injective_lem_232 i h

theorem mvpoly_eq_zero_lem_58 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (mvpolyAlgHomDef_11 K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (mvpolyAlgHomDef_11 K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [mvpolyAlgHomDef_11]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [mvpolyAlgHomDef_11, MvPolynomial.pderiv_X]

theorem mvpoly_eq_zero_lem_14 (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : aux_sym_1455 K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem mvpoly_eq_lem_85 (p : ℕ) (h : MvPolynomial (Fin 3) K) : derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K h) = mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 h) := by
  rw [mvpoly_eq_lem_45, mvpoly_eq_lem_193, mvpoly_eq_zero_lem_58, mul_zero, sub_zero]

theorem mvpoly_sum_lem_2 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_step_21744 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    derivationMvpolyDef_4 p K (∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0) =
      -(mvpolyAlgHomDef_11 K f ^ (p - 1) * derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K f)) := by
  rw [mvpoly_eq_lem_85, mvpoly_eq_lem_45]
  simp only [map_add, Derivation.leibniz, mvpoly_eq_lem_193, mvpoly_eq_zero_lem_58, h_step_21744, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, mvpoly_eq_zero_lem_14]
  simp [mvpolyAlgHomDef_11]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem coeff_lem_31 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : AuxStruct153 K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_60 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem mvpoly_eval_eq_lem_11 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (finsupp_eq_lem_137 d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem mvpoly_eval_of_coeff_lem {H : (AuxStruct153 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mvpoly_eval_eq_lem_11 hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem mvpoly_poly_lem_42 (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem mvpoly_eval_eq_lem_17 (Δ : AuxStruct153 K) (t0 : K) : (mvpolyPolyAevalDef_23 Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (mvpoly_poly_lem_42 t0) Δ

theorem mvpoly_eval_eq_lem_20 (H : (AuxStruct153 K)[X]) (t0 s0 : K) :
    aux_sym_7609 (aux_sym_3706 H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [aux_sym_7609, aux_sym_3706, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    mvpoly_poly_lem_42, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem mvpoly_eval_eq_lem_7 (ξ : Fin 3 × Fin 2 → K) (H : (AuxStruct153 K)[X]) :
    MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [mvpolyAlgHomDef_11, MvPolynomial.eval_rename, mvpolyEvalDef_53, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem mvpoly_eq_zero_lem_53 (c : AuxStruct153 K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem mvpoly_eq_lem_210 (H : (AuxStruct153 K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (mvpolyEvalDef_53 H) = mvpolyEvalDef_53 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mvpolyEvalDef_53, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [mvpolyEvalDef_53, mvpolyEvalDef_53, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_eq_zero_lem_53, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem aux_lem_29844 : AuxNs1244 := by
  intro p _ K _ _ a N aux_sym_5668 C0 b ξ h_step_51950 hhom h_step_43811 h_step_33472
  obtain ⟨α, β, lam, hD⟩ := h_step_51950.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have aux_sym_1276 := mvpoly_eq_of_ring_hom_lem_20 (aux_decl_983 (p := p) (K := K)) aux_sym_5668
  have hf : (MvPolynomial.map aux_decl_983 (mvpolyEvalDef_53 aux_sym_5668)).IsWeightedHomogeneous (fun j => (aux_sym_9490 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (iff_of_mvpoly_lem_34 _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have h_step_46421 : aux_sym_3521 p K aux_sym_5668 1 = ∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 (mvpolyEvalDef_53 aux_sym_5668)) ^ p) *
      MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0 := h_step_51950.aux_sym_3055
  have h1 : (aux_sym_9490 a 1 : ℤ) = a := by simp [aux_sym_9490]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← aux_sym_1276, h_step_46421]
    exact mvpoly_sum_lem_2 p _ C0 h_step_51950.aux_sym_9486
  · rw [← aux_sym_1276, mvpoly_eq_lem_85, ← iff_of_mvpoly_lem_34]
    have h := of_mvpoly_lem_250 (p := p) (mvpoly_lem_265 hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← aux_sym_1276, ← iff_of_mvpoly_lem_34]
    exact of_mvpoly_lem_250 hf
  · rw [h_step_46421, ← iff_of_mvpoly_lem_34]
    refine MvPolynomial.IsWeightedHomogeneous.add (sum_mem_of_mvpoly_finset_lem_13 _ _ fun j _ => ?_) ?_
    · have h := (of_mvpoly_lem_250 (p := p) ((mvpoly_lem_265 hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (aux_sym_2875 a p v : ℤ)) (j, 1))
      convert h using 1
      simp [aux_sym_2875]
      ring
    · exact of_mvpoly_lem_250 ((iff_of_mvpoly_lem_34 _ _ _).2 h_step_51950.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have aux_sym_4071 : ∀ i, (aux_sym_5668.map (MvPolynomial.map aux_decl_983)).coeff i ≠ 0 →
        ((aux_sym_5668.map (MvPolynomial.map aux_decl_983)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have aux_sym_11024 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a aux_sym_11024⟩
      rw [← Nat.mul_sub]
      exact hG.hom i aux_sym_11024
    have h_step_36264 : ∀ i, (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))).coeff i ≠ 0 →
        ((derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨coeff_lem_31 hG i, not_lt.1 fun h => hi (coeff_eq_zero_lem_60 hG i h)⟩
    have hat : aux_sym_7609 (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [mvpoly_eval_eq_lem_7, hy, mvpoly_eval_of_coeff_lem aux_sym_4071 hx] at h0
      rw [mvpoly_eval_eq_lem_20]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [mvpoly_eval_eq_lem_17]
      rw [mvpoly_eval_eq_lem_11 h_step_33472 hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [mvpoly_eq_lem_85, mvpoly_eq_lem_210, mvpoly_eval_eq_lem_7, hy, mvpoly_eval_of_coeff_lem h_step_36264 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← mvpoly_eval_eq_lem_20, aux_sym_3706, ← Polynomial.derivative_map, ← aux_sym_3706]
    obtain ⟨q, hq⟩ := h_step_43811.hb
    have hE := congrArg (fun u : K[X][X] => aux_sym_7609 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [aux_sym_7609, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end aux_sym_5167.D
