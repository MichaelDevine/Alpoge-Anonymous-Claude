import Proofs.Polynomial.PolyMatrixAlgHomEq3
import Proofs.Polynomial.PolyPrimeFinsetEq6
import Proofs.WittVector.WittDerivationMvpoly12
import Proofs.WittVector.WittDerivationMvpolyEq6
import Proofs.WittVector.WittDerivationMvpoly15
import Proofs.Derivation.DerivationMvpolyIdeal4
import Proofs.WittVector.WittMvpolyMatrixMem11
import Proofs.WittVector.WittMvpolyPoly68

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem aux_sym_6652 {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    submoduleDef_45 p auxDef_7375 K ω x ≤ submoduleDef_45 p auxDef_7375 K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem aux_le_lem_9855 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * auxDef_2086 a N * (a * N * (N - 1)) + 3 * auxDef_9966 a N + 2 +
        (auxDef_2086 a N * (a * N * (N - 1)) + auxDef_9966 a N) ≤
      auxDef_6314 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [auxDef_6314, auxDef_9966, auxDef_2086, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem mvpoly_aeval_lem_31 {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    mvpolyAlgHomDef_9 K (aux_decl_236 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (auxDef_1419 0 0), MvPolynomial.X (auxDef_1419 2 0)] f := by
  have h : (mvpolyAlgHomDef_9 K).comp ((aux_decl_236 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (auxDef_1419 0 0), MvPolynomial.X (auxDef_1419 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [mvpolyAlgHomDef_9, aux_decl_236, auxDef_3504]
  exact DFunLike.congr_fun h f

theorem aux_lem_13819 (h : wittMvpolyPolyDef_9) : wittMvpolySubmoduleDef_8 := by
  intro a N p _ hp G m0 ζ α β lam hG hD aux_sym_3145 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [auxDef_6314, auxDef_9966, auxDef_2086]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set AuxStruct114 := G.map (MvPolynomial.map (wittRingHomPrimeDef (p := p) (K := aux_sym_7932 p)))
  set Δ := aux_sym_5167.D.aux_sym_81 AuxStruct114 (derivative AuxStruct114)
  set ξ := wittCoeffDef_6 ζ
  have hw := of_mvpoly_lem_21 hG
  obtain ⟨C0, aux_sym_9176, hc0, hc1, h_step_21744⟩ := witt_mvpoly_exists_of_prime_lem (p := p) (K := aux_sym_7932 p) hw
  have hL : AuxNs5571 p (aux_sym_7932 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, aux_sym_3145, aux_sym_9176, hc1, h_step_21744⟩
  obtain ⟨b, hA⟩ := mvpoly_poly_exists_of_witt_lem hL
  have h_step_33472 : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := of_coeff_lem_15 hD.fld_2949
      (coeff_lem_54 hD.fld_2949)
      (fun _ hi => coeff_eq_zero_lem_59 hD.fld_2949 hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : wittMvpolyPrimeDef_53 p (aux_sym_7932 p) G 0 = aux_decl_236 (aux_sym_7932 p) (mvpolyEvalDef_25 AuxStruct114) := by
    rw [wittMvpolyPrimeDef_53, hc0, mvpoly_eq_of_ring_hom_lem_5]
  have h_step_30850 : MvPolynomial.eval ξ (aux_decl_236 (aux_sym_7932 p) (mvpolyEvalDef_25 AuxStruct114)) = 0 := by
    rw [← hW]; exact mvpoly_eval_eq_zero_of_witt_lem G m0 ζ (hrel 0) 0 (by norm_num)
  have aux_sym_6200 := mvpoly_eval_eq_zero_of_witt_lem G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have h_step_49070 : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨h_step_45783, h_step_41195, h_step_26697, h_step_37415, aux_sym_2202⟩ := mvpoly_eval_ne_zero_of_witt_lem hL hw hA h_step_33472 ξ
  obtain ⟨hat, h_step_5920, hg⟩ := aux_sym_2202 h_step_30850 hx' h_step_49070
  obtain ⟨q, qs, aux_sym_626, R, R', h_step_10557, h_step_50624, aux_sym_8036⟩ := poly_ne_zero_of_prime_eval_lem hA h12 hat h_step_5920
    (t1 := MvPolynomial.eval ξ (mvpolyDef_328 p) / ξ (0, 0) ^ (2 * p))
  have h_step_31674 : polyDef_123 p a N 0 R R' :=
    ⟨h_step_50624.1.mono (by omega), h_step_50624.2.mono (by omega)⟩
  obtain ⟨q', h_step_52909, h_step_31508, h_step_44004, hq', h_step_15116, h_step_44289⟩ := poly_exists_of_prime_lem hA h12 h_step_10557 h_step_31674
  obtain ⟨h_step_14648, h_step_56023, h_step_29721⟩ :=
    h p (aux_sym_7932 p) a N G C0 b hL h12 hA q' h_step_52909 h_step_31508 R R' h_step_44004 h_step_50624 hq' h_step_15116 h_step_44289
  have h_step_42869 := h_step_29721 ξ h_step_30850 aux_sym_6200 hx' h_step_49070 aux_sym_8036
  have hg0 : derivationMvpolyDef_3 p (aux_sym_7932 p) (aux_decl_236 (aux_sym_7932 p) (mvpolyEvalDef_25 AuxStruct114)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, aux_sym_5432, aux_sym_10280, h_step_35345, h_step_54824, h_step_44488, h_step_4910, h_step_7356, h_step_49288⟩ :=
    mvpoly_eval_eq_zero_of_ideal_lem_2 ha (by omega) hg0 h_step_45783 h_step_41195 h_step_26697 h_step_37415 h_step_14648 h_step_33472 h_step_56023
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_38688 := mem_of_prime_lem_72 ha h_step_35345
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at h_step_38688
  have h_step_26664 : ∀ (e : ℕ) (E : mvpolyDef_105 (aux_sym_7932 p)), E.IsWeightedHomogeneous (aux_sym_9031 a p) e →
      e ≤ p * (auxDef_2086 a N * (a * N * (N - 1)) + auxDef_9966 a N) →
      mvpolyAlgHomDef_9 (aux_sym_7932 p) E ∈ submoduleDef_45 p auxDef_7375 (aux_sym_7932 p) 1
        ((auxDef_2086 a N * (a * N * (N - 1)) + auxDef_9966 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine aux_sym_6652 ?_ (mem_of_prime_lem_72 ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (mvpolyAlgHomDef_9 (aux_sym_7932 p)) h_step_44488
  simp only [map_mul, map_pow, map_add] at heq
  rw [mvpoly_aeval_lem_31, ← hW, coeff_eq_of_witt_mvpoly_lem_8 G m0,
    coeff_eq_of_witt_mvpoly_lem_8 G m0, pow_mul (mvpolyAlgHomDef_9 (aux_sym_7932 p) (MvPolynomial.X (0, 0))),
    ← mvpoly_eq_of_prime_lem_2] at heq
  have h_step_49331 := mvpoly_submodule_mem_of_witt_lem hm (mvpoly_coeff_eq_of_witt_lem G m0) h_step_33472 aux_sym_3145
    h_step_38688.2 (h_step_26664 _ A h_step_4910 (Nat.sub_le _ _)) (h_step_26664 _ aux_sym_5432 h_step_7356 (Nat.sub_le _ _))
    (h_step_26664 _ aux_sym_10280 h_step_49288 (Nat.sub_le _ _)) heq (k := auxDef_6314 a N)
    (by unfold auxDef_6314; omega) (aux_le_lem_9855 ha hN)
  refine ⟨mvpolyAlgHomDef_9 (aux_sym_7932 p) P, aux_sym_6652 ?_ h_step_38688.2, h_step_38688.1, h_step_49331, ?_⟩
  · exact_mod_cast (by unfold auxDef_6314; omega : auxDef_9966 a N ≤ _)
  · rw [mvpoly_eval_eq_of_witt_lem, h_step_54824 _ h_step_30850]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_step_42869)

end aux_sym_4781.AuxNs6255
