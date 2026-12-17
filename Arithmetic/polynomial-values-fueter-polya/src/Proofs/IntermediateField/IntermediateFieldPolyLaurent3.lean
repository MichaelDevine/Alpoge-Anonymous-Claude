module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly83
public import Proofs.IntermediateField.IntermediateFieldPolyLaurentEq3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895.aux_sym_309
open Polynomial IntermediateField AuxNs3019.AuxNs6255 AuxNs3019.AuxNs3895 AuxNs3019.AuxNs3895.AuxNs1133

namespace AuxNs1011

theorem alg_hom_eval_of_poly_lem_2 {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (a b : ℚ) :
    (A.map (mapRingHom (algebraMap ℚ L))).evalEval (a : L) (b : L) / (B.map (algebraMap ℚ L)).eval (a : L) =
      algebraMap ℚ L (A.evalEval a b / B.eval a) := by
  rw [← eq_ratCast (algebraMap ℚ L) a, ← eq_ratCast (algebraMap ℚ L) b, of_poly_lem_291, eval_map, eval₂_at_apply,
    map_div₀]

theorem aux_sym_5418 (aux_sym_889 : AuxNs6340) {K : Type} [Field K] [Algebra ℚ K] {P : ℚ[X][X]} {x y : K}
    {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic) (hm : AuxNs6188 P x y) (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) (hK : AuxNs699 ℚ K) (hb : laurentDef_15 ι x y x₀ y₀)
    (hg : aux_sym_2928 ℚ K = 1) (j : ℕ) : ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, laurentAlgHomDef_7 ι j f := by
  obtain ⟨V, hV, hf⟩ := aux_sym_889 K P x y x₀ y₀ ι hP hm h0 h1 hK hb j
  exact ⟨V, by omega, hf⟩

end AuxNs1011

open AuxNs1011 in
theorem aux_lem_32710 (branch : AuxNs1528) (aux_sym_889 : AuxNs6340) (aux_sym_3642 : AuxNs4235)
    (fraction : AuxNs1659) (line : auxDef_11734) : AuxNs1011 := by
  intro K _ _ P x y x₀ y₀ n J T hP hm hg aux_sym_8921 h0 h1 hT
  obtain ⟨hK, ι, hb⟩ := branch K P x y x₀ y₀ hP hm h0 h1
  rcases aux_sym_3642 K ι hK (aux_sym_5418 aux_sym_889 hP hm h0 h1 hK hb hg) with
    ⟨s, -, -, hs⟩ | ⟨u, v, c, hu, aux_sym_6589, aux_sym_1189, aux_sym_7610, hc3, hcs, huv⟩
  · have := line K s hK hs
    omega
  have hu3 : laurentAlgHomDef_7 ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := fraction K P x y _ n hP hm hK aux_sym_8921 (aux_lem_21287 hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := fraction K P x y _ n hP hm hK aux_sym_8921 (aux_lem_21287 hb aux_sym_6589)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le aux_sym_8921.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have h_step_19903 : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with h_step_18648
  set A := A₁ * C B₂ with h_step_53407
  set A' := A₂ * C B₁ with h_step_29228
  have hfA : AuxNs6069 (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    aux_lem_31086 hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have h_step_34885 : AuxNs6069 (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := aux_lem_31086 (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [h_step_53407, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, h_step_18648]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have h_step_43423 : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [h_step_29228, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, h_step_18648]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have h_step_27643 : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (polyFinsetCoeffDef_19 A A' B c) = 0 := by
    have h := aeval_eq_of_poly_ring_hom_lem_6 _ h_step_27643 hc3 hAx h_step_43423
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have aux_sym_2075 := eq_zero_of_poly_lem_17 hP hm hQ
  obtain ⟨e, he, aux_sym_8200⟩ := aux_lem_19611 aux_sym_7610 hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℚ := (T.image Prod.fst).filter (fun r => B.eval r = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, alg_hom_of_poly_lem_9 hfA, alg_hom_of_poly_lem_9 h_step_34885, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have h_step_37499 : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have h_step_24503 : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [h_step_37499, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ h_step_24503 h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at aux_sym_1189
    omega
  · calc E.card ≤ B.roots.toFinset.card := Finset.card_le_card fun r hr => by
          have hr' := (Finset.mem_filter.1 hr).2
          simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
  · intro z hz h_step_18620
    have h_step_31160 : B.eval z.1 ≠ 0 := fun h => h_step_18620 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← eq_ratCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 h_step_31160
    · rw [alg_hom_eval_of_poly_lem_2, alg_hom_eval_of_poly_lem_2, ← aux_sym_8200, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have aux_sym_398 : ∀ r : ℚ, evalEvalRingHom z.1 z.2 (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom z.1 z.2 (C B) = B.eval z.1 := by simp
      have h_step_3190 : ∀ D : ℚ[X][X], evalEvalRingHom z.1 z.2 D =
          evalEvalRingHom z.1 z.2 (C B) * (D.evalEval z.1 z.2 / B.eval z.1) := fun D => by
        rw [hCB, coe_evalEvalRingHom, mul_div_cancel₀ _ h_step_31160]
      have h := aeval_eq_of_poly_ring_hom_lem_6 _ aux_sym_398 hc3 (h_step_3190 A) (h_step_3190 A')
      rw [← modByMonic_add_div (polyFinsetCoeffDef_19 A A' B c) P, aux_sym_2075, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2.2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 h_step_31160)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end AuxNs3019.AuxNs3895.aux_sym_309
