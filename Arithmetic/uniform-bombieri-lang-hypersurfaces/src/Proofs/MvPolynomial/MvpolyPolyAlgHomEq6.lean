import Proofs.Derivation.DerivationMvpolyRingHom2
import Proofs.MvPolynomial.MvpolySubmoduleLinIndepLe2
import Proofs.MvPolynomial.MvpolyPolyComplex4
import Proofs.Derivation.DerivationMvpolyPoly10
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixNeZero2

noncomputable section

open MvPolynomial Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs376

namespace AuxNs6708

open aux_sym_5167.AuxNs5459.AuxNs6708 (mvpolyDef_76 aeval_eq_zero_of_mvpoly_complex_lem_3 aux_sym_385
  poly_ne_zero_of_complex_lem_2 complex_deriv_eq_lem_47 complex_deriv_of_mvpoly_lem_9)
open aux_sym_5167.AuxNs5459.IntermediateFieldDerivationNs34 (aux_ne_zero_lem_465 lin_indep_of_derivation_lem)

theorem complex_eq_lem_678 {n : ℕ} (v : AuxStruct22 n) : aux_sym_1914 (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + aux_sym_1914 v := by
  simp [aux_sym_1914, Fin.sum_univ_succ]

theorem aux_lem_17801 (h_step_28269 : sum_aux_7) (h_step_11652 : complexDef_582) (h_step_37631 : auxDef_868)
    (h_step_34158 : derivationMvpolyPolyDef_3) (h_step_38945 : mvpolyPolyComplexDef_46) : derivationMvpolyComplexDef := by
  intro k K _ _ _ _ n Y C ω ε ξ D l ζ h hP hN hh
  obtain ⟨hC, σ, θ, u, hσ, hθ, hu, h_step_3241⟩ := hP
  obtain ⟨hξ, hD, hζ, h_step_11400, h_step_12772⟩ := hN
  choose c hcx h_step_46563 using fun j => h_step_3241 (D j)
  obtain ⟨β, hβ⟩ := aux_ne_zero_lem_465 (derivationDef_80 Y.x D) (lin_indep_of_derivation_lem Y hD)
  set s := derivationDef_14 (R := C.R) Y.x ξ D c ζ (aeval Y.x h) (aux_sym_14 (derivationDef_80 Y.x D) β) with hs
  obtain ⟨t, Δ, Z, aux_sym_5944, hS0⟩ := h_step_37631 k K (aux_sym_264 n Y.M C.R) n ξ s ⟨Y⟩ hξ
  choose S₀ h_step_11691 using hS0
  obtain ⟨S, hS, h_step_54849⟩ : ∃ S : aux_sym_264 n Y.M C.R → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, auxDef_7241 ξ t (S v) = aeval ξ Δ * s v) ∧ S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases aux_sym_6589 : v = .frame 0 0
    · subst aux_sym_6589
      simp [hs, derivationDef_14, derivationDef_80, Y.x_zero, poly_aeval_eq_of_mvpoly_lem_7]
    · simp only [aux_sym_6589, ↓reduceIte]
      exact h_step_11691 v
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, derivationDef_14, derivationDef_80]
  set w := mvpolyDef_76 Δ S with hw
  have hΔ : ∀ p ∈ Z.aux_sym_8060, auxDef_11006 p (Polynomial.C Δ) ≠ 0 := fun p hp => poly_ne_zero_of_complex_lem_2 aux_sym_5944 hp
  have hrel : ∀ G : MvPolynomial (aux_sym_264 n Y.M C.R) k, aeval s G = 0 → ∀ p ∈ Z.aux_sym_8060,
      aeval (w p) G = 0 :=
    fun G hG p hp => aeval_eq_zero_of_mvpoly_complex_lem_3 aux_sym_5944 hS hG hp
  have h_step_28292 : ∀ {ι : Type} (e : ι → aux_sym_264 n Y.M C.R) (p : AuxStruct22 n × ℂ),
      Z.aux_sym_177 (fun i => aux_sym_4501 (S (e i))) 1 p = fun i => w p (e i) := by
    intro ι e p
    funext i
    simp only [aux_sym_280.aux_sym_177, hw, mvpolyDef_76, pow_one]
    rw [aux_sym_5944.poly_eval_eq_of_complex_lem_4, eq_of_mvpoly_poly_lem_27]
  have h_step_33803 : (fun b a => aeval s (mvpolySumDef_10 θ u b a)) = derivationLinearMapDef_5 ω ε D := by
    rw [aeval_sum_of_mvpoly_lem, hsx]
    funext b a
    cases b using Fin.cases with
    | zero => simp [derivationLinearMapDef_5, (hu a).2]
    | succ j => simp [derivationLinearMapDef_5, hs, derivationDef_14, h_step_46563 j a]
  have h_step_31799 : ∀ p, C.aux_sym_77 (fun i => w p (.frame 0 i)) (fun j r => w p (.lift j r)) =
      fun b a => aeval (w p) (mvpolySumDef_10 θ u b a) := by
    intro p
    rw [aeval_sum_of_mvpoly_lem]
    funext b a
    cases b using Fin.cases with
    | zero => simp [Pair.aux_sym_77, (hu a).1, aeval_def]
    | succ j => simp [Pair.aux_sym_77, aux_decl_119, hθ, aeval_def]
  have h_step_44196 : ∀ p ∈ Z.aux_sym_8060, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, mvpolyDef_76, h_step_54849, div_self (hΔ p hp)]
  have h_step_40667 : ∀ p ∈ Z.aux_sym_8060, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := aux_sym_5944.eq_of_mvpoly_poly_lem_49 (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [eq_of_mvpoly_poly_lem_56, eq_of_mvpoly_poly_lem_56, hS, poly_aeval_eq_of_mvpoly_lem_7]; simp [hs, derivationDef_14, mul_comm]) hp
    have h2 := hΔ p hp
    rw [poly_alg_hom_eq_of_mvpoly_lem_5] at h2
    simp only [hw, mvpolyDef_76, h1, poly_alg_hom_eq_of_mvpoly_lem_5, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have aux_sym_2202 : ∀ p ∈ Z.aux_sym_8060, (fun i => w p (.frame 0 i)) ∈ C.aux_sym_8060 := by
    intro p hp
    refine (hC _).2 ⟨fun h0 => by simpa [h_step_44196 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (aux_sym_264.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have h_step_12534 : ∀ p ∈ Z.aux_sym_8060, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (aux_sym_264.frame 0) h * X aux_sym_264.aux_sym_2250 - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ aux_sym_264.frame 0 = Y.x from hsx]
      simp [hs, derivationDef_14, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ aux_sym_264.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have h_step_1297 : ∀ p ∈ Z.aux_sym_8060, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X aux_sym_264.zeta * X aux_sym_264.ctor_6 - 1) (by simp [hs, derivationDef_14, hζ]) p hp
    simp [h0] at h1
  have h_step_19501 : ∀ p ∈ Z.aux_sym_8060, aux_sym_14 (fun a i => w p (.frame a i)) β ≠ 0 := by
    intro p hp h0
    have h1 := hrel (aux_sym_14 (fun a i => X (aux_sym_264.frame a i)) β * X aux_sym_264.ctor_7 - 1) (by
      rw [map_sub, map_mul, map_one, aeval_X]
      rw [aeval_lem_32]
      simp [hs, derivationDef_14, hβ]) p hp
    rw [map_sub, map_mul, map_one, aeval_X] at h1
    rw [aeval_lem_32] at h1
    simp [h0] at h1
  have hdx : ∀ p ∈ Z.aux_sym_8060, ∀ j i, w p (.frame j.succ i) =
      aux_decl_119 C.field (fun i => w p (.frame 0 i)) (fun r => w p (.lift j r)) i := by
    intro p hp j i
    have h1 := hrel (X (aux_sym_264.frame j.succ i) -
        ∑ r, X (aux_sym_264.lift j r) * rename (aux_sym_264.frame 0) (σ r i)) (by
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename]
      rw [show s ∘ aux_sym_264.frame 0 = Y.x from hsx]
      simp [hs, derivationDef_14, derivationDef_80, hcx j i]) p hp
    simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename, sub_eq_zero] at h1
    rw [h1]
    simp [aux_decl_119, hσ, aeval_def, Function.comp_def]
  have h_step_16059 : ∀ p ∈ Z.aux_sym_8060, ∀ i, aux_sym_71 (fun a α => algebraMap k ℂ (l i a α))
      (fun a => w p (.frame 0 a))
        (C.aux_sym_77 (fun a => w p (.frame 0 a)) fun j r => w p (.lift j r)) =
        (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (aux_sym_71 (fun a α => MvPolynomial.C (l i a α)) (fun a => X (aux_sym_264.frame 0 a))
        (mvpolySumDef_10 θ u) - mvpolyDef_51 k i * X aux_sym_264.zeta) (by
      rw [map_sub, map_mul, aeval_X, aeval_eq_lem_85, sub_eq_zero]
      rw [aeval_of_mvpoly_lem_54]
      simp only [aeval_C, aeval_X]
      rw [hsx, h_step_33803]
      simpa [hs, derivationDef_14] using h_step_11400 i) p hp
    rw [map_sub, map_mul, aeval_X, aeval_eq_lem_85, sub_eq_zero] at h1
    rw [aeval_of_mvpoly_lem_54] at h1
    simp only [aeval_C, aeval_X] at h1
    rw [h_step_31799, ← h_step_40667 p hp]
    exact h1
  have aux_sym_7917 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060,
      ‖w p (.frame 0 a) * aux_sym_14 (C.aux_sym_77 (fun a => w p (.frame 0 a))
        fun j r => w p (.lift j r)) α‖ ^ 2 ≤
        B * aux_sym_1914 fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := aux_sym_385 aux_sym_5944 h_step_38945 hS (X (aux_sym_264.frame 0 a) * aux_sym_14 (mvpolySumDef_10 θ u) α)
      (fun i => mvpolyDef_51 k i * X aux_sym_264.zeta) (by
        simp only [map_mul, aeval_X, aeval_eq_lem_85]
        rw [aeval_lem_32]
        rw [h_step_33803]
        simpa [hs, derivationDef_14, derivationDef_80] using h_step_12772 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_eq_lem_85] at h1
    rw [aeval_lem_32] at h1
    rw [h_step_31799, ← h_step_40667 p hp]
    exact h1
  choose B hB using aux_sym_7917
  obtain ⟨B', hB'⟩ := complex_norm_le_lem_102 h_step_28269 (fun i a α => algebraMap k ℂ (l i a α)) B
  have hinner : ∀ p ∈ Z.aux_sym_8060, (fun i => w p (.frame 0 i)) ∈ C.aux_decl_300 := by
    intro p hp
    have hy := aux_sym_2202 p hp
    obtain ⟨h_step_53986, -, -, ⟨aux_sym_9789, h_step_34580, -⟩, h_step_19076⟩ := C.fibre _ hy
    have hB : ∀ a, ∃ c', aux_decl_119 C.field (fun i => w p (.frame 0 i)) c' =
        fun i => w p (.frame a i) := by
      intro a
      cases a using Fin.cases with
      | zero => exact ⟨aux_sym_9789, h_step_34580⟩
      | succ j => exact ⟨fun r => w p (.lift j r), funext fun i => (hdx p hp j i).symm⟩
    have hframe : C.AuxNs564 (fun i => w p (.frame 0 i)) fun a i => w p (.frame a i) := by
      refine ⟨hy, fun a => ?_, lin_indep_complex_lem_9 h_step_28269 (h_step_19501 p hp)⟩
      obtain ⟨c', hc'⟩ := hB a
      change C.AuxNs410 _ (fun i => w p (.frame a i))
      rw [← hc']
      exact h_step_53986 c'
    refine ⟨hy, h_step_19076.1 fun V hV => ?_⟩
    exact eq_of_mvpoly_submodule_lem_2 C.field _ _ hB
      ((((h_step_11652 _ _ C.toCone).2.2 _ hy).2.2.1) _ hframe V hV)
  refine ⟨t, Δ, Z, ⟨fun i => aux_sym_4501 (S (.frame 0 i)), fun j r => aux_sym_4501 (S (.lift j r)),
      fun i α => algebraMap k ℂ (l 0 i α), ?_, ?_, ?_, ?_⟩,
    ⟨aux_sym_5944, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, derivationDef_14, derivationDef_80]⟩⟩, ?_⟩
  · rw [h_step_54849, aux_sym_4501, Polynomial.map_C, ← aux_sym_5944.1, pow_one]
  · intro p hp
    rw [h_step_28292 (aux_sym_264.frame 0) p]
    simp only [h_step_28292]
    refine ⟨hinner p hp, aux_sym_2202 p hp, lin_indep_complex_lem_13 h_step_28269
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_step_16059 p hp 0]
    simpa using h_step_1297 p hp
  · intro U τ hU y hy j
    have hq : (y, τ y) ∈ Z.aux_sym_8060 := hU.2.2 y hy
    funext i
    have hd := h_step_34158 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) aux_sym_5944
      (fun i' => hD i' j) (by rw [hS]; simp [hs, derivationDef_14, derivationDef_80])
      (by rw [hS]; simp [hs, derivationDef_14, derivationDef_80]) U τ hU y hy
    have e0 : (fun z => Z.aux_sym_177 (fun i => aux_sym_4501 (S (.frame 0 i))) 1 (z, τ z) i) =
        fun z => aux_sym_636 (aux_sym_4501 (S (.frame 0 i))) (z, τ z) / eval z Z.aux_sym_8326 := by
      funext z
      simp [aux_sym_280.aux_sym_177]
    have e1 : aux_sym_636 (aux_sym_4501 (S (.frame j.succ i))) (y, τ y) / eval y Z.aux_sym_8326 =
        w (y, τ y) (.frame j.succ i) := by
      simpa [aux_sym_280.aux_sym_177] using congrFun (h_step_28292 (aux_sym_264.frame j.succ) (y, τ y)) i
    rw [complex_deriv_eq_lem_47 (fun i' => by
      simpa [aux_sym_280.aux_sym_177] using complex_deriv_of_mvpoly_lem_9 Z (aux_sym_4501 (S (.frame 0 i'))) hU hy)]
    rw [e0, hd, e1, h_step_28292 (aux_sym_264.frame 0), h_step_28292 (aux_sym_264.lift j), hdx _ hq]
  · refine ⟨B', fun p hp W hW => ?_⟩
    subst hW
    rw [h_step_28292 (aux_sym_264.frame 0) p]
    simp only [h_step_28292]
    rw [← complex_eq_lem_678]
    exact hB' _ _ _ _ (by simp) (h_step_16059 p hp) fun a α => hB a α p hp
  · intro p hp
    rw [h_step_28292 (aux_sym_264.frame 0) p]
    exact h_step_12534 p hp

end AuxNs6708

theorem aux_lem_21766 : auxDef_10792 :=
  fun h_step_28269 h_step_11652 _ h_step_37631 h_step_34158 h_step_38945 =>
    AuxNs6708.aux_lem_17801 h_step_28269 h_step_11652 h_step_37631 h_step_34158 h_step_38945

end aux_sym_5167.AuxNs5459.AuxNs376
