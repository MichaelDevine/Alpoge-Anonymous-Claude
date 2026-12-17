import Proofs.General.AuxLemmas303
import Proofs.Derivation.DerivationMvpolyAlgHom3
import Proofs.MvPolynomial.MvpolyPolyComplex4
import Proofs.Derivation.DerivationMvpolyPoly10
import Proofs.Norm.LinIndepComplexNormLe

noncomputable section

open MvPolynomial Filter Topology

namespace aux_sym_5167.AuxNs5459

namespace AuxNs6708

theorem complex_eq_lem_678 {n : ℕ} (v : AuxStruct22 n) : aux_sym_1914 (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + aux_sym_1914 v := by
  simp [aux_sym_1914, Fin.sum_univ_succ]

theorem aux_lem_17801 (h_step_28269 : sum_aux_7) (h_step_8546 : AuxNs5779) (h_step_37631 : auxDef_868)
    (h_step_34158 : derivationMvpolyPolyDef_3) (h_step_38945 : mvpolyPolyComplexDef_46) : derivationMvpolyComplexDef := by
  intro k K _ _ _ _ n Y C ξ D l ζ h h_step_41740 hN hh
  obtain ⟨hξ, hD, hζ, h_step_11400, h_step_12772⟩ := hN
  obtain ⟨t, Δ, Z, aux_sym_5944, hS0⟩ := h_step_37631 k K (aux_sym_264 n Y.M) n ξ (derivationDef_14 Y.x ξ D ζ (aeval Y.x h))
      ⟨Y⟩ hξ
  choose S₀ h_step_11691 using hS0
  obtain ⟨S, hS, h_step_54849⟩ : ∃ S : aux_sym_264 n Y.M → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, auxDef_7241 ξ t (S v) = aeval ξ Δ * derivationDef_14 Y.x ξ D ζ (aeval Y.x h) v) ∧
        S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases aux_sym_6589 : v = .frame 0 0
    · subst aux_sym_6589
      simp [derivationDef_14, derivationDef_80, Y.x_zero, poly_aeval_eq_of_mvpoly_lem_7]
    · simp only [aux_sym_6589, ↓reduceIte]
      exact h_step_11691 v
  set s := derivationDef_14 Y.x ξ D ζ (aeval Y.x h) with hs
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, derivationDef_14, derivationDef_80]
  set w := mvpolyDef_76 Δ S with hw
  have hΔ : ∀ p ∈ Z.aux_sym_8060, auxDef_11006 p (Polynomial.C Δ) ≠ 0 := fun p hp => poly_ne_zero_of_complex_lem_2 aux_sym_5944 hp
  have hrel : ∀ G : MvPolynomial (aux_sym_264 n Y.M) k, aeval s G = 0 → ∀ p ∈ Z.aux_sym_8060, aeval (w p) G = 0 :=
    fun G hG p hp => aeval_eq_zero_of_mvpoly_complex_lem_3 aux_sym_5944 hS hG hp
  have h_step_28292 : ∀ (a : Fin (n + 1)) (p : AuxStruct22 n × ℂ),
      Z.aux_sym_177 (fun i => aux_sym_4501 (S (.frame a i))) 1 p = fun i => w p (.frame a i) := by
    intro a p
    funext i
    simp only [aux_sym_280.aux_sym_177, hw, mvpolyDef_76, pow_one]
    rw [aux_sym_5944.poly_eval_eq_of_complex_lem_4, eq_of_mvpoly_poly_lem_27]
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
    refine (h_step_41740 _).2 ⟨fun h0 => by simpa [h_step_44196 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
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
  have h_step_16059 : ∀ p ∈ Z.aux_sym_8060, ∀ i, aux_sym_71 (fun a α => algebraMap k ℂ (l i a α)) (fun a => w p
      (.frame 0 a))
      (fun a b => w p (.frame a b)) = (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (mvpolyDef_287 (l i) - mvpolyDef_51 k i * X aux_sym_264.zeta) (by
      rw [map_sub, map_mul, aeval_lem_63, aeval_eq_lem_85, aeval_X, sub_eq_zero, hsx]
      simpa [hs, derivationDef_14] using h_step_11400 i) p hp
    rw [map_sub, map_mul, aeval_lem_63, aeval_eq_lem_85, aeval_X, sub_eq_zero, h_step_40667 p hp] at h1
    exact h1
  have aux_sym_7917 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060,
      ‖w p (.frame 0 a) * aux_sym_14 (fun b c => w p (.frame b c)) α‖ ^ 2 ≤
        B * aux_sym_1914 fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := aux_sym_385 aux_sym_5944 h_step_38945 hS (X (aux_sym_264.frame 0 a) * aux_sym_10784 k α)
      (fun i => mvpolyDef_51 k i * X aux_sym_264.zeta) (by
        simp only [map_mul, aeval_X, aeval_lem_20, aeval_eq_lem_85]
        exact h_step_12772 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_lem_20, aeval_eq_lem_85] at h1
    rwa [h_step_40667 p hp] at h1
  choose B hB using aux_sym_7917
  obtain ⟨B', hB'⟩ := complex_norm_le_lem_102 h_step_28269 (fun i a α => algebraMap k ℂ (l i a α)) B
  obtain ⟨-, -, aux_sym_398⟩ := h_step_8546 n 0 0 Z (fun i => i.elim0)
  obtain ⟨a₀, ha₀⟩ := aux_sym_398.exists
  have h_step_16355 : ∀ p ∈ Z.aux_sym_8060, ∃ (U : Set (AuxStruct22 n)) (τ : AuxStruct22 n → ℂ), Z.auxDef_2664 U τ ∧ p.1 ∈ U ∧ τ
      p.1 = p.2 := by
    intro p hp
    obtain ⟨-, -, τ, hτ, h_step_30769, -⟩ := ha₀ p hp
    refine ⟨_, τ, hτ, Metric.mem_ball_self ?_, h_step_30769⟩
    have h0 : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => by positivity
    exact pow_pos (div_pos (norm_pos_iff.2 hp.2) (pow_pos (by linarith) _)) _
  have hdiff : ∀ U τ, Z.auxDef_2664 U τ → ∀ y ∈ U, ∀ a i,
      DifferentiableAt ℂ (fun z => Z.aux_sym_177 (fun i => aux_sym_4501 (S (.frame a i))) 1 (z, τ z) i) y
          := by
    intro U τ hU y hy a i
    simpa [aux_sym_280.aux_sym_177, pow_one] using complex_deriv_of_mvpoly_lem_9 Z (aux_sym_4501 (S (.frame a i))) hU hy
  have h_step_31635 : ∀ U τ, Z.auxDef_2664 U τ → ∀ y ∈ U,
      complexDerivDef_41 (fun z => Z.aux_sym_177 (fun i => aux_sym_4501 (S (.frame 0 i))) 1 (z, τ z)) y =
        fun a => Z.aux_sym_177 (fun i => aux_sym_4501 (S (.frame a i))) 1 (y, τ y) := by
    intro U τ hU y hy
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [complexDerivDef_41]
    · simp only [complexDerivDef_41, Fin.cons_succ]
      funext i
      rw [complex_deriv_eq_lem_47 (hdiff U τ hU y hy 0)]
      simp only [aux_sym_280.aux_sym_177, pow_one]
      exact h_step_34158 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) aux_sym_5944 (fun i'
          => hD i' j)
        (by rw [hS]; simp [hs, derivationDef_14, derivationDef_80]) (by rw [hS]; simp [hs, derivationDef_14,
            derivationDef_80]) U τ hU y hy
  have htan : ∀ p ∈ Z.aux_sym_8060, ∀ a, C.AuxNs410 (fun i => w p (.frame 0 i)) fun i => w p (.frame a i)
      := by
    intro p hp a m
    refine Fin.cases ?_ (fun j => ?_) a
    · obtain ⟨e, he⟩ := C.homogeneous m
      rw [eval_eq_of_mvpoly_complex_lem_31 he, (aux_sym_2202 p hp).2 m, mul_zero]
    · obtain ⟨U, τ, hU, hpU, hτ⟩ := h_step_16355 p hp
      have hχ : DifferentiableAt ℂ (fun z => Z.aux_sym_177 (fun i => aux_sym_4501 (S (.frame 0 i))) 1 (z,
          τ z)) p.1 :=
        differentiableAt_pi.2 (hdiff U τ hU p.1 hpU 0)
      have h_step_17180 : ∀ᶠ z in 𝓝 p.1,
          eval (Z.aux_sym_177 (fun i => aux_sym_4501 (S (.frame 0 i))) 1 (z, τ z)) (C.eqn m) = 0 := by
        filter_upwards [hU.1.mem_nhds hpU] with z hz
        rw [h_step_28292]
        exact (aux_sym_2202 _ (hU.2.2 z hz)).2 m
      have h1 := complex_deriv_eq_zero_of_mvpoly_lem (C.eqn m) hχ h_step_17180 (aux_decl_1015 j)
      have h2 := congrFun (h_step_31635 U τ hU p.1 hpU) j.succ
      simp only [complexDerivDef_41, Fin.cons_succ] at h2
      rw [h2, hτ, h_step_28292, h_step_28292] at h1
      exact h1
  refine ⟨t, Δ, Z, ⟨1, fun a i => aux_sym_4501 (S (.frame a i)), fun i α => algebraMap k ℂ (l 0 i α),
      ?_, ?_, ?_, ?_⟩,
    ⟨aux_sym_5944, rfl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, derivationDef_14, derivationDef_80]⟩⟩, ?_⟩
  · rw [h_step_54849, aux_sym_4501, Polynomial.map_C, ← aux_sym_5944.1, pow_one]
  · intro p hp
    simp only [h_step_28292]
    refine ⟨aux_sym_2202 p hp, htan p hp, lin_indep_complex_lem_13 h_step_28269
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_step_16059 p hp 0]
    simpa using h_step_1297 p hp
  · intro U τ hU y hy
    exact h_step_31635 U τ hU y hy
  · refine ⟨B', fun p hp => ?_⟩
    simp only [h_step_28292]
    rw [← complex_eq_lem_678]
    exact hB' _ _ _ _ (by simp) (h_step_16059 p hp) fun a α => hB a α p hp
  · intro p hp
    simp only [AuxNs804.aux_sym_296, h_step_28292]
    exact h_step_12534 p hp

end AuxNs6708

open AuxNs6708 in
theorem aux_lem_21766 : auxDef_10792 :=
  fun h_step_28269 h_step_8546 h_step_37631 h_step_34158 h_step_38945 => aux_lem_17801 h_step_28269 h_step_8546 h_step_37631 h_step_34158 h_step_38945

end aux_sym_5167.AuxNs5459
