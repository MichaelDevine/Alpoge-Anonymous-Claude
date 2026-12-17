import Mathlib
import Proofs.Convex.ConvexDerivationMvpoly2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial rename)

section
variable {X ι n : Type} {𝒩 : Subring (X → ℂ)}
theorem aux_sym_9401 (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) : (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem aux_decl_442 [Fintype ι] {K : Subfield ℂ} (hK : ∀ t ∈ K, (fun _ => t) ∈ 𝒩) {φ : X → ι → ℂ}
    (h : ∀ i, (fun w => φ w i) ∈ 𝒩) {R : MvPolynomial ι ℂ} (hR : Over K R) : (fun w => eval (φ w) R) ∈ 𝒩 := by
  simp only [MvPolynomial.eval_eq']
  refine aux_sym_9401 _ fun α => 𝒩.mul_mem (hK _ (hR α)) ?_
  have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (h i) (α i)
  rwa [Finset.prod_fn] at h1
theorem matrix_det_mem_of_complex_lem [Fintype n] [DecidableEq n] {N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => N x i j) ∈ 𝒩) :
    (fun x => (N x).det) ∈ 𝒩 ∧ ∀ i j, (fun x => (N x).adjugate i j) ∈ 𝒩 := by
  let N' : Matrix n n 𝒩 := of fun i j => ⟨_, h i j⟩
  let φ : X → 𝒩 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒩.subtype
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert (N'.adjugate i j).2 using 1
    exact funext fun x => (congrFun (congrFun ((φ x).map_adjugate N') i) j).symm
end

theorem eval_ne_zero_of_mvpoly_subfield_lem {d : Type} {K : Subfield ℂ} {a : d → ℂ} (ha : AlgebraicIndependent K a) {h : MvPolynomial d ℂ}
    (hK : Over K h) (h0 : h ≠ 0) : eval a h ≠ 0 := fun e => by
  have e1 : MvPolynomial.map (algebraMap K ℂ) (∑ α ∈ h.support, monomial α (⟨_, hK α⟩ : K)) = h := by
    simp only [map_sum, MvPolynomial.map_monomial]
    exact h.as_sum.symm
  rw [← e1, MvPolynomial.eval_map] at e
  rw [algebraicIndependent_iff.1 ha _ e, map_zero] at e1
  exact h0 e1.symm

theorem aux_sym_10540 {d1 d2 : Type} {K : Subfield ℂ} {a : d1 ⊕ d2 → ℂ} {t : ℂ} (h : subfieldComplexDef_8 K (a ∘ .inl) t) : subfieldComplexDef_8 K a t := by
  obtain ⟨P, h0, h1, h2⟩ := h
  refine ⟨P.map (rename (R := ℂ) Sum.inl).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 h0, fun k α => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    change (rename Sum.inl (P.coeff k)).coeff α ∈ K
    by_cases e : (rename Sum.inl (P.coeff k)).coeff α = 0
    · rw [e]; exact K.zero_mem
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact h1 k u
  · rw [← h2, aux_sym_7206, aux_sym_7206, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun R => MvPolynomial.eval_rename _ _ R

theorem of_subfield_complex_lem_18 {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ} {ψ ψ' : (d → ℂ) → ℂ} (h : subfieldComplexAnalyticDef K a ψ)
    (e : ∀ᶠ w in 𝓝 a, ψ w = ψ' w) : subfieldComplexAnalyticDef K a ψ' :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ hw => hw.2 ▸ hw.1⟩

theorem aux_lem_23152 (c0 : aux_sym_9078.aux_sym_5475.AuxNs195) (aux_sym_7987 : complexDef_104) {d ι : Type} [Fintype d] [Fintype ι] {K : Subfield ℂ} {a : d → ℂ}
    (ha : AlgebraicIndependent K a) (t : ι → ℂ) (ht : ∀ j, subfieldComplexDef_8 K a (t j)) :
    ∃ (Q : AuxNs2290 d ι) (φ : (d → ℂ) → ι → ℂ), eval a Q.h ≠ 0 ∧ φ a = t ∧ ∀ j, mvpolyPolySubfieldDef K (Q.P j) ∧
      subfieldComplexAnalyticDef K a (fun w => φ w j) ∧ ∀ᶠ w in 𝓝 a, aux_sym_7206 (Q.P j) w (φ w j) = 0 := by
  choose P h0 h1 h2 using ht
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_7987 d ι K P fun j => ⟨h0 j, h1 j⟩
  have aux_sym_4257 := eval_ne_zero_of_mvpoly_subfield_lem ha aux_sym_1323 Q.ne
  have r1 : ∀ j, aux_sym_7206 (Q.P j) a (t j) = 0 := fun j => by
    obtain ⟨n, -, R, e⟩ := (aux_sym_1492 j).2.1
    have e1 := congrArg (fun S => aux_sym_7206 S a (t j)) e
    have e2 : (Polynomial.map (eval a) (P j)).eval (t j) = 0 := h2 j
    simp only [aux_sym_7206, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, e2,
      zero_mul] at e1
    exact pow_eq_zero_iff'.1 e1 |>.1
  have r2 : ∀ j, aux_sym_7206 (Polynomial.derivative (Q.P j)) a (t j) ≠ 0 := fun j e => by
    obtain ⟨u, v, e0⟩ := Q.sep j
    have e1 := congrArg (fun S => aux_sym_7206 S a (t j)) e0
    have e2 := r1 j
    unfold aux_sym_7206 at e e1 e2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, e, e2, mul_zero,
      add_zero, Polynomial.map_C, Polynomial.eval_C] at e1
    exact aux_sym_4257 e1.symm
  choose φ p1 p2 aux_sym_838 _ using fun j => c0 d _ a _ (r1 j) (r2 j)
  exact ⟨Q, fun w j => φ j w, aux_sym_4257, funext p2, fun j => ⟨(aux_sym_1492 j).1, ⟨p1 j, _, fun e => r2 j (by simp [e, aux_sym_7206]), (aux_sym_1492 j).1,
    aux_sym_838 j⟩, aux_sym_838 j⟩⟩

theorem aux_lem_10425 : auxDef_4320 := by
  intro u1 aux_sym_8753 c0 aux_sym_9071 aux_sym_6995 aux_sym_7987 aux_sym_2375 aux_sym_9810 G m d1 d2 _ _ _ _ _ U v1 C K 𝒢 a σ y v aux_sym_6589 sep full fin aux_sym_7136 aux_sym_1794 ha hσ hx hy aux_sym_6395 flag
  obtain ⟨𝒩, hN, hK, hX, h⟩ := aux_sym_2375 _ K a ha
  have aux_sym_5420 : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have flat : ∀ ψ ∈ 𝒩, subfieldComplexDef_8 K (a ∘ .inl) (ψ a) → ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ ψ a z = 0 := by
    intro ψ hψ ⟨P, p0, p1, p2⟩
    have h1 : (fun w : d1 ⊕ d2 → ℂ => aux_sym_7206 P (fun i => w (.inl i)) (ψ w)) ∈ 𝒩 := by
      simp only [aux_sym_7206, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact aux_sym_9401 _ fun k => 𝒩.mul_mem (aux_decl_442 hK (fun i => hX _) (p1 k)) (𝒩.pow_mem hψ k)
    obtain ⟨D, d1, d2, d3⟩ := _root_.eventually_nhds_iff.1
      (((h _ h1).2.2.1 p2).and (aux_sym_5420 ψ hψ).eventually_analyticAt)
    exact aux_sym_9071.2 _ _ D ψ d2 (fun w hw => (d1 w hw).2) ⟨P, p0, fun w hw => (d1 w hw).1⟩ a d3
  obtain ⟨Q, φ, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_lem_23152 c0 aux_sym_7987 ha (Sum.elim (U.x v) fun x : aux_sym_8611 G × aux_sym_8611 G => y x.1 x.2)
    (by rintro (j | j); exacts [aux_sym_10540 (hx j), hy _ _])
  obtain ⟨Q', τ, -, t2, aux_sym_9222⟩ := aux_lem_23152 c0 aux_sym_7987 ha σ fun p => aux_sym_10540 (hσ p)
  have h_step_32796 : ∀ p, (fun w => τ w p) ∈ 𝒩 := fun p => (hN _).2 (aux_sym_9222 p).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d1 ⊕ d2 → ℂ) → m → ℂ, ∀ w j, ξ w j = φ w (.inl j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨aux_sym_7426, hgm⟩ : ∃ aux_sym_7426 : (d1 ⊕ d2 → ℂ) → AuxNs196 G ℂ, ∀ w i j, aux_sym_7426 w i j = φ w (.inr (i, j)) :=
    ⟨fun w => of fun i j => φ w (.inr (i, j)), fun _ _ _ => rfl⟩
  have h_step_47648 : ∀ j, (fun w => ξ w j) ∈ 𝒩 := fun j => by simp only [hξ]; exact (hN _).2 (aux_sym_4257 _).2.1
  have aux_sym_6568 : ∀ i j, (fun w => aux_sym_7426 w i j) ∈ 𝒩 := fun i j => by simp only [hgm]; exact (hN _).2 (aux_sym_4257 _).2.1
  have h_step_26568 : ξ a = U.x v := funext fun j => by rw [hξ, aux_sym_1492]; rfl
  have ga : aux_sym_7426 a = y := Matrix.ext fun i j => by rw [hgm, aux_sym_1492]; rfl
  obtain ⟨hW, hμ⟩ := full.all
  obtain ⟨ψ, l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_9810 G m U C.f sep v aux_sym_6589 (C.aux_sym_7565 v (hW ▸ aux_sym_6589))
  rw [← h_step_26568] at l1 aux_sym_1247 aux_sym_2187
  have h_step_22386 : AnalyticAt ℂ ξ a := analyticAt_pi_iff.2 fun j => aux_sym_5420 _ (h_step_47648 j)
  have h_step_32001 : AnalyticAt ℂ (fun w => ξ w ∘ C.f) a := analyticAt_pi_iff.2 fun p => aux_sym_5420 _ (h_step_47648 (C.f p))
  obtain ⟨s, hs⟩ : ∃ s : (d1 ⊕ d2 → ℂ) → complexDef_360 G, s = ψ ∘ fun w => ξ w ∘ C.f := ⟨_, rfl⟩
  have as : AnalyticAt ℂ s a := hs ▸ l1.comp (f := fun w => ξ w ∘ C.f) h_step_32001
  have aux_sym_6198 : s a = v := by rw [hs]; exact aux_sym_1247
  have aux_sym_5944 : ∀ z, z ∈ U.x '' U.Ω ↔ ∀ P ∈ 𝒢, eval z P = 0 := fun z => by
    rw [← aux_sym_1794.2, MvPolynomial.zeroLocus_span]; rfl
  have e1 : ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w := by
    filter_upwards [h_step_22386.continuousAt.eventually aux_sym_2187, fin.eventually_all.2 fun P hP =>
      (h _ (aux_decl_442 hK h_step_47648 (aux_sym_7136 P hP))).2.2.1 ((aux_sym_5944 _).1 ⟨v, aux_sym_6589, h_step_26568.symm⟩ P hP)] with w aux_sym_5336 aux_sym_5555
    rw [hs]
    exact aux_sym_5336 ((aux_sym_5944 _).2 aux_sym_5555)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w ∧ s w ∈ U.Ω ∧
      AnalyticAt ℂ s w ∧ (∀ x : aux_sym_8611 G × aux_sym_8611 G, AnalyticAt ℂ (fun w => aux_sym_7426 w x.1 x.2) w) ∧ eval w Q.h ≠ 0 ∧
      (aux_sym_7426 w).det ≠ 0 ∧ ∀ j, aux_sym_7206 (Q.P j) w (φ w j) = 0 from
    e1.and ((as.continuousAt.eventually (U.isOpen.mem_nhds (aux_sym_6198 ▸ aux_sym_6589))).and (as.eventually_analyticAt.and
      ((eventually_all.2 fun x : aux_sym_8611 G × aux_sym_8611 G => (aux_sym_5420 _ (aux_sym_6568 x.1 x.2)).eventually_analyticAt).and
        (((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne aux_sym_1323).and
          (((aux_sym_5420 _ (matrix_det_mem_of_complex_lem aux_sym_6568).1).continuousAt.eventually_ne (ga ▸ aux_sym_6395)).and (eventually_all.2 fun j => (aux_sym_4257 j).2.2)))))))
  choose n hn using full.aux_sym_1184
  obtain ⟨E, hE⟩ : ∃ E : (d1 ⊕ d2 → ℂ) → (d1 ⊕ d2 → ℂ) → AuxNs196 G ℂ, ∀ w z, E w z = aux_sym_1133 ℂ aux_sym_7426 w z -
    aux_sym_7426 w * ∑ k, fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : AuxNs196 G ℂ) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ w ∈ ball a ε, (∀ z, aux_sym_1133 ℂ (fun w => aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹) w z = E w z * (C.aux_sym_5986 (s w))⁻¹) ∧
      ∀ i, aux_sym_165 (fun w => aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹) i w = E w (Pi.single i 1) * (aux_sym_7426 w)⁻¹ := by
    intro w hw
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, -⟩ := hb w hw
    have aux_sym_6713 := (C.ne _ (hW ▸ aux_sym_5555)).2
    have u := isUnit_iff_ne_zero.2 aux_sym_6713
    have g1 : matrixDef_329 ℂ (fun w => C.aux_sym_5986 (s w)) {w} := fun i j x hx => by
      rw [hx]
      exact AnalyticAt.comp (g := fun v => C.aux_sym_5986 v i j) (f := s) (C.complex_fld_14 i j _ aux_sym_5555) aux_sym_3657
    have g2 : matrixDef_329 ℂ aux_sym_7426 {w} := fun i j x hx => by rw [hx]; exact aux_sym_9236 (i, j)
    have aux_sym_8244 : ∀ z, aux_sym_1133 ℂ (fun w => aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹) w z = E w z * (C.aux_sym_5986 (s w))⁻¹ := fun z => by
      have c1 := C.conn _ (hW ▸ aux_sym_5555) (fderiv ℂ s w z)
      simp only [hμ, Pi.one_apply, inv_one, one_smul] at c1
      have c2 : ∀ k, fderiv ℂ (fun y => U.x y (C.f k)) (s w) (fderiv ℂ s w z) • C.B k (s w) =
          fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : AuxNs196 G ℂ) := fun k => by
        have aux_sym_10146 : (fun w => ξ w (C.f k)) =ᶠ[𝓝 w] (fun y => U.x y (C.f k)) ∘ s :=
          (isOpen_ball.eventually_mem hw).mono fun x hx => (congrFun (hb x hx).1 _).symm
        rw [aux_sym_10146.fderiv_eq, fderiv_comp w (analyticAt_pi_iff.1 (U.aux_sym_5420 _ aux_sym_5555) _).differentiableAt aux_sym_3657.differentiableAt]
        congr 1
        exact Matrix.ext fun i j => by rw [hn k i j _ aux_sym_5555, aux_sym_5336]; rfl
      rw [((u1 ℂ _ {w}).1 _ _ _ _ _ g2 (((u1 ℂ _ {w}).2.2 _ _ g1).2.2 fun x hx => by rw [hx]; exact aux_sym_6713)).2 w rfl,
        (aux_sym_8753 ℂ _ _ _ w z g1 aux_sym_6713).1, deriv_eq_lem_19 (f := C.aux_sym_5986) (fun i j => (C.complex_fld_14 i j _ aux_sym_5555).differentiableAt)
          aux_sym_3657.differentiableAt, c1, Matrix.nonsing_inv_mul_cancel_left _ _ u, hE, Matrix.sub_mul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.mul_assoc]
      simp only [c2]
    exact ⟨aux_sym_8244, fun i => by
      rw [aux_sym_165, aux_sym_8244, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ u]⟩
  have h_step_44968 : ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → ∀ j, fderiv ℂ (fun w => ξ w j) a z = 0 :=
    fun z hz j => flat _ (h_step_47648 j) (by simpa only [h_step_26568] using hx j) z hz
  have aux_sym_5702 := key a (mem_ball_self hε)
  refine ⟨Q, ball a ε, s, aux_sym_7426, ⟨⟨isOpen_ball, convex_ball a ε, mem_ball_self hε⟩,
    ⟨fun w hw => (hb w hw).2.2.1, fun i j w hw => (hb w hw).2.2.2.1 (i, j)⟩, fun w hw => ?_, ?_⟩, aux_sym_6198, ga,
    fun j => (aux_sym_4257 j).1, fun j => of_subfield_complex_lem_18 ((hN _).1 (h_step_47648 j)) (e1.mono fun w hw => (congrFun hw j).symm),
    fun z hz => ?_, fun i p q => ?_, fun i => ?_, fun δ hδ e => ?_⟩
  · obtain ⟨aux_sym_5336, aux_sym_5555, -, -, aux_sym_4183, aux_sym_7150, aux_sym_9378⟩ := hb w hw
    refine ⟨⟨aux_sym_4183, aux_sym_5555, ?_⟩, aux_sym_7150⟩
    rintro (j | j)
    · rw [← aux_sym_9378 (.inl j), ← hξ, ← aux_sym_5336]; rfl
    · rw [← aux_sym_9378 (.inr j), ← hgm]; rfl
  · rw [ga, aux_sym_6198, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 aux_sym_6395)]
  · have h1 : fderiv ℂ (fun w => ξ w ∘ C.f) a z = 0 := by
      rw [show (fun w => ξ w ∘ C.f) = fun w p => ξ w (C.f p) from rfl,
        fderiv_pi fun p => (aux_sym_5420 _ (h_step_47648 (C.f p))).differentiableAt]
      exact funext fun p => h_step_44968 z hz _
    rw [hs, fderiv_comp a l1.differentiableAt h_step_32001.differentiableAt, ContinuousLinearMap.comp_apply, h1, map_zero]
  · refine of_subfield_complex_lem_18 (ψ := fun w => (E w (Pi.single i 1) * (aux_sym_7426 w)⁻¹) p q) ((hN _).1 ?_)
      (Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => congrFun (congrFun ((key w hw).2 i).symm p) q)
    simp only [hE, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv, smul_eq_mul, of_apply, aux_sym_1133]
    exact aux_sym_9401 _ fun l => 𝒩.mul_mem (𝒩.sub_mem ((h _ (aux_sym_6568 p l)).1 i) (aux_sym_9401 _ fun l' => 𝒩.mul_mem (aux_sym_6568 p l')
      (aux_sym_9401 _ fun k => 𝒩.mul_mem ((h _ (h_step_47648 _)).1 i) (h_step_47648 _))))
      (𝒩.mul_mem ((h _ (matrix_det_mem_of_complex_lem aux_sym_6568).1).2.1 (ga ▸ aux_sym_6395)) ((matrix_det_mem_of_complex_lem aux_sym_6568).2 l q))
  · have hz : ∀ j, (Pi.single (.inr i) 1 : d1 ⊕ d2 → ℂ) (.inl j) = 0 := fun j => Pi.single_eq_of_ne Sum.inl_ne_inr 1
    have aux_sym_1793 : ∀ p q, (fun w => sym (τ w) p q) ∈ 𝒩 := fun p q => by
      by_cases e : p ≤ q
      · simp only [sym, of_apply, dif_pos e]; exact h_step_32796 _
      · simp only [sym, of_apply, dif_neg e]; exact h_step_32796 _
    rw [aux_sym_5702.2, hE, ← t2]
    simp only [h_step_44968 _ hz, zero_smul, Finset.sum_const_zero, Matrix.mul_zero, sub_zero]
    refine aux_sym_6995 G _ aux_sym_7426 τ a _ (fun p q x hx => by rw [hx]; exact aux_sym_5420 _ (aux_sym_6568 p q))
      (analyticAt_pi_iff.2 fun p => aux_sym_5420 _ (h_step_32796 p)) ?_ (ga ▸ aux_sym_6395) ?_
    · refine (eventually_all.2 fun x : Fin G × Fin G => (h _ (𝒩.sub_mem (aux_sym_6568 (.inl x.1) (.inr x.2))
        (aux_sym_9401 Finset.univ fun l => 𝒩.mul_mem (aux_sym_1793 x.1 l) (aux_sym_6568 (.inr l) (.inr x.2))))).2.2.1 ?_).mono fun w hw =>
          Matrix.ext fun p q => sub_eq_zero.1 (hw (p, q))
      rw [← ga, ← t2] at flag
      exact sub_eq_zero.2 (congrFun (congrFun flag x.1) x.2)
    · rw [fderiv_pi fun p => (aux_sym_5420 _ (h_step_32796 p)).differentiableAt]
      exact funext fun p => flat _ (h_step_32796 p) (by simpa only [t2] using hσ p) _ hz
  · have h1 : aux_sym_1133 ℂ aux_sym_7426 a (fun i => δ (a i)) = y.map δ :=
      Matrix.ext fun i j => ((h _ (aux_sym_6568 i j)).2.2.2 δ hδ).symm.trans (by rw [← ga]; rfl)
    have h2 : ∀ k, fderiv ℂ (fun w => ξ w (C.f k)) a (fun i => δ (a i)) • (of fun i j => ξ a (n k i j) : AuxNs196 G ℂ) =
        δ (U.x v (C.f k)) • C.B k v := fun k => by
      rw [← (h _ (h_step_47648 (C.f k))).2.2.2 δ hδ, h_step_26568]
      congr 1
      exact Matrix.ext fun i j => (hn k i j v aux_sym_6589).symm
    rw [aux_sym_5702.1, hE, h1, ga]
    simp only [h2]
    rw [← e, sub_self, Matrix.zero_mul]

end aux_sym_2832.aux_sym_5475.aux_sym_8961
