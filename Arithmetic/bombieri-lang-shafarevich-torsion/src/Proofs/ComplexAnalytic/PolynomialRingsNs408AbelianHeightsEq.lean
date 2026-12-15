import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4
import Proofs.AbelianHeights.PolynomialRingsNs408AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z Filter Topology

noncomputable section

theorem abelian_heights_eq_lem_2586 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem complex_analytic_lt_lem : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem complex_analytic_eq_lem_708 (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((abelian_heights_eq_lem_2586 L).isConnected_compl_of_one_lt_rank complex_analytic_lt_lem).isPreconnected

theorem has_deriv_deriv_eq_lem_14 (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem has_deriv_deriv_prop_lem_6 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((has_deriv_deriv_eq_lem_14 L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem complex_analytic_eq_lem_862 (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have h_step_hyp_30152 := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun h_finrank_le_hyp_36 => hw ⟨h_finrank_le_hyp_36, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at h_step_hyp_30152
  revert h_step_hyp_30152
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem has_deriv_deriv_prop_lem_8 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := has_deriv_deriv_eq_lem_14 L
  have h_diff_on_diff_hyp_6 : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have h_eq_hyp_322 : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (h_diff_on_diff_hyp_6 u hu).pow 2
      have h2 := has_deriv_deriv_prop_lem_6 L hu
      have h3 := ((h2.pow 3).const_mul 4).sub (h2.const_mul L.g₂) |>.sub_const L.g₃
      exact (h1.sub h3).congr_deriv (by ring)
    have hF0 : (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hu] with x hx
      rw [PeriodPair.derivWeierstrassP_sq L x hx]
      ring
    have := hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hF0)
    simp only [h]
    linear_combination this / 2
  have han : AnalyticOnNhd ℂ (PeriodPair.derivWeierstrassP L) U :=
    L.analyticOnNhd_derivWeierstrassP
  have h_step_hyp_17194 : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (has_deriv_deriv_prop_lem_6 L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have infPlaceFinPlaceDiscrDef : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra coeff_ne_zero_of_val_lem
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(h_step_hyp_17194 u hu).eventually_ne coeff_ne_zero_of_val_lem, hUo.mem_nhds hu] with x hx hxU
      have := h_eq_hyp_322 x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (complex_analytic_eq_lem_708 L) hu matrix_linear_eq_of_mvpoly_poly_lem_12
    apply complex_analytic_eq_lem_862 L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (complex_analytic_eq_lem_708 L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := h_diff_on_diff_hyp_6 w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (infPlaceFinPlaceDiscrDef w hw)
  rwa [e] at this

theorem poly_deriv_eq_lem_86 (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (polyDef_8 L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [polyDef_8, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem mvpoly_poly_has_deriv_eq_lem_6 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : IsIdealEqPred24 Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.IsSuppAbsLePred (z + s • v) k)
      (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + t • v)) (Λ.val_iff_lem_160 v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by simpa using ht i
    have core_arithmetic_prop_lem_2620 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((has_deriv_deriv_prop_lem_6 _ hi).comp t core_arithmetic_prop_lem_2620).sub_const   (polynomial_rings_le_lem_2 l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = convexMeasureDef_152 i := rfl
    rw [e, abelian_heights_eq_lem_2628, show (fun s : ℂ => Λ.IsSuppAbsLePred (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.abelianHeightsDef_14 i (z i + s * v i) from funext fun s => by rw [abelian_heights_eq_lem_2708]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, artinGaloisDef_864, MvPolynomial.aeval_X, abelian_heights_eq_lem_442, AbelianHeightsNs22.derivDef_4, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by simpa using ht i
    have core_arithmetic_prop_lem_2620 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((has_deriv_deriv_prop_lem_8 _ hi).comp t core_arithmetic_prop_lem_2620).div_const   2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = artinGaloisDef_864 i := rfl
    rw [e, poly_deriv_eq_lem_110, show (fun s : ℂ => Λ.IsSuppAbsLePred (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.derivDef_4 i (z i + s * v i) from funext fun s => by rw [abelian_heights_eq_lem_442]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply,  convexMeasureDef_152, MvPolynomial.aeval_X, abelian_heights_eq_lem_2708,
      AbelianHeightsNs22.abelianHeightsDef_14, AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, Polynomial.coe_aeval_eq_eval, poly_deriv_eq_lem_86, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem has_deriv_eq_of_mvpoly_poly_lem_6 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : IsIdealEqPred24 Λ (z + t • v))
    (b : MatrixLinearNs2040) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + s • v)) b)
      (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + t • v)) (Λ.val_iff_lem_160 v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.val_iff_lem_160 v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := mvpoly_poly_has_deriv_eq_lem_6 Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def mvpolyPolyAbsDef_76 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) (b : MatrixLinearNs2040) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + s • v)) b

theorem abs_prop_lem_22 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | IsIdealEqPred24 Λ (z + s • v)} := by
  have e : {s : ℂ | IsIdealEqPred24 Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [IsIdealEqPred24]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (has_deriv_deriv_eq_lem_14 (Λ.core_arithmetic_eq_lem_17920 i)).preimage (by fun_prop)

theorem abs_prop_lem_30 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) (hz : IsIdealEqPred24 Λ z) :
    IsPreconnected {s : ℂ | IsIdealEqPred24 Λ (z + s • v)} := by
  have hs : {s : ℂ | IsIdealEqPred24 Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ IsIdealEqPred24 Λ (z + s • v) := hs
    simp only [IsIdealEqPred24, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases h_eq_hyp_7176 : v i = 0
    · exact absurd (by simpa [h_eq_hyp_7176] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self h_eq_hyp_7176, mul_one]
  have hc := (Set.countable_iUnion fun i => (abelian_heights_eq_lem_2586 (Λ.core_arithmetic_eq_lem_17920 i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank complex_analytic_lt_lem).isPreconnected

theorem has_deriv_prop_of_abs_lem {l : ℂ} (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) (b : MatrixLinearNs2040) (s : ℂ)
    (hs : s ∈ {s : ℂ | IsIdealEqPred24 Λ (z + s • v)}) :
    HasDerivAt (mvpolyPolyAbsDef_76 Λ z v b) (mvpolyPolyAbsDef_76 Λ z v (Λ.val_iff_lem_160 v b) s) s :=
  has_deriv_eq_of_mvpoly_poly_lem_6 Λ z v s hs b

theorem abs_prop_lem_40 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) (b : MatrixLinearNs2040) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (mvpolyPolyAbsDef_76 Λ z v b)) (mvpolyPolyAbsDef_76 Λ z v ((Λ.val_iff_lem_160 v)^[n] b))
      {s : ℂ | IsIdealEqPred24 Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : iteratedDeriv n (mvpolyPolyAbsDef_76 Λ z v b) =ᶠ[𝓝 s] mvpolyPolyAbsDef_76 Λ z v ((Λ.val_iff_lem_160 v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((abs_prop_lem_22 Λ z v).mem_nhds hs) ih
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq]
    exact (has_deriv_prop_of_abs_lem Λ z v _ s hs).deriv

theorem complex_analytic_mem_of_ideal_lem {l : ℂ} (Λ : AbelianHeightsNs22 l) (p : Ideal MatrixLinearNs2040) (v : Fin 4 → ℂ) (core_arithmetic_eq_lem_15176 : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.val_iff_lem_160 v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact core_arithmetic_eq_lem_15176 _ (ih b hb)

theorem complex_analytic_prop_lem_86 {l : ℂ} (Λ : AbelianHeightsNs22 l) (i : Fin 4) :
    (Λ.abelianHeightsDef_14 i '' ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.abelianHeightsDef_14 i) ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((has_deriv_deriv_prop_lem_6 (Λ.core_arithmetic_eq_lem_17920 i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (complex_analytic_eq_lem_708 (Λ.core_arithmetic_eq_lem_17920 i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply complex_analytic_eq_lem_862 (Λ.core_arithmetic_eq_lem_17920 i) (PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) ((Λ.core_arithmetic_eq_lem_17920 i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.core_arithmetic_eq_lem_17920 i).ω₁ / 2, (Λ.core_arithmetic_eq_lem_17920 i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [AbelianHeightsNs22.abelianHeightsDef_14] using h

end

end AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408 AbelianHeightsNs446.MatrixLinearNs1640.Z Filter Topology

theorem complex_analytic_eq_lem_274 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsMvpolyPolyHasDerivEqPred := by
  intro l Λ z v t b ht
  exact has_deriv_eq_of_mvpoly_poly_lem_6 Λ z v t ht b

theorem complex_analytic_eq_lem_158 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsIdealMemPred18 := by
  intro l Λ p z v hz core_arithmetic_eq_lem_15176 witt_subspace_prop_lem_538
  refine ⟨witt_subspace_prop_lem_538, fun b hb => ?_⟩
  have hUo := abs_prop_lem_22 Λ z v
  have hUc := abs_prop_lem_30 Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | IsIdealEqPred24 Λ (z + s • v)} := by
    show IsIdealEqPred24 Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | IsIdealEqPred24 Λ (z + s • v)} := by
    show IsIdealEqPred24 Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact witt_subspace_prop_lem_538
  have han : AnalyticOnNhd ℂ (mvpolyPolyAbsDef_76 Λ z v b) {s : ℂ | IsIdealEqPred24 Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (has_deriv_prop_of_abs_lem Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : mvpolyPolyAbsDef_76 Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (mvpolyPolyAbsDef_76 Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [abs_prop_lem_40 Λ z v b i h0]
      have := hz.2 _ (complex_analytic_mem_of_ideal_lem Λ p v core_arithmetic_eq_lem_15176 i b hb)
      simpa [mvpolyPolyAbsDef_76] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 matrix_linear_eq_of_mvpoly_poly_lem_12 h1
  simpa [mvpolyPolyAbsDef_76] using h

theorem complex_analytic_eq_lem_974 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsMvpolyPolyIdealNeZeroPred4 := by
  intro l Λ p F hF h_step_hyp_38824 coeff_ne_zero_of_val_lem htop
  obtain ⟨z0, h_step_hyp_21172⟩ := coeff_ne_zero_of_val_lem
  have core_arithmetic_eq_lem_7230 : ∀ w : Fin 4 → ℂ, IsIdealEqPred24 Λ w → MvPolynomial.eval (fun i => Λ.abelianHeightsDef_14 i (w i)) F = 0 := by
    intro w hw
    have core_arithmetic_eq_lem_15176 : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := complex_analytic_eq_lem_158 l Λ p z0 (w - z0) h_step_hyp_21172 core_arithmetic_eq_lem_15176 (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ h_step_hyp_38824
    rw [mvpolyPolyDef_1246, MvPolynomial.aeval_rename,
      show (Λ.IsSuppAbsLePred w ∘ Fin.castAdd 4) = fun i => Λ.abelianHeightsDef_14 i (w i) from funext fun i => abelian_heights_eq_lem_2708 Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (complex_analytic_prop_lem_86 Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.abelianHeightsDef_14 i (w i) from funext fun i => (hwx i).symm]
  exact core_arithmetic_eq_lem_7230 w hw

end AbelianHeightsNs446.MatrixLinearNs1640
