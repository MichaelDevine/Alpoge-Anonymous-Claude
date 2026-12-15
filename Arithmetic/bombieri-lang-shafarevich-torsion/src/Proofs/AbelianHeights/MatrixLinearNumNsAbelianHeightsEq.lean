import Mathlib
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNumNs

open Filter Topology

noncomputable section

theorem abelian_heights_eq_lem_2586 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.mp this

theorem complex_analytic_eq_lem_708 (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((abelian_heights_eq_lem_2586 L).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected

theorem has_deriv_deriv_prop_lem_10 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have h := (L.differentiableOn_weierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [PeriodPair.deriv_weierstrassP] using h.hasDerivAt

theorem has_deriv_deriv_prop_lem_12 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L) (deriv (PeriodPair.derivWeierstrassP L) z) z :=
  ((L.differentiableOn_derivWeierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

theorem deriv_eq_zero_lem_96 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z * (deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2)) = 0 := by
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 := (has_deriv_deriv_prop_lem_12 L hz).pow 2
  have hp := has_deriv_deriv_prop_lem_10 L hz
  have h2 := (((hp.pow 3).const_mul (4 : ℂ)).sub (hp.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun w => PeriodPair.derivWeierstrassP L w ^ 2) =ᶠ[𝓝 z]
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃) := by
    filter_upwards [hU] with w hw
    exact L.derivWeierstrassP_sq w hw
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simp only [Nat.cast_ofNat] at this
  linear_combination (1 / 2 : ℂ) * this

theorem deriv_eq_lem_44 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (PeriodPair.derivWeierstrassP L) z = 6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := by
  have hUo : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have h_diff_on_diff_hyp_6 : DifferentiableOn ℂ (deriv (PeriodPair.derivWeierstrassP L)) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => ((L.analyticOnNhd_derivWeierstrassP w hw).deriv).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun w => deriv (PeriodPair.derivWeierstrassP L) w -
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) (L.lattice : Set ℂ)ᶜ := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    exact h_diff_on_diff_hyp_6.sub (((L.differentiableOn_weierstrassP.pow 2).const_mul 6).sub_const _)
  by_contra coeff_ne_zero_of_val_lem
  have hne' : deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2) ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 z] 0 := by
    filter_upwards [(han z hz).continuousAt.eventually_ne hne', hUo.mem_nhds hz] with w hw h_mem_hyp_2694
    exact (mul_eq_zero.1 (deriv_eq_zero_lem_96 L h_mem_hyp_2694)).resolve_right hw
  have witt_subspace_eq_zero_lem_174 := (L.analyticOnNhd_derivWeierstrassP).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (complex_analytic_eq_lem_708 L) hz matrix_linear_eq_of_mvpoly_poly_lem_12
  have hc : ContinuousAt (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) 0 :=
    (continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have ht : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa using this
  have polynomial_rings_eq_lem_2624 : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hw0
    have h_weighted_homog_hyp_8 : w ≠ 0 := hw0
    have h_finrank_le_hyp_36 : w ∉ L.lattice := by
      intro h; exact hw ⟨h, h_weighted_homog_hyp_8⟩
    have hd := L.derivWeierstrassPExcept_def (0 : L.lattice) w
    have h_step_hyp_21172 := witt_subspace_eq_zero_lem_174 h_finrank_le_hyp_36
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero] at hd h_step_hyp_21172
    rw [hd, h_step_hyp_21172, zero_add]
    field_simp
  exact two_ne_zero (tendsto_nhds_unique polynomial_rings_eq_lem_2624 ht)

theorem mvpoly_poly_has_deriv_eq_lem_2 {n : ℕ} (X : ℂ → Fin n → ℂ) (X' : Fin n → ℂ) (ζ : ℂ)
    (hX : ∀ j, HasDerivAt (fun w => X w j) (X' j) ζ) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun w => MvPolynomial.eval (X w) P)
      (∑ j, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv j P) * X' j) ζ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const ζ a
  | add p q hp hq =>
    simpa [map_add, Finset.sum_add_distrib, add_mul] using hp.fun_add hq
  | mul_X p j hp =>
    have h := hp.mul (hX j)
    have hs : ∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * X' i =
        (∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i p) * X' i) * X ζ j +
          MvPolynomial.eval (X ζ) p * X' j := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    rw [hs]
    simpa [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hX j)

section ArtinGaloisNs2456

variable {l : ℂ} (Λ : AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22 l)

theorem poly_deriv_eq_lem_10 (i : Fin 4) (x : ℂ) :
    Polynomial.eval x (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) =
      3 * (x + AbelianHeightsNs446.polynomial_rings_le_lem_2 l / 3) ^ 2 - (Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4 := by
  simp only [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_784 (x : Fin 8 → ℂ) (a : AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040) (q : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval a q) = Polynomial.eval (MvPolynomial.eval x a) q := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x : AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040 →ₐ[ℂ] ℂ) a q
  rw [← MvPolynomial.coe_aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
  exact h.symm

theorem sum_mem_lem_1734 (s : Finset (Fin 4)) (D : Fin 4 → Derivation ℂ AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040 AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040)
    (P : AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040) : (∑ i ∈ s, D i) P = ∑ i ∈ s, D i P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem mvpoly_poly_deriv_eq_lem_166 (x : Fin 8 → ℂ) (v : Fin 4 → ℂ) (P : AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040) :
    MvPolynomial.eval x (Λ.val_iff_lem_160 v P) = ∑ i, v i * (2 * x (Fin.natAdd 4 i) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.castAdd 4 i) P) +
      Polynomial.eval (x (Fin.castAdd 4 i)) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.natAdd 4 i) P)) := by
  rw [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.val_iff_lem_160, sum_mem_lem_1734, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.smul_apply, AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.mvpolyPolyDerivDef_18, Derivation.add_apply, smul_eq_mul]
  simp [MvPolynomial.smul_eval, polynomial_rings_eq_of_mvpoly_poly_lem_784, AbelianHeightsNs446.MatrixLinearNs1640.convexMeasureDef_152, AbelianHeightsNs446.MatrixLinearNs1640.artinGaloisDef_864]
  ring

theorem mvpoly_poly_has_deriv_eq_lem_4 (z v : Fin 4 → ℂ) (ζ : ℂ) (h : ∀ i, z i + ζ * v i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice)
    (P : AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040) :
    HasDerivAt (fun w => MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => z i + w * v i) P)
      (MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => z i + ζ * v i) (Λ.val_iff_lem_160 v P)) ζ := by
  have matrixLinearDef_1242 : ∀ i, HasDerivAt (fun w : ℂ => z i + w * v i) (v i) ζ := fun i => by
    simpa using ((hasDerivAt_id ζ).mul_const (v i)).const_add (z i)
  let X' : Fin 8 → ℂ := Fin.addCases (motive := fun _ => ℂ)
    (fun i => v i * PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (z i + ζ * v i))
    (fun i => v i * (3 * PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (z i + ζ * v i) ^ 2 - (Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4))
  have hX : ∀ j, HasDerivAt (fun w => Λ.IsSuppAbsLePred (fun i => z i + w * v i) j) (X' j) ζ := by
    intro j
    refine Fin.addCases (m := 4) (n := 4)
      (motive := fun j => HasDerivAt (fun w => Λ.IsSuppAbsLePred (fun i => z i + w * v i) j) (X' j) ζ)
      (fun i => ?_) (fun i => ?_) j
    · simp only [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.IsSuppAbsLePred, Fin.addCases_left, AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.abelianHeightsDef_14, X']
      have := ((has_deriv_deriv_prop_lem_10 _ (h i)).comp ζ (matrixLinearDef_1242 i)).sub_const (AbelianHeightsNs446.polynomial_rings_le_lem_2 l / 3)
      simpa [Function.comp_def, mul_comm] using this
    · simp only [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.IsSuppAbsLePred, Fin.addCases_right, AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.derivDef_4, X']
      have := ((has_deriv_deriv_prop_lem_12 _ (h i)).comp ζ (matrixLinearDef_1242 i)).div_const 2
      rw [deriv_eq_lem_44 _ (h i)] at this
      exact this.congr_deriv (by ring)
  convert mvpoly_poly_has_deriv_eq_lem_2 _ X' ζ hX P using 1
  have hs : ∀ g : Fin 8 → ℂ, ∑ j, g j =
      ∑ i : Fin 4, g (Fin.castAdd 4 i) + ∑ i : Fin 4, g (Fin.natAdd 4 i) :=
    fun g => by exact Fin.sum_univ_add (a := 4) (b := 4) g
  rw [mvpoly_poly_deriv_eq_lem_166, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.IsSuppAbsLePred, Fin.addCases_left, Fin.addCases_right, X', AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.abelianHeightsDef_14,
    AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs22.derivDef_4, poly_deriv_eq_lem_10]
  ring

def IsAbsEqPred44 (z v : Fin 4 → ℂ) : Set ℂ := {w | ∀ i, z i + w * v i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice}

theorem abelian_heights_eq_lem_1858 (z v : Fin 4 → ℂ) : IsOpen (IsAbsEqPred44 Λ z v) := by
  have : IsAbsEqPred44 Λ z v = ⋂ i, (fun w : ℂ => z i + w * v i) ⁻¹' ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ)ᶜ := by
    ext w; simp [IsAbsEqPred44]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    ((Λ.core_arithmetic_eq_lem_17920 i).isClosed_lattice.isOpen_compl).preimage (by fun_prop)

theorem combinatorics_graph_eq_lem_3410 (z v : Fin 4 → ℂ) (P : AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040) (k : ℕ) : ∀ ζ ∈ IsAbsEqPred44 Λ z v,
    iteratedDeriv k (fun w => MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => z i + w * v i) P) ζ =
      MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => z i + ζ * v i) ((⇑(Λ.val_iff_lem_160 v))^[k] P) := by
  induction k with
  | zero => intro ζ _; simp
  | succ k ih =>
    intro ζ hζ
    rw [iteratedDeriv_succ]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : iteratedDeriv k (fun w => MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => z i + w * v i) P)
        =ᶠ[𝓝 ζ] fun w => MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => z i + w * v i) ((⇑(Λ.val_iff_lem_160 v))^[k] P) := by
      filter_upwards [(abelian_heights_eq_lem_1858 Λ z v).mem_nhds hζ] with w hw using ih w hw
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq, (mvpoly_poly_has_deriv_eq_lem_4 Λ z v ζ hζ _).deriv, Function.iterate_succ_apply']

theorem mvpoly_poly_diff_on_eq_lem_4 (z v : Fin 4 → ℂ) (P : AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs2040) :
    DifferentiableOn ℂ (fun w => MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => z i + w * v i) P) (IsAbsEqPred44 Λ z v) :=
  fun ζ hζ => (mvpoly_poly_has_deriv_eq_lem_4 Λ z v ζ hζ P).differentiableAt.differentiableWithinAt

end ArtinGaloisNs2456

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNumNs
