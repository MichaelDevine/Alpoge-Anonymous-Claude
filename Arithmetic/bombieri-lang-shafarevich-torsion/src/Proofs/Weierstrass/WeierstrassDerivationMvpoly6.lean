import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs4534

open Filter Topology

noncomputable section

theorem complex_lem_310 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.mp this

theorem complex_lem_255 (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((complex_lem_310 L).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected

theorem weierstrass_deriv_of_complex_lem_10 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have h := (L.differentiableOn_weierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [PeriodPair.deriv_weierstrassP] using h.hasDerivAt

theorem deriv_of_complex_lem_43 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L) (deriv (PeriodPair.derivWeierstrassP L) z) z :=
  ((L.differentiableOn_derivWeierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

theorem weierstrass_deriv_eq_zero_of_complex_lem_3 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z * (deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2)) = 0 := by
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 := (deriv_of_complex_lem_43 L hz).pow 2
  have hp := weierstrass_deriv_of_complex_lem_10 L hz
  have h2 := (((hp.pow 3).const_mul (4 : ℂ)).sub (hp.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun w => PeriodPair.derivWeierstrassP L w ^ 2) =ᶠ[𝓝 z]
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃) := by
    filter_upwards [hU] with w hw
    exact L.derivWeierstrassP_sq w hw
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simp only [Nat.cast_ofNat] at this
  linear_combination (1 / 2 : ℂ) * this

theorem weierstrass_deriv_eq_of_complex_lem_3 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (PeriodPair.derivWeierstrassP L) z = 6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := by
  have hUo : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have h_step_12493 : DifferentiableOn ℂ (deriv (PeriodPair.derivWeierstrassP L)) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => ((L.analyticOnNhd_derivWeierstrassP w hw).deriv).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun w => deriv (PeriodPair.derivWeierstrassP L) w -
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) (L.lattice : Set ℂ)ᶜ := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    exact h_step_12493.sub (((L.differentiableOn_weierstrassP.pow 2).const_mul 6).sub_const _)
  by_contra aux_sym_8036
  have hne' : deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2) ≠ 0 := sub_ne_zero.2 aux_sym_8036
  have aux_sym_398 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 z] 0 := by
    filter_upwards [(han z hz).continuousAt.eventually_ne hne', hUo.mem_nhds hz] with w hw h_step_34755
    exact (mul_eq_zero.1 (weierstrass_deriv_eq_zero_of_complex_lem_3 L h_step_34755)).resolve_right hw
  have aux_sym_6647 := (L.analyticOnNhd_derivWeierstrassP).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (complex_lem_255 L) hz aux_sym_398
  have hc : ContinuousAt (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) 0 :=
    (continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have ht : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa using this
  have aux_sym_4050 : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hw0
    have h_step_27701 : w ≠ 0 := hw0
    have h_step_10583 : w ∉ L.lattice := by
      intro h; exact hw ⟨h, h_step_27701⟩
    have hd := L.derivWeierstrassPExcept_def (0 : L.lattice) w
    have h_step_18726 := aux_sym_6647 h_step_10583
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero] at hd h_step_18726
    rw [hd, h_step_18726, zero_add]
    field_simp
  exact two_ne_zero (tendsto_nhds_unique aux_sym_4050 ht)

theorem mvpoly_deriv_of_complex_lem_3 {n : ℕ} (X : ℂ → Fin n → ℂ) (X' : Fin n → ℂ) (ζ : ℂ)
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

section AuxNs5395

variable {l : ℂ} (Λ : aux_sym_8266.aux_sym_6392.AuxNs420 l)

theorem poly_eval_of_complex_lem (i : Fin 4) (x : ℂ) :
    Polynomial.eval x (Polynomial.derivative (Λ.aux_sym_3081 i)) =
      3 * (x + aux_sym_8266.aux_decl_67 l / 3) ^ 2 - (Λ.aux_sym_7739 i).g₂ / 4 := by
  simp only [aux_sym_8266.aux_sym_6392.AuxNs420.aux_sym_3081, aux_sym_8266.aux_sym_6392.aux_sym_1134, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp

theorem aeval_eval_eq_lem_6 (x : Fin 8 → ℂ) (a : aux_sym_8266.aux_sym_6392.aux_sym_7951) (q : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval a q) = Polynomial.eval (MvPolynomial.eval x a) q := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x : aux_sym_8266.aux_sym_6392.aux_sym_7951 →ₐ[ℂ] ℂ) a q
  rw [← MvPolynomial.coe_aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
  exact h.symm

theorem sum_eq_of_derivation_finset_lem_15 (s : Finset (Fin 4)) (D : Fin 4 → Derivation ℂ aux_sym_8266.aux_sym_6392.aux_sym_7951 aux_sym_8266.aux_sym_6392.aux_sym_7951)
    (P : aux_sym_8266.aux_sym_6392.aux_sym_7951) : (∑ i ∈ s, D i) P = ∑ i ∈ s, D i P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem mvpoly_poly_eq_of_complex_lem_7 (x : Fin 8 → ℂ) (v : Fin 4 → ℂ) (P : aux_sym_8266.aux_sym_6392.aux_sym_7951) :
    MvPolynomial.eval x (Λ.aux_sym_3308 v P) = ∑ i, v i * (2 * x (Fin.natAdd 4 i) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.castAdd 4 i) P) +
      Polynomial.eval (x (Fin.castAdd 4 i)) (Polynomial.derivative (Λ.aux_sym_3081 i)) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.natAdd 4 i) P)) := by
  rw [aux_sym_8266.aux_sym_6392.AuxNs420.aux_sym_3308, sum_eq_of_derivation_finset_lem_15, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.smul_apply, aux_sym_8266.aux_sym_6392.AuxNs420.aux_sym_2286, Derivation.add_apply, smul_eq_mul]
  simp [MvPolynomial.smul_eval, aeval_eval_eq_lem_6, aux_sym_8266.aux_sym_6392.aux_sym_1878, aux_sym_8266.aux_sym_6392.aux_sym_5721]
  ring

theorem mvpoly_deriv_of_complex_lem_4 (z v : Fin 4 → ℂ) (ζ : ℂ) (h : ∀ i, z i + ζ * v i ∉ (Λ.aux_sym_7739 i).lattice)
    (P : aux_sym_8266.aux_sym_6392.aux_sym_7951) :
    HasDerivAt (fun w => MvPolynomial.eval (Λ.aux_sym_18 fun i => z i + w * v i) P)
      (MvPolynomial.eval (Λ.aux_sym_18 fun i => z i + ζ * v i) (Λ.aux_sym_3308 v P)) ζ := by
  have aux_sym_8385 : ∀ i, HasDerivAt (fun w : ℂ => z i + w * v i) (v i) ζ := fun i => by
    simpa using ((hasDerivAt_id ζ).mul_const (v i)).const_add (z i)
  let X' : Fin 8 → ℂ := Fin.addCases (motive := fun _ => ℂ)
    (fun i => v i * PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) (z i + ζ * v i))
    (fun i => v i * (3 * PeriodPair.weierstrassP (Λ.aux_sym_7739 i) (z i + ζ * v i) ^ 2 - (Λ.aux_sym_7739 i).g₂ / 4))
  have hX : ∀ j, HasDerivAt (fun w => Λ.aux_sym_18 (fun i => z i + w * v i) j) (X' j) ζ := by
    intro j
    refine Fin.addCases (m := 4) (n := 4)
      (motive := fun j => HasDerivAt (fun w => Λ.aux_sym_18 (fun i => z i + w * v i) j) (X' j) ζ)
      (fun i => ?_) (fun i => ?_) j
    · simp only [aux_sym_8266.aux_sym_6392.AuxNs420.aux_sym_18, Fin.addCases_left, aux_sym_8266.aux_sym_6392.AuxNs420.aux_decl_281, X']
      have := ((weierstrass_deriv_of_complex_lem_10 _ (h i)).comp ζ (aux_sym_8385 i)).sub_const (aux_sym_8266.aux_decl_67 l / 3)
      simpa [Function.comp_def, mul_comm] using this
    · simp only [aux_sym_8266.aux_sym_6392.AuxNs420.aux_sym_18, Fin.addCases_right, aux_sym_8266.aux_sym_6392.AuxNs420.complexDef_3, X']
      have := ((deriv_of_complex_lem_43 _ (h i)).comp ζ (aux_sym_8385 i)).div_const 2
      rw [weierstrass_deriv_eq_of_complex_lem_3 _ (h i)] at this
      exact this.congr_deriv (by ring)
  convert mvpoly_deriv_of_complex_lem_3 _ X' ζ hX P using 1
  have hs : ∀ g : Fin 8 → ℂ, ∑ j, g j =
      ∑ i : Fin 4, g (Fin.castAdd 4 i) + ∑ i : Fin 4, g (Fin.natAdd 4 i) :=
    fun g => by exact Fin.sum_univ_add (a := 4) (b := 4) g
  rw [mvpoly_poly_eq_of_complex_lem_7, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [aux_sym_8266.aux_sym_6392.AuxNs420.aux_sym_18, Fin.addCases_left, Fin.addCases_right, X', aux_sym_8266.aux_sym_6392.AuxNs420.aux_decl_281,
    aux_sym_8266.aux_sym_6392.AuxNs420.complexDef_3, poly_eval_of_complex_lem]
  ring

def aux_sym_8452 (z v : Fin 4 → ℂ) : Set ℂ := {w | ∀ i, z i + w * v i ∉ (Λ.aux_sym_7739 i).lattice}

theorem of_complex_lem_520 (z v : Fin 4 → ℂ) : IsOpen (aux_sym_8452 Λ z v) := by
  have : aux_sym_8452 Λ z v = ⋂ i, (fun w : ℂ => z i + w * v i) ⁻¹' ((Λ.aux_sym_7739 i).lattice : Set ℂ)ᶜ := by
    ext w; simp [aux_sym_8452]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    ((Λ.aux_sym_7739 i).isClosed_lattice.isOpen_compl).preimage (by fun_prop)

theorem of_complex_lem_498 (z v : Fin 4 → ℂ) (P : aux_sym_8266.aux_sym_6392.aux_sym_7951) (k : ℕ) : ∀ ζ ∈ aux_sym_8452 Λ z v,
    iteratedDeriv k (fun w => MvPolynomial.eval (Λ.aux_sym_18 fun i => z i + w * v i) P) ζ =
      MvPolynomial.eval (Λ.aux_sym_18 fun i => z i + ζ * v i) ((⇑(Λ.aux_sym_3308 v))^[k] P) := by
  induction k with
  | zero => intro ζ _; simp
  | succ k ih =>
    intro ζ hζ
    rw [iteratedDeriv_succ]
    have aux_sym_398 : iteratedDeriv k (fun w => MvPolynomial.eval (Λ.aux_sym_18 fun i => z i + w * v i) P)
        =ᶠ[𝓝 ζ] fun w => MvPolynomial.eval (Λ.aux_sym_18 fun i => z i + w * v i) ((⇑(Λ.aux_sym_3308 v))^[k] P) := by
      filter_upwards [(of_complex_lem_520 Λ z v).mem_nhds hζ] with w hw using ih w hw
    rw [aux_sym_398.deriv_eq, (mvpoly_deriv_of_complex_lem_4 Λ z v ζ hζ _).deriv, Function.iterate_succ_apply']

theorem mvpoly_complex_lem_25 (z v : Fin 4 → ℂ) (P : aux_sym_8266.aux_sym_6392.aux_sym_7951) :
    DifferentiableOn ℂ (fun w => MvPolynomial.eval (Λ.aux_sym_18 fun i => z i + w * v i) P) (aux_sym_8452 Λ z v) :=
  fun ζ hζ => (mvpoly_deriv_of_complex_lem_4 Λ z v ζ hζ P).differentiableAt.differentiableWithinAt

end AuxNs5395

end

end aux_sym_8266.aux_sym_6392.AuxNs4534
