import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly
import Proofs.Weierstrass.WeierstrassDerivationMvpolyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs1321

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z Filter Topology

noncomputable section

theorem complex_lem_310 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem complex_lt_lem_2 : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem complex_lem_255 (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((complex_lem_310 L).isConnected_compl_of_one_lt_rank complex_lt_lem_2).isPreconnected

theorem complex_lem_201 (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem weierstrass_deriv_of_complex_lem_6 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((complex_lem_201 L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem weierstrass_eq_of_complex_lem_26 (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have h_step_26621 := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun h_step_10583 => hw ⟨h_step_10583, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at h_step_26621
  revert h_step_26621
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem weierstrass_deriv_of_complex_lem_7 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := complex_lem_201 L
  have h_step_12493 : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have h_step_2030 : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (h_step_12493 u hu).pow 2
      have h2 := weierstrass_deriv_of_complex_lem_6 L hu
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
  have h_step_15177 : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (weierstrass_deriv_of_complex_lem_6 L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have aux_sym_8602 : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra aux_sym_8036
    have aux_sym_398 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(h_step_15177 u hu).eventually_ne aux_sym_8036, hUo.mem_nhds hu] with x hx hxU
      have := h_step_2030 x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (complex_lem_255 L) hu aux_sym_398
    apply weierstrass_eq_of_complex_lem_26 L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (complex_lem_255 L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := h_step_12493 w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (aux_sym_8602 w hw)
  rwa [e] at this

theorem poly_eval_eq_of_complex_lem_3 (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (aux_sym_1134 L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [aux_sym_1134, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem mvpoly_complex_lem_31 {l : ℂ} (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : complexDef_528 Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.aux_sym_18 (z + s • v) k)
      (MvPolynomial.aeval (Λ.aux_sym_18 (z + t • v)) (Λ.aux_sym_3308 v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.aux_sym_7739 i).lattice := by simpa using ht i
    have aux_sym_7472 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((weierstrass_deriv_of_complex_lem_6 _ hi).comp t aux_sym_7472).sub_const   (aux_decl_67 l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = aux_sym_1878 i := rfl
    rw [e, eq_of_complex_lem_927, show (fun s : ℂ => Λ.aux_sym_18 (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.aux_decl_281 i (z i + s * v i) from funext fun s => by rw [eq_of_complex_lem_947]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, aux_sym_5721, MvPolynomial.aeval_X, eq_of_complex_lem_159, AuxNs420.complexDef_3, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.aux_sym_7739 i).lattice := by simpa using ht i
    have aux_sym_7472 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((weierstrass_deriv_of_complex_lem_7 _ hi).comp t aux_sym_7472).div_const   2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = aux_sym_5721 i := rfl
    rw [e, poly_aeval_eq_of_complex_lem_6, show (fun s : ℂ => Λ.aux_sym_18 (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.complexDef_3 i (z i + s * v i) from funext fun s => by rw [eq_of_complex_lem_159]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply,  aux_sym_1878, MvPolynomial.aeval_X, eq_of_complex_lem_947,
      AuxNs420.aux_decl_281, AuxNs420.aux_sym_3081, Polynomial.coe_aeval_eq_eval, poly_eval_eq_of_complex_lem_3, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem deriv_of_complex_lem_4 {l : ℂ} (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : complexDef_528 Λ (z + t • v))
    (b : aux_sym_7951) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.aux_sym_18 (z + s • v)) b)
      (MvPolynomial.aeval (Λ.aux_sym_18 (z + t • v)) (Λ.aux_sym_3308 v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.aux_sym_3308 v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := mvpoly_complex_lem_31 Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def mvpolyComplexAevalDef_17 {l : ℂ} (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) (b : aux_sym_7951) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.aux_sym_18 (z + s • v)) b

theorem complex_lem_79 {l : ℂ} (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | complexDef_528 Λ (z + s • v)} := by
  have e : {s : ℂ | complexDef_528 Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.aux_sym_7739 i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [complexDef_528]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (complex_lem_201 (Λ.aux_sym_7739 i)).preimage (by fun_prop)

theorem complex_lem_160 {l : ℂ} (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) (hz : complexDef_528 Λ z) :
    IsPreconnected {s : ℂ | complexDef_528 Λ (z + s • v)} := by
  have hs : {s : ℂ | complexDef_528 Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.aux_sym_7739 i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ complexDef_528 Λ (z + s • v) := hs
    simp only [complexDef_528, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases h_step_41242 : v i = 0
    · exact absurd (by simpa [h_step_41242] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self h_step_41242, mul_one]
  have hc := (Set.countable_iUnion fun i => (complex_lem_310 (Λ.aux_sym_7739 i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank complex_lt_lem_2).isPreconnected

theorem deriv_of_complex_lem_10 {l : ℂ} (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) (b : aux_sym_7951) (s : ℂ)
    (hs : s ∈ {s : ℂ | complexDef_528 Λ (z + s • v)}) :
    HasDerivAt (mvpolyComplexAevalDef_17 Λ z v b) (mvpolyComplexAevalDef_17 Λ z v (Λ.aux_sym_3308 v b) s) s :=
  deriv_of_complex_lem_4 Λ z v s hs b

theorem complex_deriv_lem_128 {l : ℂ} (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) (b : aux_sym_7951) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (mvpolyComplexAevalDef_17 Λ z v b)) (mvpolyComplexAevalDef_17 Λ z v ((Λ.aux_sym_3308 v)^[n] b))
      {s : ℂ | complexDef_528 Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have aux_sym_398 : iteratedDeriv n (mvpolyComplexAevalDef_17 Λ z v b) =ᶠ[𝓝 s] mvpolyComplexAevalDef_17 Λ z v ((Λ.aux_sym_3308 v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((complex_lem_79 Λ z v).mem_nhds hs) ih
    rw [aux_sym_398.deriv_eq]
    exact (deriv_of_complex_lem_10 Λ z v _ s hs).deriv

theorem aux_sym_707 {l : ℂ} (Λ : AuxNs420 l) (p : Ideal aux_sym_7951) (v : Fin 4 → ℂ) (aux_sym_6589 : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.aux_sym_3308 v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact aux_sym_6589 _ (ih b hb)

theorem complex_lem_236 {l : ℂ} (Λ : AuxNs420 l) (i : Fin 4) :
    (Λ.aux_decl_281 i '' ((Λ.aux_sym_7739 i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.aux_decl_281 i) ((Λ.aux_sym_7739 i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((weierstrass_deriv_of_complex_lem_6 (Λ.aux_sym_7739 i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (complex_lem_255 (Λ.aux_sym_7739 i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply weierstrass_eq_of_complex_lem_26 (Λ.aux_sym_7739 i) (PeriodPair.weierstrassP (Λ.aux_sym_7739 i) ((Λ.aux_sym_7739 i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.aux_sym_7739 i).ω₁ / 2, (Λ.aux_sym_7739 i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [AuxNs420.aux_decl_281] using h

end

end aux_sym_8266.aux_sym_6392.AuxNs1321

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs1321 aux_sym_8266.aux_sym_6392.Z Filter Topology

theorem aux_lem_8989 : aux_sym_8266.aux_sym_6392.Z.mvpolyComplexDerivDef_3 := by
  intro l Λ z v t b ht
  exact deriv_of_complex_lem_4 Λ z v t ht b

theorem aux_lem_5513 : aux_sym_8266.aux_sym_6392.Z.idealComplexDef_13 := by
  intro l Λ p z v hz aux_sym_6589 aux_sym_6080
  refine ⟨aux_sym_6080, fun b hb => ?_⟩
  have hUo := complex_lem_79 Λ z v
  have hUc := complex_lem_160 Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | complexDef_528 Λ (z + s • v)} := by
    show complexDef_528 Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | complexDef_528 Λ (z + s • v)} := by
    show complexDef_528 Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact aux_sym_6080
  have han : AnalyticOnNhd ℂ (mvpolyComplexAevalDef_17 Λ z v b) {s : ℂ | complexDef_528 Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (deriv_of_complex_lem_10 Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have aux_sym_398 : mvpolyComplexAevalDef_17 Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (mvpolyComplexAevalDef_17 Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [complex_deriv_lem_128 Λ z v b i h0]
      have := hz.2 _ (aux_sym_707 Λ p v aux_sym_6589 i b hb)
      simpa [mvpolyComplexAevalDef_17] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 aux_sym_398 h1
  simpa [mvpolyComplexAevalDef_17] using h

theorem aux_lem_31381 : aux_sym_8266.aux_sym_6392.Z.mvpolyIdealComplexDef_33 := by
  intro l Λ p F hF h_step_34296 aux_sym_8036 htop
  obtain ⟨z0, h_step_18726⟩ := aux_sym_8036
  have aux_sym_3246 : ∀ w : Fin 4 → ℂ, complexDef_528 Λ w → MvPolynomial.eval (fun i => Λ.aux_decl_281 i (w i)) F = 0 := by
    intro w hw
    have aux_sym_6589 : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := aux_lem_5513 l Λ p z0 (w - z0) h_step_18726 aux_sym_6589 (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ h_step_34296
    rw [mvpolyAlgHomComplexDef_14, MvPolynomial.aeval_rename,
      show (Λ.aux_sym_18 w ∘ Fin.castAdd 4) = fun i => Λ.aux_decl_281 i (w i) from funext fun i => eq_of_complex_lem_947 Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (complex_lem_236 Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.aux_decl_281 i (w i) from funext fun i => (hwx i).symm]
  exact aux_sym_3246 w hw

end aux_sym_8266.aux_sym_6392
