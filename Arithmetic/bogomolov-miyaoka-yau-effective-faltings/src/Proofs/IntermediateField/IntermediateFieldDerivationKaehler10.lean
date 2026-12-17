import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs2608

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def aux_sym_4379 (t y : K) : F[X][X] →+* K := eval₂RingHom (eval₂RingHom (algebraMap F K) t) y

def aux_decl_984 (σ : F →+* ℂ) (z w : ℂ) : F[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom σ z) w

def AuxNs4317 (σ : F →+* ℂ) (z : ℂ) : Prop := ∀ p : F[X], p.eval₂ σ z = 0 → p = 0

theorem eq_of_ring_hom_alg_hom_lem_3 (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t y : K) :
    χ.comp (aux_sym_4379 t y) = aux_decl_984 σ (χ t) (χ y) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [aux_sym_4379, aux_decl_984, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [Polynomial.hom_eval₂, hχ]
  · simp [aux_sym_4379, aux_decl_984]

theorem clear (t : K) (p : (IntermediateField.adjoin F {t})[X]) :
    ∃ (R : F[X][X]) (c : F[X]), c.eval₂ (algebraMap F K) t ≠ 0 ∧
      R.map (eval₂RingHom (algebraMap F K) t) =
        C (c.eval₂ (algebraMap F K) t) * p.map (algebraMap (IntermediateField.adjoin F {t}) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨aux_sym_6736, c1, h1, e1⟩ := hp
    obtain ⟨aux_sym_7689, c2, h2, e2⟩ := hq
    refine ⟨C c2 * aux_sym_6736 + C c1 * aux_sym_7689, c1 * c2, ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h1 h2
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, Polynomial.map_add,
        map_C, map_C]
      simp only [coe_eval₂RingHom, eval₂_mul, C_mul]
      ring
  | monomial n a =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (a : K)).1 a.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : (a : K) = 0 := by rw [hrs, hs, div_zero]
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = 0 := this
      simp [ha]
    · refine ⟨monomial n r, s, by rwa [← aeval_def], ?_⟩
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = aeval t r / aeval t s := hrs
      rw [Polynomial.map_monomial, Polynomial.map_monomial, ha, C_mul_monomial, coe_eval₂RingHom,
        ← aeval_def, ← aeval_def, mul_div_cancel₀ _ hs]

theorem aux_ne_zero_lem_520 (t w : K) (hw : IsIntegral (IntermediateField.adjoin F {t}) w) :
    ∃ R : F[X][X], R ≠ 0 ∧ aux_sym_4379 t w R = 0 ∧ (w ≠ 0 → R.coeff 0 ≠ 0) := by
  obtain ⟨R, c, hc, e⟩ := clear t (minpoly (IntermediateField.adjoin F {t}) w)
  have hp := minpoly.ne_zero hw
  have aux_sym_398 : aux_sym_4379 t w R = 0 := by
    have : aux_sym_4379 t w R = (R.map (eval₂RingHom (algebraMap F K) t)).eval w := by
      rw [eval_map]; rfl
    rw [this, e, eval_mul, eval_C, eval_map]
    rw [show eval₂ (algebraMap (IntermediateField.adjoin F {t}) K) w
      (minpoly (IntermediateField.adjoin F {t}) w) = 0 from minpoly.aeval _ w, mul_zero]
  refine ⟨R, ?_, aux_sym_398, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, zero_eq_mul, C_eq_zero] at e
    rcases e with e | e
    · exact hc e
    · exact hp (Polynomial.map_injective _ (algebraMap _ K).injective (by simpa using e))
  · intro hw0 h0
    have := congrArg (fun q => q.coeff 0) e
    simp only [coeff_map, h0, map_zero, coeff_C_mul] at this
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 (minpoly.coeff_zero_ne_zero hw hw0)) this.symm

theorem aux_lem_249 (t y : K) (hy : IsIntegral (IntermediateField.adjoin F {t}) y) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ aux_sym_4379 t y Q = 0 ∧
      ∀ h : F[X][X], h ≠ 0 → aux_sym_4379 t y h = 0 → Q.natDegree ≤ h.natDegree := by
  classical
  obtain ⟨R, h_step_12408, hR, -⟩ := aux_ne_zero_lem_520 t y hy
  have hex : ∃ n, ∃ h : F[X][X], h ≠ 0 ∧ aux_sym_4379 t y h = 0 ∧ h.natDegree = n := ⟨_, R, h_step_12408, hR, rfl⟩
  obtain ⟨Q, h_step_17208, hQ, h_step_22423⟩ := Nat.find_spec hex
  exact ⟨Q, h_step_17208, hQ, fun h h0 he => h_step_22423 ▸ Nat.find_min' hex ⟨h, h0, he, rfl⟩⟩

theorem ne_zero_of_poly_lem_7 [CharZero F] (t y : K) (ht : Transcendental F t) (Q : F[X][X]) (h_step_17208 : Q ≠ 0)
    (hQ : aux_sym_4379 t y Q = 0) (aux_sym_2099 : ∀ h : F[X][X], h ≠ 0 → aux_sym_4379 t y h = 0 → Q.natDegree ≤ h.natDegree) :
    aux_sym_4379 t y (derivative Q) ≠ 0 := by
  intro hd
  have hn : Q.natDegree ≠ 0 := by
    intro hn
    rw [eq_C_of_natDegree_eq_zero hn] at hQ h_step_17208
    apply ht
    refine ⟨Q.coeff 0, fun h => h_step_17208 (by rw [h, C_0]), ?_⟩
    simpa [aux_sym_4379, aeval_def] using hQ
  have aux_sym_6653 : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
  exact absurd (aux_sym_2099 _ aux_sym_6653 hd) (not_le.2 (natDegree_derivative_lt hn))

theorem kernel (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_step_17208 : Q ≠ 0) (hQ : aux_sym_4379 t y Q = 0)
    (aux_sym_2099 : ∀ h : F[X][X], h ≠ 0 → aux_sym_4379 t y h = 0 → Q.natDegree ≤ h.natDegree) (z w : ℂ)
    (hz : AuxNs4317 σ z) (h_step_37359 : aux_decl_984 σ z w Q = 0) (h : F[X][X]) (he : aux_sym_4379 t y h = 0) :
    aux_decl_984 σ z w h = 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h = 0
  · simp [h0]
  have hle := aux_sym_2099 h h0 he
  set k := h.natDegree - Q.natDegree
  have h_step_28002 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_step_17208
  have hlh : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  set p := C Q.leadingCoeff * h
  set q := C h.leadingCoeff * Polynomial.X ^ k * Q
  have hp0 : p ≠ 0 := mul_ne_zero (by simpa using h_step_28002) h0
  have aux_sym_2439 : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_step_17208
  have hpd : p.natDegree = n := by
    rw [natDegree_mul (by simpa using h_step_28002) h0, natDegree_C, zero_add, hn]
  have h_step_8192 : q.natDegree = n := by
    rw [natDegree_mul (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_step_17208,
      natDegree_mul (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_C,
      natDegree_X_pow]
    omega
  have aux_sym_8921 : (p - q).degree < p.degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree aux_sym_2439, hpd, h_step_8192]
    · exact hp0
    · simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have he₁ : aux_sym_4379 t y (p - q) = 0 := by simp [p, q, he, hQ]
  have h_step_26525 : aux_decl_984 σ z w (p - q) = 0 := by
    by_cases h₁ : p - q = 0
    · rw [h₁, map_zero]
    · exact ih _ (hpd ▸ natDegree_lt_natDegree h₁ aux_sym_8921) _ he₁ rfl
  simp only [p, q, map_sub, map_mul, h_step_37359, mul_zero, sub_zero] at h_step_26525
  rcases mul_eq_zero.1 h_step_26525 with h2 | h2
  · exact absurd (hz _ (by simpa [aux_decl_984] using h2)) h_step_28002
  · exact h2

theorem eq_zero_of_intermediate_field_poly_lem_2 (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_step_17208 : Q ≠ 0) (hQ : aux_sym_4379 t y Q = 0)
    (aux_sym_2099 : ∀ h : F[X][X], h ≠ 0 → aux_sym_4379 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v) (z w : ℂ)
    (hz : AuxNs4317 σ z) (h_step_37359 : aux_decl_984 σ z w Q = 0) (h : F[X][X]) (he : aux_decl_984 σ z w h = 0) :
    aux_sym_4379 t y h = 0 := by
  by_contra aux_sym_8036
  obtain ⟨R, -, hR, h_step_12408⟩ := aux_ne_zero_lem_520 t (aux_sym_4379 t y h) (hint _)
  have h1 : aux_sym_4379 t y (R.comp h) = 0 := by
    simp only [aux_sym_4379, coe_eval₂RingHom, eval₂_comp] at hR ⊢
    exact hR
  have h2 := kernel σ t y Q h_step_17208 hQ aux_sym_2099 z w hz h_step_37359 _ h1
  simp only [aux_decl_984, coe_eval₂RingHom, eval₂_comp] at h2 he
  rw [he, eval₂_at_zero] at h2
  exact h_step_12408 aux_sym_8036 (hz _ h2)

end AuxNs2608

namespace AuxNs2608

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aux_sym_268 (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (ρ : F[X][X] →+* ℂ)
    (aux_sym_5181 : ∀ h, aux_sym_4379 t y h = 0 ↔ ρ h = 0) : ∃ χ : K →+* ℂ, χ.comp (aux_sym_4379 t y) = ρ := by
  classical
  set f := (aux_sym_4379 (F := F) t y).rangeRestrict
  have hs : Function.Surjective f := RingHom.rangeRestrict_surjective _
  let h_step_39995 : (aux_sym_4379 (F := F) t y).range →+* ℂ :=
    f.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨ρ, fun h hh => by
        rw [RingHom.mem_ker] at hh ⊢
        exact (aux_sym_5181 h).1 (by simpa [f] using congrArg Subtype.val hh)⟩
  have h_step_32397 : ∀ h, h_step_39995 (f h) = ρ h := fun h => RingHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hinj : Function.Injective h_step_39995 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨h, rfl⟩ := hs a
    rw [h_step_32397] at ha
    exact Subtype.ext (by simpa [f] using (aux_sym_5181 h).2 ha)
  have : IsFractionRing (aux_sym_4379 (F := F) t y).range K := by
    apply IsFractionRing.of_field
    intro v
    have aux_sym_6589 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 aux_sym_6589
    have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (aux_sym_4379 (F := F) t y).range := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨C Polynomial.X, by simp [aux_sym_4379]⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨Polynomial.X, by simp [aux_sym_4379]⟩
      | algebraMap r => exact ⟨C (C r), by simp [aux_sym_4379]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact ⟨⟨r, key r hr⟩, ⟨s, key s hs'⟩, rfl⟩
  refine ⟨IsFractionRing.lift (K := K) hinj, ?_⟩
  refine RingHom.ext fun h => ?_
  show IsFractionRing.lift (K := K) hinj (aux_sym_4379 t y h) = ρ h
  rw [← h_step_32397, ← IsFractionRing.lift_algebraMap (K := K) hinj (f h)]
  rfl

theorem poly_lem_161 [Countable F] : Countable F[X] := by
  exact Function.Injective.countable (f := Polynomial.toFinsupp) Polynomial.toFinsupp_injective

theorem complex_of_ring_hom_lem_4 [Countable F] (σ : F →+* ℂ) : {z : ℂ | ¬ AuxNs4317 σ z}.Countable := by
  have hsub : {z : ℂ | ¬ AuxNs4317 σ z} ⊆ ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, AuxNs4317, not_forall] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨p, hp0⟩, by simpa [IsRoot, eval_map] using hp⟩
  have := poly_lem_161 (F := F)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  exact (Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff σ.injective).2 p.2)).countable

theorem complex_of_ring_hom_lem [Countable F] (σ : F →+* ℂ) : Dense {z : ℂ | AuxNs4317 σ z} := by
  have := (complex_of_ring_hom_lem_4 σ).dense_compl ℂ
  simpa [Set.compl_ofPred] using this

theorem aux_lem_24141 (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t : K)
    (ht : Transcendental F t) : AuxNs4317 σ (χ t) := by
  intro p hp
  by_contra hp0
  apply ht
  refine ⟨p, hp0, ?_⟩
  apply χ.injective
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, hχ, hp]

end AuxNs2608


namespace AuxNs2608

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def aux_decl_298 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) : ℂ := aux_decl_984 σ v.1 v.2 Q

theorem aux_eq_lem_12996 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) :
    aux_decl_298 σ Q v = ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i := by
  simp [aux_decl_298, aux_decl_984, eval₂_eq_sum, Polynomial.sum_def, eval_map]

theorem complex_of_poly_ring_hom_lem (σ : F →+* ℂ) (Q : F[X][X]) (n : WithTop ℕ∞) : ContDiff ℂ n (aux_decl_298 σ Q) := by
  have e : aux_decl_298 σ Q = fun v => ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i :=
    funext (aux_eq_lem_12996 σ Q)
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) ((Q.coeff i).map σ) n
  simp only [coe_aeval_eq_eval] at h
  exact h.comp contDiff_fst

theorem complex_deriv_of_poly_lem (σ : F →+* ℂ) (h : F[X][X]) (g : ℂ → ℂ) (U : Set ℂ)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun z => aux_decl_984 σ z (g z) h) U :=
  ((complex_of_poly_ring_hom_lem σ h 1).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk hg)

theorem aux_decl_107 (σ : F →+* ℂ) (Q : F[X][X]) (z₀ w₀ : ℂ) (h0 : aux_decl_984 σ z₀ w₀ Q = 0)
    (hd : aux_decl_984 σ z₀ w₀ (derivative Q) ≠ 0) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ w₀ ∈ V ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ∈ V ∧ aux_decl_984 σ z (g z) Q = 0) ∧
        ∀ z ∈ U, ∀ w ∈ V, aux_decl_984 σ z w Q = 0 → w = g z := by
  have cdf : ContDiffAt ℂ 1 (aux_decl_298 σ Q) (z₀, w₀) := (complex_of_poly_ring_hom_lem σ Q 1).contDiffAt
  have aux_sym_2030 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have aux_sym_11019 : HasDerivAt (fun w => aux_decl_298 σ Q (z₀, w)) (aux_decl_984 σ z₀ w₀ (derivative Q)) w₀ := by
    have := (Q.map (eval₂RingHom σ z₀)).hasDerivAt w₀
    simpa [aux_decl_298, aux_decl_984, eval_map, derivative_map] using this
  have hinv : (fderiv ℂ (aux_decl_298 σ Q) (z₀, w₀) ∘SL ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => aux_decl_298 σ Q (z₀, w))
        (fderiv ℂ (aux_decl_298 σ Q) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
      (((complex_of_poly_ring_hom_lem σ Q 1).differentiable aux_sym_2030) (z₀, w₀)).hasFDerivAt.comp w₀
        (hasFDerivAt_prodMk_right z₀ w₀)
    have heq := h1.unique aux_sym_11019.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rw [heq]
    ext1
    simp
  set g := cdf.implicitFunction aux_sym_2030 hinv with hg
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction aux_sym_2030 hinv
  have aux_sym_6294 : g z₀ = w₀ := cdf.implicitFunction_apply_self aux_sym_2030 hinv
  have hcd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ 1 g z :=
    (cdf.contDiffAt_implicitFunction aux_sym_2030 hinv).eventually (by simp)
  have hcont : ContinuousAt g z₀ := (cdf.contDiffAt_implicitFunction aux_sym_2030 hinv).continuousAt
  have hpu : aux_decl_298 σ Q (z₀, w₀) = 0 := h0
  obtain ⟨U₁, V, hU₁, hz₁, hV, hw₁, hsub⟩ := mem_nhds_prod_iff'.1 hiff
  have hgV : g ⁻¹' V ∈ 𝓝 z₀ := hcont.preimage_mem_nhds (hV.mem_nhds (aux_sym_6294 ▸ hw₁))
  obtain ⟨U, h_step_25699, hU, h_step_25586⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hU₁.mem_nhds hz₁) hcd) hgV)
  refine ⟨U, V, g, hU, hV, h_step_25586, hw₁, fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hc : ContDiffAt ℂ 1 g z := (h_step_25699 hz).1.2
    exact (hc.differentiableAt one_ne_zero).differentiableWithinAt
  · refine ⟨(h_step_25699 hz).2, ?_⟩
    have := (hsub ⟨(h_step_25699 hz).1.1, (h_step_25699 hz).2⟩ : (z, g z) ∈ _)
    have h' := (this : aux_decl_298 σ Q (z, g z) = aux_decl_298 σ Q (z₀, w₀) ↔ g z = g z).2 rfl
    rw [hpu] at h'
    exact h'
  · have := (hsub ⟨(h_step_25699 hz).1.1, hw⟩ : (z, w) ∈ _)
    have h' := (this : aux_decl_298 σ Q (z, w) = aux_decl_298 σ Q (z₀, w₀) ↔ g z = w)
    exact (h'.1 (by rw [hpu]; exact hzw)).symm

end AuxNs2608

namespace AuxNs2608

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem eq_zero_of_poly_ring_hom_lem_6 [Countable F] (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_step_17208 : Q ≠ 0)
    (hQ : aux_sym_4379 t y Q = 0)
    (aux_sym_2099 : ∀ h : F[X][X], h ≠ 0 → aux_sym_4379 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (h_step_16691 : ∀ z ∈ U, aux_decl_984 σ z (g z) Q = 0) (h : F[X][X]) (he : aux_sym_4379 t y h = 0) :
    ∀ z ∈ U, aux_decl_984 σ z (g z) h = 0 :=
  Set.EqOn.of_subset_closure (s := U ∩ {z | AuxNs4317 σ z}) (t := U)
    (f := fun z => aux_decl_984 σ z (g z) h) (g := fun _ => (0 : ℂ))
    (fun z hz => kernel σ t y Q h_step_17208 hQ aux_sym_2099 z (g z) hz.2 (h_step_16691 z hz.1) h he)
    (complex_deriv_of_poly_lem σ h g U hg).continuousOn continuousOn_const
    Set.inter_subset_left ((complex_of_ring_hom_lem σ).open_subset_closure_inter hU)

theorem aux_lem_93 (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (v : K) :
    ∃ p : F[X][X] × F[X][X], aux_sym_4379 t y p.2 ≠ 0 ∧ v = aux_sym_4379 t y p.1 / aux_sym_4379 t y p.2 := by
  have aux_sym_6589 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 aux_sym_6589
  have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (aux_sym_4379 (F := F) t y).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨C Polynomial.X, by simp [aux_sym_4379]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Polynomial.X, by simp [aux_sym_4379]⟩
    | algebraMap r => exact ⟨C (C r), by simp [aux_sym_4379]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  by_cases hs0 : s = 0
  · exact ⟨(0, 1), by simp, by simp [hs0]⟩
  obtain ⟨a, rfl⟩ := key r hr
  obtain ⟨b, rfl⟩ := key s hs'
  exact ⟨(a, b), hs0, rfl⟩

theorem aux_eq_lem_128 (σ : F →+* ℂ) (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (aux_sym_5181 : ∀ h, aux_sym_4379 t y h = 0 → ∀ z ∈ U, aux_decl_984 σ z (g z) h = 0)
    (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (h_step_20209 : χ t ∈ U) (h_step_12398 : χ y = g (χ t))
    (u d : K) (hud : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (a b : F[X][X]) (hb : aux_sym_4379 t y b ≠ 0) (hu : u = aux_sym_4379 t y a / aux_sym_4379 t y b) :
    χ d = deriv (fun z => aux_decl_984 σ z (g z) a / aux_decl_984 σ z (g z) b) (χ t) := by
  classical
  set z₁ := χ t with hz₁
  have aux_sym_1515 : ∀ h, aux_decl_984 σ z₁ (g z₁) h = χ (aux_sym_4379 t y h) := by
    intro h
    rw [← h_step_12398, ← eq_of_ring_hom_alg_hom_lem_3 σ χ hχ t y]
    rfl
  have hdiff : ∀ h, DifferentiableAt ℂ (fun z => aux_decl_984 σ z (g z) h) z₁ := fun h =>
    (complex_deriv_of_poly_lem σ h g U hg).differentiableAt (hU.mem_nhds h_step_20209)
  have aux_sym_8036 : ∀ b, aux_sym_4379 t y b ≠ 0 → ∀ᶠ z in 𝓝 z₁, aux_decl_984 σ z (g z) b ≠ 0 := fun b hb =>
    (hdiff b).continuousAt.eventually_ne (by rw [aux_sym_1515]; exact (_root_.map_ne_zero χ).2 hb)
  choose r hr0 hr using aux_lem_93 t y hadj
  let φ : K → ℂ → ℂ := fun v z => aux_decl_984 σ z (g z) (r v).1 / aux_decl_984 σ z (g z) (r v).2
  have h_step_41252 : ∀ v a b, aux_sym_4379 t y b ≠ 0 → v = aux_sym_4379 t y a / aux_sym_4379 t y b →
      φ v =ᶠ[𝓝 z₁] fun z => aux_decl_984 σ z (g z) a / aux_decl_984 σ z (g z) b := by
    intro v a b hb aux_sym_6589
    have hk : aux_sym_4379 t y ((r v).1 * b - a * (r v).2) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have h2 : aux_sym_4379 t y a / aux_sym_4379 t y b = aux_sym_4379 t y (r v).1 / aux_sym_4379 t y (r v).2 := by
        rw [← aux_sym_6589]; exact hr v
      rw [div_eq_div_iff hb (hr0 v)] at h2
      exact h2.symm
    filter_upwards [hU.mem_nhds h_step_20209, aux_sym_8036 _ (hr0 v), aux_sym_8036 _ hb] with z hz h1 h2
    have := aux_sym_5181 _ hk z hz
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    show aux_decl_984 σ z (g z) (r v).1 / aux_decl_984 σ z (g z) (r v).2 = _
    rw [div_eq_div_iff h1 h2]
    exact this
  have hδ : ∀ v a b, aux_sym_4379 t y b ≠ 0 → v = aux_sym_4379 t y a / aux_sym_4379 t y b →
      deriv (φ v) z₁ = deriv (fun z => aux_decl_984 σ z (g z) a / aux_decl_984 σ z (g z) b) z₁ :=
    fun v a b hb aux_sym_6589 => (h_step_41252 v a b hb aux_sym_6589).deriv_eq
  have h_step_49406 : ∀ a b, aux_sym_4379 t y b ≠ 0 →
      DifferentiableAt ℂ (fun z => aux_decl_984 σ z (g z) a / aux_decl_984 σ z (g z) b) z₁ :=
    fun a b hb => (hdiff a).div (hdiff b) (by rw [aux_sym_1515]; exact (_root_.map_ne_zero χ).2 hb)
  have h_step_9483 : ∀ v, φ v z₁ = χ v := by
    intro v
    show aux_decl_984 σ z₁ (g z₁) (r v).1 / aux_decl_984 σ z₁ (g z₁) (r v).2 = χ v
    rw [aux_sym_1515, aux_sym_1515, ← map_div₀, ← hr v]
  letI : Algebra K ℂ := χ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← hχ]
    rfl
  let h_step_34975 : K →ₗ[F] ℂ :=
    { toFun := fun v => deriv (φ v) z₁
      map_add' := by
        intro v1 v2
        have hb1 := hr0 v1
        have hb2 := hr0 v2
        have e : v1 + v2 = aux_sym_4379 t y ((r v1).1 * (r v2).2 + (r v2).1 * (r v1).2) /
            aux_sym_4379 t y ((r v1).2 * (r v2).2) := by
          conv_lhs => rw [hr v1, hr v2]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1 hb2]
          ring
        show deriv (φ (v1 + v2)) z₁ = deriv (φ v1) z₁ + deriv (φ v2) z₁
        rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e,
          ← deriv_add (h_step_49406 _ _ hb1) (h_step_49406 _ _ hb2)]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [aux_sym_8036 _ hb1, aux_sym_8036 _ hb2] with z h1 h2
        simp only [Pi.add_apply, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]
        ring
      map_smul' := by
        intro c v
        have hb1 := hr0 v
        have e : c • v = aux_sym_4379 t y (C (C c) * (r v).1) / aux_sym_4379 t y (r v).2 := by
          conv_lhs => rw [hr v]
          rw [map_mul, Algebra.smul_def, mul_div_assoc]
          simp [aux_sym_4379]
        show deriv (φ (c • v)) z₁ = σ.toAlgebra.toSMul.smul c (deriv (φ v) z₁)
        rw [hδ _ _ _ hb1 e]
        have : (fun z => aux_decl_984 σ z (g z) (C (C c) * (r v).1) / aux_decl_984 σ z (g z) (r v).2) =
            fun z => σ c * (aux_decl_984 σ z (g z) (r v).1 / aux_decl_984 σ z (g z) (r v).2) := by
          funext z
          simp [aux_decl_984, mul_div_assoc]
        rw [this, deriv_const_mul _ (h_step_49406 _ _ hb1)]
        rfl }
  let D' : Derivation F K ℂ := Derivation.mk' h_step_34975 (by
    intro v1 v2
    have hb1 := hr0 v1
    have hb2 := hr0 v2
    have e : v1 * v2 = aux_sym_4379 t y ((r v1).1 * (r v2).1) / aux_sym_4379 t y ((r v1).2 * (r v2).2) := by
      conv_lhs => rw [hr v1, hr v2]
      rw [map_mul, map_mul, div_mul_div_comm]
    show deriv (φ (v1 * v2)) z₁ = χ v1 * deriv (φ v2) z₁ + χ v2 * deriv (φ v1) z₁
    rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e]
    have : (fun z => aux_decl_984 σ z (g z) ((r v1).1 * (r v2).1) / aux_decl_984 σ z (g z) ((r v1).2 * (r v2).2)) =
        φ v1 * φ v2 := by
      funext z
      simp only [Pi.mul_apply, φ, map_mul]
      rw [mul_div_mul_comm]
    have d1 : DifferentiableAt ℂ (φ v1) z₁ := h_step_49406 _ _ hb1
    have d2 : DifferentiableAt ℂ (φ v2) z₁ := h_step_49406 _ _ hb2
    rw [this, deriv_mul d1 d2, h_step_9483, h_step_9483]
    ring)
  have hD := congrArg D'.liftKaehlerDifferential hud
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hD
  have h_step_21322 : D' t = 1 := by
    show deriv (φ t) z₁ = 1
    rw [hδ t (C Polynomial.X) 1 (by simp) (by simp [aux_sym_4379])]
    simp [aux_decl_984]
  have h_step_32482 : D' u = deriv (fun z => aux_decl_984 σ z (g z) a / aux_decl_984 σ z (g z) b) z₁ := hδ u a b hb hu
  rw [h_step_21322, h_step_32482] at hD
  rw [hD]
  show χ d = χ d * 1
  rw [mul_one]

end AuxNs2608

theorem AuxNs2608 : auxDef_8649 := by
  intro G F K _ _ _ _ hK σ t y u d χ₀ ht hadj hud
  classical
  have h_step_40890 : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hfin : FiniteDimensional (IntermediateField.adjoin F {t}) K :=
    by
      have hK' := hK
      unfold auxDef_3164 at hK'
      exact (G.toAuxStruct230.aux_sym_6575 F K hK'.1).1 t ht
  have hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v := fun v =>
    IsIntegral.of_finite _ v
  obtain ⟨Q, h_step_17208, hQ, aux_sym_2099⟩ := AuxNs2608.aux_lem_249 t y (hint y)
  have h_step_20731 : ∀ χ : AuxNs43 K σ, ∀ h,
      AuxNs2608.aux_decl_984 σ (χ.1 t) (χ.1 y) h = χ.1 (AuxNs2608.aux_sym_4379 t y h) := by
    intro χ h
    rw [← AuxNs2608.eq_of_ring_hom_alg_hom_lem_3 σ χ.1 χ.2 t y]
    rfl
  have h0 : AuxNs2608.aux_decl_984 σ (χ₀.1 t) (χ₀.1 y) Q = 0 := by rw [h_step_20731, hQ, map_zero]
  have hd : AuxNs2608.aux_decl_984 σ (χ₀.1 t) (χ₀.1 y) (Polynomial.derivative Q) ≠ 0 := by
    rw [h_step_20731]
    exact (_root_.map_ne_zero _).2 (AuxNs2608.ne_zero_of_poly_lem_7 t y ht Q h_step_17208 hQ aux_sym_2099)
  obtain ⟨U₀, V, g, hU₀, hV, hz₀, hw₀, hg, hgU, huniq⟩ :=
    AuxNs2608.aux_decl_107 σ Q (χ₀.1 t) (χ₀.1 y) h0 hd
  have aux_sym_5181 := AuxNs2608.eq_zero_of_poly_ring_hom_lem_6 σ t y Q h_step_17208 hQ aux_sym_2099 U₀ hU₀ g hg
    (fun z hz => (hgU z hz).2)
  obtain ⟨⟨a, b⟩, hb, hu⟩ := AuxNs2608.aux_lem_93 t y hadj u
  simp only at hb hu
  have hyg : ∀ χ : AuxNs43 K σ, χ.1 t ∈ U₀ → χ.1 y ∈ V → χ.1 y = g (χ.1 t) := fun χ h1 h2 =>
    huniq _ h1 _ h2 (by rw [h_step_20731, hQ, map_zero])
  have aux_sym_7917 := AuxNs2608.complex_deriv_of_poly_lem σ b g U₀ hg
  set U := U₀ ∩ (fun z => AuxNs2608.aux_decl_984 σ z (g z) b) ⁻¹' {0}ᶜ with h_step_6651
  refine ⟨U, V, fun z => AuxNs2608.aux_decl_984 σ z (g z) a / AuxNs2608.aux_decl_984 σ z (g z) b,
    aux_sym_7917.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton, hV, ⟨hz₀, ?_⟩, hw₀,
    ?_, ?_, ?_⟩
  · show AuxNs2608.aux_decl_984 σ (χ₀.1 t) (g (χ₀.1 t)) b ≠ 0
    rw [← hyg χ₀ hz₀ hw₀, h_step_20731]
    exact (_root_.map_ne_zero _).2 hb
  · exact ((AuxNs2608.complex_deriv_of_poly_lem σ a g U₀ hg).mono Set.inter_subset_left).div
      (aux_sym_7917.mono Set.inter_subset_left) fun z hz => hz.2
  · intro χ h1 h2
    have hy := hyg χ h1.1 h2
    refine ⟨?_, AuxNs2608.aux_eq_lem_128 σ t y hadj U₀ hU₀ g hg aux_sym_5181 χ.1 χ.2 h1.1 hy u d hud a b
      hb hu⟩
    show χ.1 u = AuxNs2608.aux_decl_984 σ (χ.1 t) (g (χ.1 t)) a /
      AuxNs2608.aux_decl_984 σ (χ.1 t) (g (χ.1 t)) b
    rw [← hy, h_step_20731, h_step_20731, ← map_div₀, ← hu]
  · intro z hz hgen
    have h_step_5611 := hgU z hz.1
    obtain ⟨χ, hχ⟩ := AuxNs2608.aux_sym_268 t y hadj (AuxNs2608.aux_decl_984 σ z (g z)) fun h =>
      ⟨AuxNs2608.kernel σ t y Q h_step_17208 hQ aux_sym_2099 z (g z) hgen h_step_5611.2 h,
        AuxNs2608.eq_zero_of_intermediate_field_poly_lem_2 σ t y Q h_step_17208 hQ aux_sym_2099 hint z (g z) hgen h_step_5611.2 h⟩
    have happ : ∀ h, χ (AuxNs2608.aux_sym_4379 t y h) = AuxNs2608.aux_decl_984 σ z (g z) h := fun h =>
      RingHom.congr_fun hχ h
    have hσ : χ.comp (algebraMap F K) = σ := by
      refine RingHom.ext fun c => ?_
      have := happ (Polynomial.C (Polynomial.C c))
      simp only [AuxNs2608.aux_sym_4379, AuxNs2608.aux_decl_984, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at this
      exact this
    refine ⟨⟨χ, hσ⟩, ?_, ?_⟩
    · have := happ (Polynomial.C Polynomial.X)
      simpa [AuxNs2608.aux_sym_4379, AuxNs2608.aux_decl_984] using this
    · have := happ Polynomial.X
      simp only [AuxNs2608.aux_sym_4379, AuxNs2608.aux_decl_984, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] at this
      show χ y ∈ V
      rw [this]
      exact h_step_5611.1

end aux_sym_5167.AuxNs2369
