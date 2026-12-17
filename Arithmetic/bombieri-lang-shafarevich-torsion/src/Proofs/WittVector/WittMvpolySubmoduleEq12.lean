import Proofs.WittVector.WittMvpolyMatrix30

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)

private lemma aux_eq_lem_6553 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (aux_sym_7550 : (k : ℝ) < t) :
    aux_sym_8070 p K n t k r = ⊥ := by
  have h : (submoduleDef_52 p (fun _ : κ => n) K 1 t ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [submoduleDef_52, mem_restrictSupport_iff] at h₁
    rw [submoduleDef_45, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ aux_sym_377 p 1 a := h₁ ha
    have e₂ : aux_sym_377 p 1 a ≤ k := h₂ ha
    linarith
  rw [aux_sym_8070, h, Submodule.map_bot]

private lemma coeff_of_witt_mvpoly_lem_4 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) P).coeff 0) =
      (wittMvpolyRingHomDef p K x P).coeff 0 := by
  let f : AuxNs536 K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (wittMvpolyRingHomDef p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, aux_sym_3790, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem aux_lem_22838 : wittMvpolyPrimeDef_55 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x aux_sym_7550 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [aux_eq_lem_6553 p (m + 1) _ (by exact_mod_cast aux_sym_7550), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have aux_sym_5952 : (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (aux_sym_343 ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := coeff_of_witt_mvpoly_lem_4 p m x (aux_sym_343 ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ aux_sym_5952)

end aux_sym_5167.AuxNs1036
