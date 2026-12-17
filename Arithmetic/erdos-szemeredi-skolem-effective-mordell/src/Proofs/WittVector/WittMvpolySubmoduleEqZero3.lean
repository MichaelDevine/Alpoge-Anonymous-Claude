module
public import Proofs.MvPolynomial.MvpolyPrimeSqrt
public import Proofs.WittVector.WittMvpolyRingHom3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem coeff_aeval_eq_zero_of_mvpoly_lem_9 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (wittDef_21 p K z) ((aeval (aux_sym_3790 p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : AuxStruct4 K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (wittDef_21 p K z)).toRingHom with hφ
  set T : WittVector p (AuxStruct4 K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (aux_sym_3790 p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (wittDef_21 p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, aux_sym_3790,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (aux_sym_3790 p (fun _ : ι => n) K) ρ) = 0 := by
    rw [AuxNs4345.aeval_of_mvpoly_lem_11, funext huni, ← AuxNs4345.aeval_of_mvpoly_lem_11, AuxNs4345.witt_aeval_eq_of_mvpoly_lem_2, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc

theorem aeval_eq_zero_of_alg_hom_lem_2 {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : aux_sym_384 dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : AuxStruct4 K dep) (hQ : Q ∈ submoduleDef_52 p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : aux_sym_87 dep) ∈ (Q.support : Set (aux_sym_87 dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, aux_sym_377, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)

theorem aux_lem_5225 : mvpolyPrimeEvalDef_4 := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_7383 R => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) with hφ
  have h0 : aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact aeval_eq_zero_of_alg_hom_lem_2 φ _
      (fun v => coeff_aeval_eq_zero_of_mvpoly_lem_9 z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) *
      submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this

end aux_sym_5167.AuxNs191
