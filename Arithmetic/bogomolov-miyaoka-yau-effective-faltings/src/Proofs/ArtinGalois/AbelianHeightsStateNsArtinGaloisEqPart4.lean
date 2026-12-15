import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace ArtinGaloisNs1756
open MvPolynomial IntermediateField Height Filter Module

theorem artin_galois_eq_lem_7558 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    (S : Set M) (h : adjoin K (Subtype.val '' S) = M) : adjoin K S = ⊤ :=
  lift_injective M (by rw [lift_adjoin, IntermediateField.lift_top, h])

theorem mvpoly_poly_eq_lem_526 {ι R S : Type} [CommRing R] [CommRing S] (P : Polynomial (MvPolynomial ι ℤ))
    (W : ι → R) (f : R →+* S) :
    (P.map (eval₂Hom (Int.castRingHom R) W)).map f =
      P.map (eval₂Hom (Int.castRingHom S) fun i => f (W i)) := by
  rw [Polynomial.map_map, comp_eval₂Hom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem log_height_coeff_le_of_mvpoly_poly_lem {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E)
    (s : Finset (Fin 2 →₀ ℕ)) : ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ logHeightSuppCoeffDef G := by
  classical
  calc ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ ∑ m ∈ s ∪ G.support, logHeight₁ (G.coeff m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => zero_le_logHeight₁ _)
    _ = logHeightSuppCoeffDef G := by
      unfold logHeightSuppCoeffDef
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro m _ hm
      rw [notMem_support_iff.mp hm, logHeight₁_zero]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

structure ArtinGaloisNs2700 (g a : A) (w : B) (n k : ℕ) : Type 1 where
  E : Type
  L : Type
  [artinGaloisDef_1418 : Field E]
  [coreArithmeticDef_1968 : NumberField E]
  [fL : Field L]
  [val_fld_3006 : Algebra E L]
  t : A →+* E
  ρ : B →+* L
  z : Fin 2 → L
  G : MvPolynomial (Fin 2) E
  tr : Algebra.Transcendental E L
  gen : CoreArithmeticNs18 t ρ
  hw : ρ w ≠ 0
  hg : t g ≠ 0
  pl : MatrixLinearNs1476 n z G
  matrix_linear_mem_of_mvpoly_poly_lem_134 : (k : ℝ) * (logHeightSuppCoeffDef G + finrank ℚ E) < logHeight₁ (t a)

attribute [instance] ArtinGaloisNs2700.artinGaloisDef_1418 ArtinGaloisNs2700.coreArithmeticDef_1968 ArtinGaloisNs2700.fL ArtinGaloisNs2700.val_fld_3006

theorem ideal_exists_of_prime_lem (hLE : IsWittSubspaceExistsPred50) (hLP : PolynomialRingsNs1724) (h_step_hyp_6232 : IsMvpolyPolyExistsPred96) (h_step_hyp_57458 : ArtinGaloisNs68)
    (val_fld_5316 : IsMvpolyPolyLogHeightExistsPred) (h_step_hyp_3308 : AbelianHeightsNs158) (g a : A) (u w : B) (N n : ℕ)
    (hft : Algebra.FiniteType A B) (IsPolyCoeffNatDegLePred6 : IsMvpolyPolyLogExistsPred16 A u w N) (h_step_hyp_19934 : IsRigid B g)
    (hb : ∀ k, Nonempty (ArtinGaloisNs2700 g a w n k)) : False := by
  let X : ∀ k, ArtinGaloisNs2700 g a w n k := fun k => Classical.choice (hb k)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨K, _, e, he⟩ := (hLE 𝒰 (fun k => (X k).E)).1
  obtain ⟨Ω, _, ℓ, hℓ⟩ := (hLE 𝒰 (fun k => (X k).L)).1
  obtain ⟨hK0, ψ, hψ⟩ := (hLE 𝒰 (fun k => (X k).L)).2 (fun k => (X k).E) K Ω e ℓ
    (fun k => algebraMap (X k).E (X k).L) he hℓ
  have : CharZero K := hK0 (fun k => inferInstance)
  let _ : Algebra K Ω := ψ.toAlgebra
  have h_eq_hyp_1154 : ∀ v, algebraMap K Ω (e v) = ℓ fun k => algebraMap (X k).E (X k).L (v k) := hψ
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_step_hyp_22936, h_step_hyp_38466⟩ := hLP 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ
    he hℓ h_eq_hyp_1154 n (fun k => (X k).G) (fun k => ⟨(X k).pl.2.1, (X k).pl.2.2.2⟩)
  obtain ⟨⟨j, hj⟩, hadj⟩ := h_step_hyp_6232 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ he hℓ h_eq_hyp_1154
    A B u w N n (fun k => (X k).t) (fun k => (X k).ρ) (fun i k => (X k).z i) (fun k => (X k).G)
    hft IsPolyCoeffNatDegLePred6 (fun k => ⟨(X k).tr, (X k).gen, (X k).hw, (X k).pl⟩)
  let h_step_hyp_6886 : B →+* Ω := ℓ.comp (RingHom.pi fun k => (X k).ρ)
  let convexMeasureDef_126 : A →+* K := e.comp (RingHom.pi fun k => (X k).t)
  let M : IntermediateField K Ω := adjoin K (Set.range h_step_hyp_6886)
  have h_eq_hyp_3164 : M = adjoin K (Set.range fun i => ℓ fun k => (X k).z i) := hadj
  have h_step_hyp_58938 : ∀ i, (ℓ fun k => (X k).z i) ∈ M := fun i => by
    rw [h_eq_hyp_3164]; exact subset_adjoin _ _ ⟨i, rfl⟩
  let core_arithmetic_eq_of_matrix_lem_184 : Fin 2 → M := fun i => ⟨_, h_step_hyp_58938 i⟩
  let ρ' : B →+* M := h_step_hyp_6886.codRestrict M (fun b => subset_adjoin _ _ ⟨b, rfl⟩)
  have hgen : CoreArithmeticNs18 convexMeasureDef_126 ρ' := by
    refine ⟨RingHom.ext fun x => Subtype.ext ?_, artin_galois_eq_lem_7558 M _ ?_⟩
    · have hx := fun k => RingHom.congr_fun (X k).gen.1 x
      show (ℓ fun k => (X k).ρ (algebraMap A B x)) = algebraMap K Ω (e fun k => (X k).t x)
      rw [h_eq_hyp_1154]
      congr 1
      funext k
      exact hx k
    · rw [← Set.range_comp]
      rfl
  have h_step_hyp_52800 : MatrixLinearNs1476 n core_arithmetic_eq_of_matrix_lem_184 H := by
    refine ⟨artin_galois_eq_lem_7558 M _ ?_, h_ne_zero_hyp_280, ?_, h_tot_deg_hyp_2⟩
    · rw [← Set.range_comp]
      exact h_eq_hyp_3164.symm
    · apply Subtype.val_injective
      have h1 := comp_aeval_apply core_arithmetic_eq_of_matrix_lem_184 M.val H
      have h2 := h_step_hyp_38466 (fun i k => (X k).z i)
      have h3 : (fun k => aeval (fun i => (X k).z i) (X k).G) = 0 := funext fun k => (X k).pl.2.2.1
      show M.val (aeval core_arithmetic_eq_of_matrix_lem_184 H) = M.val 0
      rw [h1, map_zero]
      exact h2.trans (by rw [h3, map_zero])
  have matrix_linear_mem_lem_1702 : Algebra.Transcendental K M :=
    ⟨⟨core_arithmetic_eq_of_matrix_lem_184 j, fun h => hj ((isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr h)⟩⟩
  have core_arithmetic_eq_lem_3266 : convexMeasureDef_126 g ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := ((he.2 _).1 h).exists
    exact (X k).hg hk
  let ι := (↑H.support : Type)
  let W : ι → ∀ k, (X k).E := fun m k => ((X k).G).coeff m.1
  let IsMvpolyPolyLtPred22 : ι → K := fun m => e (W m)
  let IsCoreArithmeticLePred110 : Subfield K := Subfield.closure (Set.range IsMvpolyPolyLtPred22)
  have hcoeff : ∀ m, H.coeff m ∈ IsCoreArithmeticLePred110 := by
    intro m
    by_cases hm : m ∈ H.support
    · rw [h_step_hyp_22936 m]
      exact Subfield.subset_closure ⟨⟨m, hm⟩, rfl⟩
    · rw [notMem_support_iff.mp hm]
      exact zero_mem _
  have halg := h_step_hyp_57458 A B K M g a convexMeasureDef_126 ρ' n core_arithmetic_eq_of_matrix_lem_184 H IsCoreArithmeticLePred110 h_step_hyp_19934 matrix_linear_mem_lem_1702 core_arithmetic_eq_lem_3266 hgen h_step_hyp_52800 hcoeff
  obtain ⟨P, hP0, h_sum_mem_hyp_40⟩ := val_fld_5316 ι K IsMvpolyPolyLtPred22 (convexMeasureDef_126 a) halg
  obtain ⟨c, hc⟩ := h_step_hyp_3308 ι P
  let Q := P.map (eval₂Hom (Int.castRingHom (∀ k, (X k).E)) W)
  have hQe : P.map (eval₂Hom (Int.castRingHom K) IsMvpolyPolyLtPred22) = Q.map e := (mvpoly_poly_eq_lem_526 P W e).symm
  have h_coeff_mem_hyp_6 : ∀ k, Q.map (Pi.evalRingHom (fun k => (X k).E) k) =
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) := fun k =>
    mvpoly_poly_eq_lem_526 P W _
  let T : ∀ k, (X k).E := fun k => (X k).t a
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ᶠ k in (𝒰 : Filter ℕ),
      (P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k)).IsRoot ((X k).t a) := by
    rw [hQe] at h_sum_mem_hyp_40
    have h0 : e (Q.eval T) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact h_sum_mem_hyp_40
    filter_upwards [(he.2 _).1 h0] with k hk
    rw [← h_coeff_mem_hyp_6 k, Polynomial.IsRoot, Polynomial.eval_map]
    show Polynomial.eval₂ (Pi.evalRingHom _ k) (Pi.evalRingHom _ k T) Q = 0
    rw [Polynomial.eval₂_at_apply]
    exact hk
  have hnz : ∀ᶠ k in (𝒰 : Filter ℕ),
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) ≠ 0 := by
    rw [hQe] at hP0
    obtain ⟨i, hi⟩ : ∃ i, (Q.map e).coeff i ≠ 0 := by
      by_contra hh
      apply hP0
      ext i
      rw [Polynomial.coeff_zero]
      by_contra h'
      exact hh ⟨i, h'⟩
    rw [Polynomial.coeff_map] at hi
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ k in 𝒰, ¬ Q.coeff i k = 0 :=
      Ultrafilter.eventually_not.mpr fun hh => hi ((he.2 _).2 hh)
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with k hk witt_subspace_eq_zero_lem_174
    apply hk
    have := congrArg (fun p => Polynomial.coeff p i) ((h_coeff_mem_hyp_6 k).trans witt_subspace_eq_zero_lem_174)
    simpa [Polynomial.coeff_map] using this
  have h_eq_hyp_6426 : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), |c| < (k : ℝ) :=
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop |c|)
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, prop_fld_1940⟩ := (witt_subspace_prop_of_mvpoly_poly_lem_138.and (hnz.and h_eq_hyp_6426)).exists
  have hb1 := hc (X k).E (fun m => W m k) ((X k).t a) core_arithmetic_eq_lem_1694 schemes_curves_mem_lem_272
  have hb2 := (X k).matrix_linear_mem_of_mvpoly_poly_lem_134
  have hS : ∑ i : ι, logHeight₁ (W i k) ≤ logHeightSuppCoeffDef (X k).G := by
    have := log_height_coeff_le_of_mvpoly_poly_lem (X k).G H.support
    rwa [← Finset.sum_coe_sort H.support] at this
  have hS0 : 0 ≤ ∑ i : ι, logHeight₁ (W i k) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hd : (1 : ℝ) ≤ finrank ℚ (X k).E := Nat.one_le_cast.mpr finrank_pos
  have e1 : c * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have e2 : |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (logHeightSuppCoeffDef (X k).G + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have matrix_linear_eq_lem_9940 : |c| * (logHeightSuppCoeffDef (X k).G + finrank ℚ (X k).E) <
      k * (logHeightSuppCoeffDef (X k).G + finrank ℚ (X k).E) :=
    mul_lt_mul_of_pos_right prop_fld_1940 (by linarith)
  linarith

end

end ArtinGaloisNs1756

theorem ArtinGaloisNs1756 : IsCoreArithmeticEqPred1512 := by
  intro _ hLE hLP h_step_hyp_6232 h_step_hyp_57458 val_fld_5316 h_step_hyp_3308 A B _ _ _ g a u w N n hft IsPolyCoeffNatDegLePred6 h_step_hyp_19934
  by_contra coeff_ne_zero_of_val_lem
  refine _root_.Arithmetic2.SmoothCurve.AbelianHeightsStateNs.ArtinGaloisNs1756.ideal_exists_of_prime_lem hLE hLP h_step_hyp_6232 h_step_hyp_57458 val_fld_5316 h_step_hyp_3308
    g a u w N n hft IsPolyCoeffNatDegLePred6 h_step_hyp_19934 fun k => ?_
  by_contra hk
  apply coeff_ne_zero_of_val_lem
  refine ⟨k, fun E L _ _ _ _ t ρ z G matrix_linear_mem_lem_1702 hgen hw hg matrix_linear_eq_lem_8968 => ?_⟩
  by_contra hlt
  exact hk ⟨⟨E, L, t, ρ, z, G, matrix_linear_mem_lem_1702, hgen, hw, hg, matrix_linear_eq_lem_8968, not_le.mp hlt⟩⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
