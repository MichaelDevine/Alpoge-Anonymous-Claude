import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.CoreArithmetic.AbelianHeightsNs200MonoAbsEq
import Proofs.MatrixLinear.AbelianHeightsNs200DerivEqMvpoly

namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic2.V.EffectiveForm AbelianHeightsNs200
open Fintype (card)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)

namespace AbelianHeightsNs200

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 b P) : Bounded2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : Exceptional b t) : Exceptional b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

end AbelianHeightsNs200

theorem ArtinGaloisNs926 : AbelianHeightsNs200 := by
  intro hreg schemes_curves_eq_lem_3492 h_step_hyp_28640 h_lin_indep_not_hyp hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ IsPolyCoeffNatDegLePred6 x v htan
  by_cases hex : Exceptional (wittSubspaceDef_714 g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨h_step_hyp_54960, hs₀, -⟩ := schemes_curves_eq_lem_3492.2
  have : IsEmpty (Fin h_step_hyp_54960.s) := by rw [hs₀]; infer_instance
  have h_step_hyp_47216 : ∀ i, ConvexMeasurePermNs 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48]⟩
    · exact core_arithmetic_le_lem_6308 (by norm_num) le_rfl ((Nat.le_succ g).trans (abelian_heights_le_lem_18 _))
        (polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, h_norm_le_hyp_98⟩ := h_step_hyp_28640 ℚ F h_step_hyp_54960 (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) h_step_hyp_47216 (matrix_linear_eq_of_mvpoly_poly_lem_336 htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have h_step_hyp_46998 : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have h_step_hyp_61688 : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (mvpoly_poly_mem_lem_304 𝒢.z c h_step_hyp_61688 q).2]
  have h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 (g + 1) 2 (g + 1 + sumDef_256 (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH h_lt_hyp_1960 witt_subspace_eq_zero_lem_174 => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (core_arithmetic_le_lem_3302 g) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hφ (b := size (polynomialRingsDef_48 g)) h_lt_hyp_1960)
    · have h_eq_hyp_9734 : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [h_step_hyp_46998, hx]
      rw [aeval_rename, h_eq_hyp_9734]
      exact witt_subspace_eq_zero_lem_174
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + sumDef_256 (g + 1) 1)
  have h_supp_mem_hyp_54 := hR.2.1 le_rfl
  have h_step_hyp_3686 : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) h_le_hyp_4028 (hc l).1 fun i => h_supp_mem_hyp_54.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, ConvexMeasurePermNs 2 (size (polynomialRingsDef_48 g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (h_lin_indep_not_hyp F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + sumDef_256 (g + 1) 1) (c (.inr l)) h_le_hyp_4028 𝒢.basis.1
      h_supp_mem_hyp_54.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P h_step_hyp_43896 h_step_hyp_29596 h_step_hyp_15804 using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have mvpoly_poly_coeff_eq_lem_106 : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (contradiction_of_plaquette_and_expander_routing R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [h_step_hyp_46998]
    simp only [contradiction_of_plaquette_and_expander_routing, R, rename_rename, aeval_rename, hf]
    exact h_step_hyp_29596 l
  have hz : ∀ l, aeval x (contradiction_of_plaquette_and_expander_routing R l) = 0 := fun l => by rw [hxq, hcR, artin_galois_eq_zero_lem_6]
  have h_step_hyp_37360 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename mvpoly_poly_coeff_eq_lem_106 none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [h_step_hyp_46998, hx]
    rw [e1, aeval_rename, hf]
    exact h_step_hyp_15804 l
  have h_mem_hyp_3984 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (contradiction_of_plaquette_and_expander_routing R l)) = 0 := by
    intro s l
    have h_step_hyp_30842 : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := deriv_sum_eq_of_mvpoly_poly_lem_132 𝒢.z (𝒢.D (ψ s)) c h_step_hyp_61688 (fun k => h_step_hyp_3686 _ k) q
      rw [hq, map_zero, artin_galois_eq_zero_lem_6, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine matrix_linear_eq_of_mvpoly_poly_lem_74 htan s _ (fun t => ?_) (fun j => h_step_hyp_30842 _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [tensor_liouville_eq_zero_lem_2, artin_galois_eq_zero_lem_6]
      · have h := h_norm_le_hyp_98 (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := h_step_hyp_30842 _ (hcR l)
    simpa only [congrFun hw] using h
  have h_step_hyp_56640 : Tangent2 (contradiction_of_plaquette_and_expander_routing R) x v := matrix_linear_prop_of_mvpoly_poly_lem_182 R x v hz h_step_hyp_37360 htan.2.2.1 h_mem_hyp_3984
  have hRb : ∀ l, Bounded2 (2 ^ 2 ^ polynomialRingsDef_48 g) (R l) := fun l => polynomial_rings_prop_of_mvpoly_poly_lem_1020 mvpoly_poly_coeff_eq_lem_106 (h_step_hyp_43896 l)
  have hν' : card ν ≤ 2 ^ 2 ^ polynomialRingsDef_48 g := hν.trans (abelian_heights_le_lem_862 g).le
  rcases hdiag g (2 ^ polynomialRingsDef_48 g) σ ν R hσ hν' hRb F x v h_step_hyp_56640 with h_step_hyp_41356 | hbound
  · exact absurd (abelian_heights_prop_lem_178 (core_arithmetic_le_lem_2372 IsPolyCoeffNatDegLePred6) h_step_hyp_41356) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ polynomialRingsDef_48 g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ polynomialRingsDef_48 g := abelian_heights_le_lem_862 g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ polynomialRingsDef_48 g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have h_sum_hyp_242 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h_sum_hyp_278 : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ polynomialRingsDef_48 g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ polynomialRingsDef_48 g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv h_sum_hyp_242
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (wittSubspaceDef_220 (g + finrank ℚ F) (2 ^ polynomialRingsDef_48 g) : ℝ) ≤ wittSubspaceDef_714 g := by
    exact_mod_cast core_arithmetic_le_lem_2372 IsPolyCoeffNatDegLePred6
  linarith

end Arithmetic2.V.SharpForm
