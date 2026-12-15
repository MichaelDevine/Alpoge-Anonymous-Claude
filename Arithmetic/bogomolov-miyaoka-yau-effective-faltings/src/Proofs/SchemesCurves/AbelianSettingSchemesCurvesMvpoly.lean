import Proofs.CoreArithmetic.AbelianSettingSchemesCurvesNs146
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesIff

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent SchemesCurvesNs818
  SchemesCurvesNs746

namespace SchemesCurvesNs146

theorem schemes_curves_prop_of_mvpoly_poly_lem_108 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) (hΛ : ∀ b, ω.Λ b = ∅) : G.IsSubmodulePrimeSubmoduleExistsPred := by
  refine ⟨∅, fun L _ _ O _ n P x y _ hx _ _ => ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxb : x b ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    have h1 := hb l (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    exact hl h1
  refine ⟨b, hΛ b, hxb, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        mul_le_mul_left (hb l (Finset.mem_univ _)) _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)

theorem schemes_curves_ne_zero_lem_18 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ Γ₀ : Subgroup M}
    (h : ∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) :
    ∀ v ∈ Γ.toAddSubgroup.map f.toAddMonoidHom, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Γ₀.toAddSubgroup.map f.toAddMonoidHom := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨n, hn, h_nat_deg_hyp_20⟩ := h (Additive.toMul Q) hQ
  refine ⟨n, hn, ⟨.ofMul (Additive.toMul Q ^ n), h_nat_deg_hyp_20, ?_⟩⟩
  change f (.ofMul (Additive.toMul Q ^ n)) = n • f Q
  rw [ofMul_pow, ofMul_toMul, map_nsmul]

end SchemesCurvesNs146

open SchemesCurvesNs146 in
theorem schemes_curves_eq_lem_2594 : SchemesCurvesNs146 := by
  intro artin_galois_iff_of_mvpoly_poly_lem_72 val_fld_2044 cut presentation artin_galois_le_lem_818 K _ A X hX Γ Γ₀ h_step_hyp_38530 log_height_le_lem_26
  obtain ⟨m, ⟨c⟩⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (matrix_linear_ne_zero_lem_18 c)
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := artin_galois_le_lem_818 K r (Fin n) (Fin n') ρ hρ ω G span closed (schemes_curves_prop_of_mvpoly_poly_lem_108 G hΛ) Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (h_le_hyp_13238 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (schemes_curves_prop_lem_670 f h_step_hyp_38530)
    (schemes_curves_ne_zero_lem_18 f log_height_le_lem_26)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, matrixLinearDef_40 f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).ArtinGaloisNs2186 (fun i => map (algebraMap K Algebraic2) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← ideal_iff_lem_104 hf hσ P]
    simp only [PolynomialRingsNs1216.CoreArithmeticNs62.ArtinGaloisNs2186, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (schemes_curves_iff_lem_204 f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (schemes_curves_iff_lem_204 f a P).1 h⟩

namespace SchemesCurvesNs232

open SchemesCurvesNs146 in
theorem schemes_curves_eq_lem_2594 : SchemesCurvesNs146 := by
  intro ext embeds h_step_hyp_54650 artin_galois_iff_of_mvpoly_poly_lem_72 sat artin_galois_le_lem_818 K _ G X hX Γ Γ₀ h_step_hyp_38530 log_height_le_lem_26
  obtain ⟨r, n, ρ, T, E, ψ, hρ, h_step_hyp_260, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_le_hyp_10960, hφ, h0, hΛ, h_step_hyp_9872⟩ := embeds K r (Fin n) ρ hρ T h_step_hyp_260 G.t E
  obtain ⟨H, span, closed, hH⟩ := h_step_hyp_54650 K r' (Fin n') ρ' h_le_hyp_10960 T' o e h0 ω h hΛ h_step_hyp_9872
  have tensor_liouville_exists_lem_34 : H.IsSubmodulePrimeSubmoduleExistsPred :=
    sat K r (Fin n) ρ hρ T h_step_hyp_260 G.t E r' (Fin n') ρ' h_le_hyp_10960 T' φ hφ ω H hΛ hH
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.ArtinGaloisNs1088 R),
      (ψ' S (T'.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨-, h_eq_hyp_4572⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, h_mem_hyp_3708⟩ := hH Algebraic2
  let f : Additive G.CoreArithmeticNs62 ≃+ H.CoreArithmeticNs62 Algebraic2 := (ψ' Algebraic2).symm.trans eL
  obtain ⟨n'', σ, h_le_hyp_13238, hσ⟩ := h_eq_hyp_4572 X hX
  have on : ∀ P : G.CoreArithmeticNs62, (f (.ofMul P)).ArtinGaloisNs2186 (fun i => map (algebraMap K Algebraic2) (σ i)) ↔
      Set.range P.left ⊆ X := by
    intro P
    have hQ := (h_mem_hyp_3708 ((ψ' Algebraic2).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic2).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic2).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply, toMul_ofMul] at key
    rw [key]
    simp only [f, AddEquiv.trans_apply, PolynomialRingsNs1216.CoreArithmeticNs62.ArtinGaloisNs2186, aeval_map_algebraMap]
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := artin_galois_le_lem_818 K r' (Fin n') (Fin n'') ρ' h_le_hyp_10960 ω H span closed tensor_liouville_exists_lem_34 Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (h_le_hyp_13238 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (schemes_curves_prop_lem_670 f h_step_hyp_38530)
    (schemes_curves_ne_zero_lem_18 f log_height_le_lem_26)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, matrixLinearDef_40 f a.2), fun P => ?_⟩
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (schemes_curves_iff_lem_204 f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (schemes_curves_iff_lem_204 f a P).1 h⟩

theorem schemes_curves_eq_lem_3794 : IsCoreArithmeticEqPred1004 := by
  intro artin_galois_le_lem_818 K _ G X hX
  letI : IsCommMonObj G.X := G.comm
  obtain ⟨s, hs⟩ := artin_galois_le_lem_818 K G X hX (CommGroup.torsion G.CoreArithmeticNs62) ⊥
    ⟨∅, by rw [Finset.coe_empty, Subgroup.closure_empty]⟩ fun Q (hQ : IsOfFinOrder Q) =>
      ⟨orderOf Q, hQ.orderOf_pos.ne', by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  exact ⟨s, hs⟩

end SchemesCurvesNs232
end AbelianSetting
