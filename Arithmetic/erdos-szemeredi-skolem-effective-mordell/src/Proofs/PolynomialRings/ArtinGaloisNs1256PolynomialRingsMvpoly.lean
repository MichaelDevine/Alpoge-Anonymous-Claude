module
public import Proofs.PolynomialRings.PolynomialRingsNs1762MvpolyPolyIdeal
public import Proofs.PolynomialRings.PolynomialRingsNs1762PolyIdealEq
public import Proofs.ArtinGalois.PolynomialRingsNs1762BoundsMvpolyPolyLe
public import Proofs.CombinatoricsGraph.PolynomialRingsNs1762PolyEqZero
public import Proofs.MatrixLinear.PolynomialRingsNs1762HelpersWittSubspaceMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1762PolynomialRingsNe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1762
open scoped Nat

section
variable {K ι : Type} [Field K]

theorem PolynomialRingsNs1762.polynomial_rings_prop_of_mvpoly_poly_lem_498 {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hW : IsMvpolyPolyPropPred206 (aeval w u) (fun j => aeval w (base j)) (aeval w P) W)
    (hnum : ∀ l, aeval (fun j => aeval w (base j)) den * w l =
      (num l).eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w P))
    (k : Type) [Field k] (ω : k) (hω : IsMvpolyPolyEqZeroPred44 (aeval w u) ω) :
    PolynomialRingsNs4 (abs_le_lem_6 w u ω) (fun j => mvpolyPolyIdealDef_42 k (base j)) (mvpolyPolyIdealDef_42 k P) (mvpolyPolyIdealDef_42 k den) (fun l => (num l).map (mvpolyPolyIdealDef_42 k))
      (W.map (spec k ω)) := by
  have key := polynomial_rings_prop_of_mvpoly_poly_lem_718 w (aeval w u) (fun j => aeval w (base j)) (aeval w P) den num W hW hnum k ω hω
  refine ⟨?_, fun l => ?_, fun F hF => ?_, fun j => ?_, ?_⟩
  · have h := polynomial_rings_mem_of_mvpoly_poly_lem_156 w u base P k ω 0 W (by rw [map_zero, hW.2.2.1])
    simpa using neg_mem h
  · have h := polynomial_rings_mem_of_mvpoly_poly_lem_156 w u base P k ω (aeval base den * X l) ((num l).map (rename some).toRingHom) (by
      have e1 : ((aeval (R := ℤ) fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom.comp
          (rename (R := ℤ) some).toRingHom) = (aeval fun j => aeval w (base j)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
      rw [map_mul, aeval_X, abelianHeightsDef_36, Polynomial.eval₂_map, e1, ← hnum l, MvPolynomial.comp_aeval_apply])
    rwa [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_960, polynomial_rings_eq_of_mvpoly_poly_lem_994, map_X] at h
  · have hle : abs_le_lem_6 w u ω ≤ RingHom.ker (mvpolyPolyMvpolyDef_118 (W.map (spec k ω)) (mvpolyPolyIdealDef_42 k den) fun l => (num l).map (mvpolyPolyIdealDef_42 k)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) ((Ideal.span_le).2 ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, key F 0 (by rw [abelianHeightsDef_36, Polynomial.eval₂_zero]; exact hF)]
        rw [Polynomial.map_zero, map_zero]
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
          key u (Polynomial.C (X none)) (by simp [abelianHeightsDef_36])]
        have hC : mvpolyPolyMvpolyDef_118 (W.map (spec k ω)) (mvpolyPolyIdealDef_42 k den) (fun l => (num l).map (mvpolyPolyIdealDef_42 k)) (C ω) =
            mvpolyPolyMvpolyDef_6 (W.map (spec k ω)) (mvpolyPolyIdealDef_42 k den) (Polynomial.C (C ω)) := by
          rw [mvpolyPolyMvpolyDef_118, MvPolynomial.eval₂Hom_C]; rfl
        rw [hC, Polynomial.map_C, sub_eq_zero]
        simp [spec]
    exact hle hF
  · rw [key (base j) (Polynomial.C (X (some j))) (by simp [abelianHeightsDef_36])]
    simp
  · rw [key P Polynomial.X (by simp [abelianHeightsDef_36])]
    simp
end

theorem coeff_eq_lem_128 : IsMatrixLinearEqPred1624 := by
  intro G G' hGG' hS hL h_le_hyp_9524 hR h_mem_hyp_1476 h_step_hyp_10612 E g ι _ w u Φ hw hu hΦ IsPolyCoeffNatDegLePred6 hcoeff h_poly_mem_hyp_4 hC k _ ω hk hω
  have hG : CoreArithmeticNs3170 G := hGG'.1
  have fac : ∀ j ≤ 99, ((G^[j] g)! : k) ≠ 0 := fun j hj =>
    polynomial_rings_ne_zero_lem_352 (hGG'.le (i := j) le_rfl hj) hk
  obtain ⟨M⟩ := h_le_hyp_9524 E g ι w hw
  have h_poly_hyp_72 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact RingHom.mem_ker.1 h_poly_mem_hyp_4
  have hζ : IsAlgebraic ℚ (aeval w u) :=
    ⟨Φ.map (algebraMap ℤ ℚ), (hΦ.map _).ne_zero, by rw [Polynomial.aeval_map_algebraMap]; exact h_poly_hyp_72⟩
  obtain ⟨N, W, den, num, -, -, h_step_hyp_44912, h_step_hyp_39578, h_ne_zero_hyp_1164, artin_galois_exists_of_submodule_matrix_lem, hnum⟩ :=
    mvpoly_poly_exists_lem_288 G hG hS h_mem_hyp_1476 E g ι w u hw hu hζ M
  obtain ⟨c, h_step_hyp_47596, hc'⟩ := poly_eq_zero_of_mvpoly_lem_4 G hG hS hL E g ι w u Φ hw hu hΦ IsPolyCoeffNatDegLePred6 hcoeff h_poly_mem_hyp_4 hC
  set P : MvPolynomial ι ℤ := C (N : ℤ) * M.prim
  have hxP : aeval w P = (N : E.K) * aeval w M.prim := by simp [P]
  rw [← hxP] at artin_galois_exists_of_submodule_matrix_lem hnum
  have maps := fun (k' : Type) [Field k'] (ω' : k') (hr : IsMvpolyPolyEqZeroPred44 (aeval w u) ω') =>
    polynomial_rings_prop_of_mvpoly_poly_lem_498 w u M.base P den num W artin_galois_exists_of_submodule_matrix_lem hnum k' ω' hr
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := combinatorics_graph_prop_of_mvpoly_poly_lem_120 w u Φ hΦ h_poly_mem_hyp_4 hC k ω hω
  have h_step_hyp_45642 : ∀ ω' : ℂ, Polynomial.aeval ω' Φ = 0 → Irreducible (W.map (spec ℂ ω')) := by
    intro ω' h_step_hyp_25444
    refine (maps ℂ ω' (combinatorics_graph_prop_of_mvpoly_poly_lem_120 w u Φ hΦ h_poly_mem_hyp_4 hC ℂ ω' h_step_hyp_25444)).irreducible (artin_galois_exists_of_submodule_matrix_lem.1.map _) ?_ ?_ (hC ω' h_step_hyp_25444)
    · rw [artin_galois_exists_of_submodule_matrix_lem.1.natDegree_map]; exact artin_galois_exists_of_submodule_matrix_lem.2.1
    · exact fun h => h_ne_zero_hyp_1164 (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int (by rw [h, map_zero]))
  have ha : g ≤ G^[40] g := hG.core_arithmetic_le_lem_262 40 g
  have h_le_hyp_10614 : M.dim ≤ G^[40] g := le_trans M.size.1 (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 40) (by norm_num) le_rfl)
  have h_ne_zero_hyp_382 : ((G (G^[40] g))! : k) ≠ 0 := by
    rw [← Function.iterate_succ_apply' G 40 g]; exact fac 41 (by norm_num)
  have hirr : Irreducible (W.map (spec k ω)) :=
    h_step_hyp_10612 (G^[40] g) (Fin M.dim) Φ W (by rw [Fintype.card_fin]; exact h_le_hyp_10614) (IsPolyCoeffNatDegLePred6.trans ha)
      (fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) ha)) artin_galois_exists_of_submodule_matrix_lem.1 h_step_hyp_44912 h_step_hyp_45642 k ω h_ne_zero_hyp_382 hω
  have h_ne_zero_hyp_1340 : mvpolyPolyIdealDef_42 k den ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h_ne_zero_hyp_1164
    have hle : (den.coeff m).natAbs ≤ 2 ^ (G^[40] g) :=
      le_trans (Finset.single_le_sum (f := fun a => (den.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 hm)) h_step_hyp_39578.2
    have coeff_ne_zero_of_val_lem : ((den.coeff m : ℤ) : k) ≠ 0 :=
      polynomial_rings_ne_zero_lem_94 hm (hle.trans (hG.core_arithmetic_le_lem_770 (i := 40) le_rfl)) (fac 41 (by norm_num))
    intro h0
    apply coeff_ne_zero_of_val_lem
    have := congrArg (fun p : MvPolynomial (Fin M.dim) k => p.coeff m) h0
    simpa [coeff_map] using this
  set s := G^[42] g with h_step_hyp_21154
  have hs : G g + g + 2 ≤ s := by
    have h1 : G g + (g + 2) ≤ G^[2] g := hG.log_le_lem_14 (i := 1) le_rfl (hG.witt_subspace_le_lem_236 g)
    have h2 : G^[2] g ≤ G^[42] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    omega
  have hgs : g ≤ s := hG.core_arithmetic_le_lem_262 42 g
  have h_le_hyp_6126 : ((G s)! : k) ≠ 0 := by
    rw [h_step_hyp_21154, ← Function.iterate_succ_apply' G 42 g]; exact fac 43 (by norm_num)
  have h_poly_hyp_82 : Polynomial.aeval ω c = 0 := witt_subspace_prop_of_mvpoly_poly_lem_138 c h_step_hyp_47596
  have h_eq_hyp_3976 := hc' k ω (fac 10 (by norm_num)) hω
  have h_step_hyp_50246 : ∀ h₀ h' : MvPolynomial ι ℤ, Bounded2 s h₀ → Bounded2 s h' →
      (∀ x : MvPolynomial ι ℚ, mvpolyPolyIdealDef_42 ℚ h' * x ∈
          RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ h₀} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ h₀}) →
      ∀ x, mvpolyPolyIdealDef_42 k h' * x ∈ abs_le_lem_6 w u ω ⊔ Ideal.span {mvpolyPolyIdealDef_42 k h₀} →
        x ∈ abs_le_lem_6 w u ω ⊔ Ideal.span {mvpolyPolyIdealDef_42 k h₀} :=
    fun h₀ h' hh₀ hh' hq x hx => matrix_linear_prop_of_mvpoly_poly_lem_104 G hG hL hR E g s ι w u hw hs c h_step_hyp_47596 h₀ h' hh₀ hh' hq k ω h_le_hyp_6126 h_poly_hyp_82 h_eq_hyp_3976 x hx
  have matrix_linear_prop_of_mvpoly_poly_lem_446 : ∀ h' : MvPolynomial ι ℤ, Bounded2 s h' → aeval w h' ≠ 0 →
      ∀ x, mvpolyPolyIdealDef_42 k h' * x ∈ abs_le_lem_6 w u ω → x ∈ abs_le_lem_6 w u ω := by
    intro h' hb coeff_ne_zero_of_val_lem x hx
    have hq : ∀ x : MvPolynomial ι ℚ, mvpolyPolyIdealDef_42 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ (0 : MvPolynomial ι ℤ)} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ (0 : MvPolynomial ι ℤ)} := by
      intro y hy
      rw [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at hy ⊢
      rw [RingHom.mem_ker, map_mul] at hy
      rw [RingHom.mem_ker]
      rcases mul_eq_zero.1 hy with h1 | h1
      · exact absurd (by rwa [matrix_linear_eq_of_mvpoly_poly_lem_518] at h1) coeff_ne_zero_of_val_lem
      · exact h1
    have polynomial_rings_eq_lem_496 : Bounded2 s (0 : MvPolynomial ι ℤ) := (combinatorics_graph_eq_lem_6106 ι ι s s 0 0).2.1
    have := h_step_hyp_50246 0 h' polynomial_rings_eq_lem_496 hb hq x (by rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq])
    rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at this
  have hbase : ∀ j, Bounded2 (G^[40] g) (M.base j) := fun j =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 40) (by norm_num) le_rfl) (M.size.2.2.1 j)
  have h_step_hyp_36326 : Bounded2 s (aeval M.base den) := by
    have h1 := (combinatorics_graph_eq_lem_6106 (Fin M.dim) ι (G^[40] g) (G^[40] g) den den).2.2.2.2.2.2.2.2.2.2.2.1 h_step_hyp_39578 M.base hbase
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ h1
    have h2 : G^[40] g * G^[40] g ≤ G^[41] g := hG.tensor_liouville_le_lem_8 le_rfl le_rfl
    have h3 : G^[40] g ≤ G^[41] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    have h4 : G^[40] g + G^[40] g * G^[40] g ≤ G^[42] g := hG.log_le_lem_14 h3 h2
    exact h4
  have h_step_hyp_21998 : aeval w (aeval M.base den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply, ← matrix_linear_eq_of_mvpoly_poly_lem_518]
    intro h0
    exact h_ne_zero_hyp_1164 (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (M.indep (by rw [h0]; simp)))
  have hprime : (abs_le_lem_6 w u ω).IsPrime := by
    refine (maps k ω witt_subspace_prop_of_mvpoly_poly_lem_138).prime_prop_of_irred_lem (artin_galois_exists_of_submodule_matrix_lem.1.map _) hirr h_ne_zero_hyp_1340 fun x hx => ?_
    refine matrix_linear_prop_of_mvpoly_poly_lem_446 (aeval M.base den) h_step_hyp_36326 h_step_hyp_21998 x ?_
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_960]
  refine ⟨hprime, fun h hh h_step_hyp_48872 => ⟨fun hmem => ?_, fun h' hh' H x hx => ?_⟩⟩
  · have coeff_ne_zero_of_val_lem : aeval w h ≠ 0 := fun h0 => h_step_hyp_48872 (RingHom.mem_ker.2 h0)
    have h1 := matrix_linear_prop_of_mvpoly_poly_lem_446 h (witt_subspace_prop_of_mvpoly_poly_lem_190 hgs hh) coeff_ne_zero_of_val_lem 1 (by rw [mul_one]; exact hmem)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have coeff_ne_zero_of_val_lem : aeval w h ≠ 0 := fun h0 => h_step_hyp_48872 (RingHom.mem_ker.2 h0)
    exact h_step_hyp_50246 h h' (witt_subspace_prop_of_mvpoly_poly_lem_190 hgs hh) (witt_subspace_prop_of_mvpoly_poly_lem_190 hgs hh') (mvpoly_poly_ideal_mem_lem_6 w h h' coeff_ne_zero_of_val_lem H) x hx

end Arithmetic2.ArtinGaloisNs1256
