import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem
import Proofs.PolynomialRings.ArtinGaloisNs2274MatrixLinearEq
import Proofs.PolynomialRings.ArtinGaloisNs2656FinrankSubmoduleLe
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs2656
open GT UniformBounds.ArtinGaloisNs2656
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval eval)

theorem tot_deg_ne_zero_lem_2 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_eq_lem_7804 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) (rel : UniformPoints2.MvpolyPolyStruct108) (core_arithmetic_eq_lem_11002 : UniformPoints2.IsLinIndepSumLePred) (matrix_linear_exists_lem_284 : UniformPoints2.IsCardEqPred4) : SmoothHypersurfaces.EffectiveForm.LinearRecurrenceNatNs8 fun σ C => σ ≤ C ∧ UniformBounds.ArtinGaloisStruct382 fun k _ =>
    ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds.GeneralPosition.CutOutInWeight σ X →
      (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → CoreArithmeticNs172 σ k W → Nonempty (W →ₐ[k] L) →
      ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
        (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b := by
  obtain ⟨r, cr, hr⟩ := rel
  obtain ⟨u, matrix_linear_eq_lem_2250, hu⟩ := core_arithmetic_eq_lem_11002
  have ci : Computable fun σ : ℕ => σ := Computable.id
  have cn : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  obtain ⟨ω, h_step_hyp_58796, hω⟩ : ∃ ω : ℕ → ℕ, Computable ω ∧ ∀ σ, (σ + 2) * (σ + 1) ^ 2 ≤ ω σ :=
    ⟨_, ((matrix_linear_eq_lem_7804 _ _).2 ((matrix_linear_eq_lem_7804 _ _).2 ci (cn 2)).1 ((matrix_linear_eq_lem_7804 _ _).2 ((matrix_linear_eq_lem_7804 _ _).2 ci (cn 1)).1 (cn 2)).2.2.1).2.1, fun _ => le_rfl⟩
  obtain ⟨c, cc, hc⟩ : ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, c σ = u (σ + ω σ + r σ) :=
    ⟨_, matrix_linear_eq_lem_2250.comp ((matrix_linear_eq_lem_7804 _ _).2 ((matrix_linear_eq_lem_7804 _ _).2 ci h_step_hyp_58796).1 cr).1, fun _ => rfl⟩
  obtain ⟨C, mvpoly_poly_coeff_le_lem_92, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, σ ≤ C σ ∧ c σ ≤ C σ ∧ (c σ + 1) ^ σ ≤ C σ :=
    ⟨_, ((matrix_linear_eq_lem_7804 _ _).2 ((matrix_linear_eq_lem_7804 _ _).2 ci cc).1 ((matrix_linear_eq_lem_7804 _ _).2 ((matrix_linear_eq_lem_7804 _ _).2 cc (cn 1)).1 ci).2.2.1).1, fun _ =>
      ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩⟩
  refine ⟨C, mvpoly_poly_coeff_le_lem_92, fun σ => ⟨(hC σ).1, ?_⟩⟩
  rintro k _ _ _ L W _ _ _ _ N hN X ξ cut gp submoduleDef_184 ⟨n, z, D, m, g, tb, matrixLinearDef_510, m0, h_mem_hyp_2170, matrixLinearDef_936, r1, r2⟩ ⟨j₀⟩
  have hu' := hu (σ + ω σ + r σ) N (by omega) (ω σ) (by omega)
  rw [← hc] at hu'
  obtain ⟨a, a1, a2⟩ : ∃ a : Fin σ → MvPolynomial (Fin N) k, (∀ i, (a i).totalDegree ≤ σ) ∧ ∀ i, ∃ l, a l = MvPolynomial.X i :=
    ⟨fun i => if h : i.1 < N then MvPolynomial.X ⟨i, h⟩ else 0, fun i => by
      beta_reduce
      split_ifs
      · rw [MvPolynomial.totalDegree_X]; exact i.pos
      · simp, fun i => ⟨⟨i, i.2.trans_le hN⟩, dite_eq_left i.2⟩⟩
  have matrix_linear_iff_lem_120 := hr σ k N hN X L ξ a 1 cut gp a1 (by simp)
  have sl : UniformBounds.coreArithmeticDef_62 k ξ ≤ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ (1 : MvPolynomial (Fin N) k)) :=
    Submodule.span_mono (range_subset_iff.2 fun i => by
      obtain ⟨l, hl⟩ := a2 i
      exact ⟨l, by simp [hl]⟩)
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ UniformBounds.ArtinGaloisNs k W) ∧ ∃ d ≠ (0 : L), ∀ g ∈ UniformBounds.CombinatoricsGraphNs470 D (ω σ),
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ c σ ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, polynomial_rings_iff_lem_218, artin_galois_le_lem_2234, schemesCurvesDef_408, h⟩ := pull matrixLinearDef_1116 (fun O o => UniformBounds.ArtinGaloisNs2274.artin_galois_mem_lem_396 O o _) ξ submoduleDef_184 tb matrixLinearDef_510
    have cd : Fintype.card ι ≤ N := by
      choose f hf using fun s => artin_galois_le_lem_2234 (Set.mem_range_self s)
      have := Fintype.card_le_of_injective f fun a b h => polynomial_rings_iff_lem_218.tb.1.injective (by rw [← hf, ← hf, h])
      rwa [Fintype.card_fin] at this
    obtain ⟨d, d0, hd⟩ := hu' k L polynomial_rings_iff_lem_218.fg ι y E polynomial_rings_iff_lem_218 ξ artin_galois_le_lem_2234 submoduleDef_184 fun θ hθ => opt polynomial_rings_iff_lem_218.tb θ fun s e sum_le_lem_288 => by
      have ce := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_option] at ce
      obtain ⟨A, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_iff_lem_120 s (by rw [Fintype.card_fin]; omega) _ (fun i => sl (by
        show Option.elim (e i) θ y ∈ _
        rcases e i with _ | s
        · exact hθ
        · exact Submodule.subset_span (artin_galois_le_lem_2234 ⟨s, rfl⟩))) sum_le_lem_288
      exact ⟨A, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986.trans (Nat.le_add_left _ _), polynomial_rings_eq_lem_4406⟩
    refine ⟨⟨nN, polynomial_rings_eq_lem_876 (K := L) tb (UniformBounds.ArtinGaloisNs2274.witt_subspace_exists_of_fin_place_lem_8 (polynomial_rings_eq_lem_4064 _ polynomial_rings_iff_lem_218.fg))⟩, d * φ ^ ω σ, mul_ne_zero d0 (pow_ne_zero _ schemesCurvesDef_408), fun g hg => ?_⟩
    obtain ⟨P, p, q⟩ := mvpoly_poly_submodule_iff_lem_2 ξ _ _ (hd _ (h _ g (matrixDef_8 (UniformBounds.submodule_iff_lem_30.1 hg))))
    exact ⟨P, p, q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, d₀, d0, h0⟩ := key j₀
  have polynomial_rings_iff_lem_218 : UniformBounds.ArtinGaloisNs1316 z D := ⟨fg, tb, fun a b => congrFun (congrFun matrixLinearDef_510 a) b⟩
  have gen := matrix_linear_exists_lem_284 k W fg (Fin n) z D polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 m m0 ⟨Fin n, inferInstance, _, z, D, polynomial_rings_iff_lem_218, g, matrixLinearDef_936, val_exists_lem_118 r1 r2⟩ (ω σ) (by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)).trans (hω σ))
  obtain ⟨f1, f2⟩ := finrank_le_of_mvpoly_poly_lem_2 _ j₀ d0 h0
  obtain ⟨s, g₀, hs, hg, absDef_436⟩ := mvpoly_poly_log_height_le_lem_8 (UniformBounds.CombinatoricsGraphNs470 D (ω σ)) (f2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hN).trans (hC σ).2.2)) gen
  refine ⟨_, absDef_436, fun j => ?_⟩
  obtain ⟨-, d, d1, h⟩ := key j
  choose P p1 p2 using h
  refine ⟨fun i => P _ (hs i), P _ hg, fun i => (p1 _ _).trans (hC σ).2.1, (p1 _ _).trans (hC σ).2.1, fun i => ?_⟩
  beta_reduce
  rw [p2, p2, mul_div_mul_left _ _ d1, map_div₀]

theorem artin_galois_eq_lem_46 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_eq_lem_7804 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) (rel : UniformPoints2.MvpolyPolyStruct108) (core_arithmetic_eq_lem_11002 : UniformPoints2.IsLinIndepSumLePred) (matrix_linear_exists_lem_284 : UniformPoints2.IsCardEqPred4) : UniformPoints2.IsArtinGaloisLePred18 := by
  obtain ⟨C, mvpoly_poly_coeff_le_lem_92, h⟩ := tot_deg_ne_zero_lem_2 matrixLinearDef_1116 matrix_linear_eq_lem_7804 rel core_arithmetic_eq_lem_11002 matrix_linear_exists_lem_284
  refine ⟨C, mvpoly_poly_coeff_le_lem_92, fun σ => ?_⟩
  rintro k _ _ _ N hN X cut ⟨L, _, _, ξ, W, gp, le, ne, lv⟩
  obtain ⟨K, val_fld_48, submoduleDef_184, ev⟩ := absDef_30 (k := k) ξ
  have le' : W ≤ K := le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    rw [← MvPolynomial.aeval_X (R := k) ξ i, ← ev]
    exact Subtype.property _))
  have core_arithmetic_exists_lem_404 : ∀ P, aeval val_fld_48 P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨w, absDef_436, hw⟩ := (h σ).2 k K W N hN X val_fld_48 cut core_arithmetic_exists_lem_404 submoduleDef_184 lv ⟨IntermediateField.inclusion le'⟩
  obtain ⟨a, b, a1, mvpoly_poly_eq_lem_1986, e⟩ := hw (IntermediateField.inclusion le')
  obtain ⟨n, z, D, m, g, tb, matrixLinearDef_510, m0, h_mem_hyp_2170, r⟩ := lv
  refine ⟨L, _, _, ξ, a, b, W, gp, a1, mvpoly_poly_eq_lem_1986, ?_, ne, n, z, D, m, g, tb, matrixLinearDef_510, m0, h_mem_hyp_2170.trans (h σ).1, r⟩
  have q := congrArg IntermediateField.lift absDef_436
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp] at q
  refine q.symm.trans (congrArg (fun x => adjoin k (range x)) (funext fun i => ?_))
  rw [← ev, ← ev]
  exact congrArg Subtype.val (e i)
end UniformPoints2.ArtinGaloisNs2656
