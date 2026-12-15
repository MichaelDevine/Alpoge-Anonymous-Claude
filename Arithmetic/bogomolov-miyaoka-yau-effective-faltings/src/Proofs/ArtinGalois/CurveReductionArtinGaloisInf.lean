module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.WittSubspace.CurveReductionWittSubspaceNat
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart10
public import Proofs.ArtinGalois.CurveReductionWittSubspace706
public import Proofs.CoreArithmetic.MatrixLinearNs1396ProdEq

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

private theorem ArtinGaloisNs2306.artin_galois_prop_of_inf_place_submodule_lem {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : ArtinGaloisNs2306 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    ArtinGaloisNs2306 E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  sum_le_lem_1390 v c a := (h.sum_le_lem_1390 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem ArtinGaloisNs2982.artin_galois_eq_lem_4386 (hT : CoreArithmeticStruct80) (V : ArtinGaloisNs2982 s d Ω) :
    ∃ W : ArtinGaloisNs388 hT s d Ω, W.toArtinGaloisNs2982 = V := by
  classical
  have hg := s.σ.two_le
  have hcov : ∀ o, ∃ G G', (V.X o).PolynomialRingsNs2092 (V.e o) (V.measurableDef_6 (s.σ.base 0)) G ∧
      (V.X o).PolynomialRingsNs2092 (V.e o) (V.measurableDef_6 (s.σ.base 1)) G' ∧
      (V.X o).CoreArithmeticNs150 (V.e o) (V.measurableDef_6 (s.σ.base 0)) (V.measurableDef_6 (s.σ.base 1)) G G' := fun o =>
    ⟨_, _, (V.C o).schemes_curves_mem_lem_198 _, (V.C o).schemes_curves_mem_lem_198 _, (V.C o).covers⟩
  have hdisc : ∀ o, (1 : ℝ) ≤ ((discr (V.X o).F).natAbs : ℝ) := fun o => by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have diff_on_diff_exists_lem_8 : ∀ o, Real.log ((discr (V.X o).F).natAbs : ℝ) ≤ 1 * max 1 (V.J o) := fun o => by
    have h1 := (V.X o).artin_galois_le_lem_2236
    have h2 := V.size_le o
    simp only [Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6] at h1
    rw [Nat.cast_natAbs, one_mul]
    push_cast
    linarith [le_max_right 1 (V.J o)]
  have key : ∀ k : CoreArithmeticNs88 s.σ.g, ∃ (c : ℕ) (f : ∀ o, Fin (coreArithmeticDef_1262 s.σ.g k.1) → (V.X o).K)
      (lam : Ω → Fin (coreArithmeticDef_1262 s.σ.g k.1) → ℝ) (C : ℝ),
        (∀ a, MatrixLinearNs230 V.X V.J V.e (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) k.1 fun o => f o a) ∧ ∀ o,
        ArtinGaloisNs2306 ((V.X o).SchemesCurvesStruct118 k.1) (((V.C o).mvpolyPolyDef_368 hT).submodule_eq_lem_8 ((V.X o).SchemesCurvesStruct118 k.1) k.1)
          (((V.C o).mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) (c * ((discr (V.X o).F).natAbs : ℝ) ^ c) (f o) (lam o) ∧
        ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * V.J o := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    obtain ⟨b, hb, hbo⟩ := lin_indep_submodule_eq_lem_6 hg V.artin_galois_exists_lem_12 hcov (k := k.1) (by omega)
    obtain ⟨c, hc⟩ := MatrixLinearNs2866.DiscrFinrankSubmoduleStruct (coreArithmeticDef_1262 s.σ.g k.1) d
    have h_le_hyp_7018 : s.σ.coreArithmeticDef_362 * s.β.d * (k.1 * s.wittSubspaceDef_754) ≤ s.logSumDef_4 := by
      have hk' : k.1 ≤ 8 * s.σ.coreArithmeticDef_362 + 2 := by
        unfold WittSubspaceNs8.coreArithmeticDef_362
        omega
      have hF : 0 < Fintype.card (CoreArithmeticStruct444 s.σ.g) := Fintype.card_pos
      unfold ArtinGaloisNs502.logSumDef_4 ArtinGaloisNs502.coreArithmeticDef_822
      calc s.σ.coreArithmeticDef_362 * s.β.d * (k.1 * s.wittSubspaceDef_754)
          ≤ (s.σ.coreArithmeticDef_362 * s.β.d + 1) * ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
        _ ≤ Fintype.card (CoreArithmeticStruct444 s.σ.g) * (s.σ.coreArithmeticDef_362 * s.β.d + 1) *
            ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ hF
    obtain ⟨f, lam, P, -, C, -, h⟩ := hc s.CoreArithmeticStruct60 _ _ s.logSumDef_4 k.1 Ω (fun o => (V.X o).F)
      (fun o => (V.X o).K) V.J (fun o => (V.C o).mvpolyPolyDef_368 hT) (fun o => (V.X o).SchemesCurvesStruct118 k.1) (fun o a => b a o) 1 h_le_hyp_7018
      (fun o => (V.X o).finrank_eq) diff_on_diff_exists_lem_8 (fun o => (V.C o).witt_subspace_prop_lem_730 hT k.1) (fun o => (hbo o).1)
      (fun o => (hbo o).2) fun c₀ γ _ i => V.coeff_prod_mem_lem_4 hT c₀ hb γ i
    refine ⟨c, f, lam, C, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨(h o).1, fun a => ?_⟩⟩
    · rw [← (h o).1.span_eq]
      exact Submodule.subset_span ⟨a, rfl⟩
    · convert sum_mem fun i (_ : i ∈ Finset.univ) => ArtinGaloisNs702.artin_galois_mem_lem_26 (P a i) (hb i).bounded using 1
      funext o
      rw [(h o).2.1 a, Finset.sum_div]
      simp [Finset.sum_apply, smul_div_assoc]
    · obtain ⟨h1, h2⟩ := (h o).2.2 a
      exact ⟨h1, by rwa [max_eq_right (V.matrix_linear_le_lem_14 o)] at h2⟩
  choose c f lam C supp_coeff_le_of_mvpoly_poly_lem_80 h_eq_hyp_322 using key
  refine ⟨{ toArtinGaloisNs2982 := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            IsLogPrimeEqPred := ∑ k, c k
            MatrixLinearNs2798 := ∑ k, |C k|
            reduced := fun o k => ?_
            bounded := fun i => supp_coeff_le_of_mvpoly_poly_lem_80 i.1 i.2
            tendsto_eventually_lem_46 := fun o i => ((h_eq_hyp_322 i.1 o).2 i.2).1
            log_le_lem_366 := fun o i => ?_ }, rfl⟩
  · have hle : c k ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine (h_eq_hyp_322 k o).1.artin_galois_prop_of_inf_place_submodule_lem ?_ fun v x => MatrixLinearNs2866.abs_iff_lem x
    exact mul_le_mul (by exact_mod_cast hle) (pow_le_pow_right₀ (hdisc o) hle) (by positivity) (by positivity)
  · have hC : C i.1 ≤ ∑ k, |C k| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i.1))
    exact ((h_eq_hyp_322 i.1 o).2 i.2).2.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (V.matrix_linear_le_lem_14 o)))

end Arithmetic2.CurveReduction
