import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.MatrixLinear.MatrixLinearNs2412MatrixLinear284
import Proofs.PolynomialRings.MatrixLinearNs2412MatrixLinearNot
import Proofs.MatrixLinear.ArtinGaloisNs2274RingPolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2274MatrixEq354

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2274
open IntermediateField Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844
open DynamicalSetting (ArtinGaloisStruct462)

theorem matrix_linear_eq_lem_10214 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (h : ArtinGaloisNs ArtinGaloisStruct462 K) : PolynomialRingsNs1660 ArtinGaloisStruct462 K :=
  { submoduleDef_248 ArtinGaloisStruct462 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

section
variable {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K} {O' : ValuationSubring K'} [ArtinGaloisNs2824 O O'] [Fintype ι]
  {f : ι → K'} (h : ∀ i, f i ∈ O') (l : LinearIndependent (PolynomialRingsNs1156 O) (matrixLinearDef_666 O' ∘ f))
include h
theorem sum_eq_lem_1140 (a : ι → O) : matrixLinearDef_666 O' (∑ i, (O.subtype ∘ a) i • f i) = ∑ i, matrixLinearDef_284 O (a i) • matrixLinearDef_666 O' (f i) :=
  (sum_mem_lem_872 (W := O) Finset.univ h fun i => (a i).2).2.trans (Finset.sum_congr rfl fun i _ => congrArg (· • matrixLinearDef_666 O' (f i)) (matrix_linear_eq_zero_lem_258 (a i)))
include l
theorem coeff_eq_zero_lem_232 {a : ι → K} (z : matrixLinearDef_666 O' (∑ i, a i • f i) ≠ 0) (i : ι) : a i ∈ O :=
  (co h l (by_contra fun n => z (matrix_linear_eq_zero_lem_1604 n))).1 i
theorem matrix_linear_eq_of_sum_lem_16 {a : ι → K} (z : matrixLinearDef_666 O' (∑ i, a i • f i) ≠ 0) : ArtinGaloisNs3042.valDef_34 O a = 1 := by
  have m := coeff_eq_zero_lem_232 h l z
  refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (m i)) (not_lt.1 fun c => z ?_)
  rw [(sum_mem_lem_872 (W := O) Finset.univ h m).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(val_iff_lem_218 (m i)).2 ((val_le_lem_300 O a i).trans_lt c), zero_smul]
end

theorem matrix_linear_eq_lem_192 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (hW : PolynomialRingsNs6 W) {U : Filter ℕ} [U.NeBot] (hU : U ≤ CombinatoricsGraphNs812) {Ω R L Λ ρ ν : Type} [Field Ω] [Field R] [Field L] [Algebra ArtinGaloisStruct462 Ω]
    [Algebra Ω R] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [IsScalarTower ArtinGaloisStruct462 Ω L] [PolynomialRingsNs1660 ArtinGaloisStruct462 ArtinGaloisStruct462] [PolynomialRingsNs1660 ArtinGaloisStruct462 Ω] [PolynomialRingsNs1660 ArtinGaloisStruct462 L] [Fintype Λ] [DecidableEq Λ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ν] (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) (li : LinearIndependent Ω (matrix_det_eq_lem fun i j => ι i (ψ j)))
    {F : ℕ → Set R} (hF : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g) {B : ∀ p, ρ → ν → PolynomialRingsNs1156 (W Ω p)}
    (hB : ∀ᶠ p in U, (∀ x, B p x ∈ zmodZmodDef (matrixLinearDef_284 (W Ω p)) ψ (F p)) ∧ zmodZmodDef (matrixLinearDef_284 (W Ω p)) ψ (F p) ⊆ Submodule.span (PolynomialRingsNs1156 (W Ω p)) (range (B p)) ∧
      LinearIndependent (PolynomialRingsNs1156 (W Ω p)) (B p)) {M : Submodule ArtinGaloisStruct462 L} (fg : M.FG) (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ᶠ p in U, ∀ [ArtinGaloisNs2824 (W Ω p) (W L p)] (T : Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p))),
      T = Submodule.span _ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F p) ∧ a = matrixLinearDef_666 _ (∏ i, ι i (g i))} →
        T ≤ Submodule.span _ {a | a ∈ T ∧ a ∈ matrixLinearDef_666 (W L p) '' M}) :
    ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω) (T : ℕ → Fin n → ArtinGaloisStruct462), LinearIndependent ArtinGaloisStruct462 w ∧
      (∀ i, ∃ a, ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧ det_sum_eq_of_matrix_lem a = w i) ∧ ∀ᶠ p in U, ArtinGaloisNs3042.valDef_34 (W ArtinGaloisStruct462 p) (T p) = 1 ∧
        ∃ (a : (Λ × ρ → ν) → W Ω p) (c : PolynomialRingsNs1156 (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧ matrixLinearDef_284 (W Ω p) ∘ a = fun J => c * prodDef_108 (B p) J := by
  obtain ⟨n, w, lw, hw, matrix_linear_eq_lem_2540⟩ := sum_eq_of_lin_indep_submodule_lem_8 li fg
  have main : ∀ᶠ p in U, ∃ T : Fin n → ArtinGaloisStruct462, ArtinGaloisNs3042.valDef_34 (W ArtinGaloisStruct462 p) T = 1 ∧
      ∃ (a : (Λ × ρ → ν) → W Ω p) (c : PolynomialRingsNs1156 (W Ω p)), ∑ i, T i • w i = (W Ω p).subtype ∘ a ∧ matrixLinearDef_284 (W Ω p) ∘ a = fun J => c * prodDef_108 (B p) J := by
    filter_upwards [hF, hB, h, hU (matrix_linear_eventually_lem_124 hW Ω L), hU (matrix_linear_eventually_lem_124 hW ArtinGaloisStruct462 L), hU (matrix_linear_eventually_lem_18 hW (matrix_det_eq_lem fun i j => ι i (ψ j))),
      hU (matrix_linear_eventually_lem_18 hW fun i => ev Ω (fun i j => ι i (ψ j)) (w i)), hU (hW.ind Ω L _ _ li), hU (hW.ind ArtinGaloisStruct462 L _ _ lw)]
      with p hF hB h matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 m1 log_sum_prod_exists_lem l1 sqrtNormIntegralDef
    obtain ⟨matrix_linear_le_lem_2040⟩ := matrix_linear_le_lem_2040
    obtain ⟨polynomial_rings_le_lem_1078⟩ := polynomial_rings_le_lem_1078
    obtain ⟨a, a', c, AlgClosureLoc2, z, e1, e2⟩ := matrix_linear_prop_of_lin_indep_submodule_lem (matrixLinearDef_284 (W Ω p)) ψ ι hF hB.1 hB.2.1 hB.2.2 (matrixLinearDef_666 (W L p)) l1
      (fun a => by rw [witt_subspace_eq_lem_2214]; exact sum_eq_lem_1140 m1 a) (fun a z => by rw [witt_subspace_eq_lem_2214] at z; exact coeff_eq_zero_lem_232 m1 l1 z) hM h
    obtain ⟨T, hT⟩ := matrix_linear_eq_lem_2540 a AlgClosureLoc2
    refine ⟨T, matrix_linear_eq_of_sum_lem_16 log_sum_prod_exists_lem sqrtNormIntegralDef ?_, a', c, hT.trans e1, e2⟩
    rw [← hT, map_sum] at z
    simpa only [LinearMap.map_smul_of_tower] using z
  obtain ⟨T, hT⟩ := main.choice
  exact ⟨n, w, T, LinearIndependent.of_comp ((ev Ω fun i j => ι i (ψ j)).restrictScalars ArtinGaloisStruct462) lw, hw, hT⟩

theorem matrix_linear_eq_lem_6612 : UniformBounds.IsComplexAnalyticEqPred74 := by
  intro matrixLinearDef_1116 _ pow artin_galois_eq_lem_6736 artin_galois_le_of_submodule_sum_lem Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb hD polynomial_rings_eq_lem_2166 gt
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  obtain ⟨m, m1, c, l, b, E, V, F, polynomial_rings_eq_lem_1896, e0, MvpolyPolyStruct214, top, -, hF, hM⟩ := artin_galois_le_of_submodule_sum_lem Ω R τ κ t y D h_step_hyp_28236 tb hD polynomial_rings_eq_lem_2166 gt W hW
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  have : PolynomialRingsNs1660 ArtinGaloisStruct462 ArtinGaloisStruct462 := matrix_linear_eq_lem_10214 (fg_top_iff.2 inferInstance)
  have := matrix_linear_eq_lem_10214 h_step_hyp_28236
  have := matrix_linear_eq_lem_10214 (h_step_hyp_28236.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := lin_indep_exists_lem polynomial_rings_eq_lem_1896
  obtain ⟨U, hU, hm⟩ := SurjStruct4 m m1
  replace hU : (U : Filter ℕ) ≤ CombinatoricsGraphNs812 := hU
  obtain ⟨r, B, hB⟩ := lin_indep_submodule_eventually_lem U (fun p => PolynomialRingsNs1156 (W Ω p)) fun p => zmodZmodDef (matrixLinearDef_284 (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (matrix_linear_eventually_lem_124 hW Ω R), hU (matrix_linear_eventually_lem_18 hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → ArtinGaloisStruct462), LinearIndependent ArtinGaloisStruct462 w ∧
      (∀ (s : Fin n → ArtinGaloisStruct462) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun _ _ _ _ _ ι =>
        CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, ArtinGaloisNs3042.valDef_34 (W ArtinGaloisStruct462 p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : PolynomialRingsNs1156 (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          matrixLinearDef_284 (W Ω p) ∘ a = fun J => c * prodDef_108 (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, tensorPower⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra ArtinGaloisStruct462 L := ((algebraMap Ω L).comp (algebraMap ArtinGaloisStruct462 Ω)).toAlgebra
    have : IsScalarTower ArtinGaloisStruct462 Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, h_step_hyp_60490, lL, -, mp⟩ := pow.2 Ω R hD.fg polynomial_rings_eq_lem_2166 L _ ι tensorPower
    have := matrix_linear_eq_lem_10214 (h_step_hyp_28236.trans fL)
    obtain ⟨M, combinatoricsGraphDef_404, polynomialRingsDef_390, sM⟩ := hM _ L ι tensorPower
    obtain ⟨n, w, T, lw, hw, hT⟩ := matrix_linear_eq_lem_192 hW hU ψ ι (lL _ ψ li) hF' hB combinatoricsGraphDef_404 (fun g hg => sum_prod_eq_lem ψ ι (polynomialRingsDef_390 g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' matrixLinearDef_270 => submodule_iff_lem_52.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, matrix_linear_prop_of_sum_lem_114]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding matrixLinearDef_270
    have g1 := artin_galois_prop_of_mvpoly_poly_lem_418 matrixLinearDef_1116 (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (h_step_hyp_28236.trans fL) (artin_galois_prop_lem_1352 tb (h_step_hyp_60490 κ y hD.tb)) (polynomialRingsDef_390 _ ha).1
    rw [mvpoly_poly_submodule_exists_lem_20] at g1
    simp only [hα] at g1
    exact submodule_iff_lem_52.2 g1
  choose n w T lw convexMeasureDef_860 hT using all
  obtain ⟨T', n0, H⟩ := artin_galois_eq_lem_6736 W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, matrix_eq_zero_lem_168⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => PolynomialRingsNs1156 (W Ω p)) (O := fun p => W Ω p) (fun p => matrixLinearDef_284 (W Ω p))
    (fun p a z => (val_iff_lem_218 a.2).1 ((matrix_linear_eq_zero_lem_258 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, norm_sum_le_lem_4⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => matrix_eq_zero_lem_168 ((congrFun norm_sum_le_lem_4 J₀).trans z)
  rw [norm_sum_le_lem_4] at r1 r2
  have pr := fun N => polynomial_rings_eq_lem_86 u0 (s0 N) (r1 N)
  have h_eq_hyp_9542 := mvpoly_poly_val_le_lem li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine matrix_eq_zero_lem_168 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, prodDef_108, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨abelianHeightsDef_526, top'⟩ := polynomial_rings_eq_lem_4130 h_eq_hyp_9542 e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (MvpolyPolyStruct214 hg)
    refine submodule_sum_mem_lem_10 ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (matrix_linear_eventually_lem_18 hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 log_sum_prod_exists_lem
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg log_sum_prod_exists_lem, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨abelianHeightsDef_526, h_eq_hyp_9542, top'⟩, fun Λ _ _ => ?_⟩
  obtain ⟨g, matrixLinearDef_936, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, matrixLinearDef_936, fun L _ _ _ _ ι tensorPower => ?_⟩
  have g1 := convexMeasureDef_860 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι tensorPower
  beta_reduce at g1
  rw [e, map_smul, matrix_det_sum_eq_lem_32] at g1
  have e2 : matrix_linear_le_of_matrix_lem_2 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [matrix_linear_le_of_matrix_lem_2, map_sum, map_smul]
  show CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m c b (g • matrix_linear_le_of_matrix_lem_2 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

end UniformBounds.ArtinGaloisNs2274
