import Proofs.ArtinGalois.UniformBoundsArtinGaloisEq
import Proofs.MatrixLinear.ArtinGaloisNs2274MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs258DisjointAbsPrime

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs2274
open IntermediateField Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)

section
open MatrixLinearNs2160.MatrixLinearNs718.J
variable {k Ω R L L' τ κ I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra k L]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {μ : PolynomialRingsNs654 Ω R} {t : τ → Ω} {y : κ → R}
  {ι : I → R →ₐ[Ω] L} {m c l : ℕ} {b : Fin l → Ω} {g : L}

variable (k μ t y ι m c b) in
def submoduleDef_238 : Submodule k L where
  carrier := {g | IsPolynomialRingsEqPred186 k μ t y ι m c b g}
  add_mem' p q D hD O hO π hπ := by
    rw [add_mul]
    exact (p D hD O hO π hπ).add (q D hD O hO π hπ)
  zero_mem' D _ O hO π _ := by
    rw [zero_mul]
    exact (submoduleDef_152 D m _ k hO.2).zero_mem
  smul_mem' a g p D hD O hO π hπ := by
    rw [smul_mul_assoc]
    exact (submoduleDef_152 D m _ k hO.2).smul_mem a (p D hD O hO π hπ)
theorem matrix_linear_iff_lem_596 : g ∈ submoduleDef_238 k μ t y ι m c b ↔ IsPolynomialRingsEqPred186 k μ t y ι m c b g := Iff.rfl

theorem matrix_linear_prop_lem_1820 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) [CharZero k] [Algebra k Ω] [Algebra Ω L'] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype I'] [DecidableEq I'] {D₀ : κ → Derivation Ω R R} (IsMatrixSumEqPred2 : WittSubspaceNs1120 k μ t y D₀) {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (tensorPower : MatrixLinearDefsNs2 ι) (matrixLinearDef_270 : MatrixLinearDefsNs2 ι') (fg : ArtinGaloisNs k L) (tb : IsTranscendenceBasis k (Z t y ι))
    (h : IsPolynomialRingsEqPred186 k μ t y ι m c b g) : IsPolynomialRingsEqPred186 k μ t y ι' m c b (α g) := by
  intro D' hD' O hO π' hπ
  have le : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))⟩
  have sj : Function.Surjective α := fun x => le (matrixLinearDef_270.1.ge mem_top)
  have em := IsMatrixSumEqPred2.inv I I' L L' ι e.symm (AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩) O tensorPower
  have matrixLinearDef_166 : (fun i => ((AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩ : L ≃ₐ[Ω] L') : L →ₐ[Ω] L').comp (ι (e.symm i))) = ι' :=
    funext fun i => AlgHom.ext fun a => (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))
  rw [matrixLinearDef_166] at em
  replace em : μ I' L' ι' O = μ I L ι (O.comap (α : L →+* L')) := em
  obtain ⟨π, rfl⟩ := sj π'
  have eqv : (O.valuation.comap (α : L →+* L')).IsEquiv (O.comap (α : L →+* L')).valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} => (O.valuation_le_one_iff _).trans ((O.comap (α : L →+* L')).valuation_le_one_iff a).symm
  have un : MatrixLinearNs1134 (O.comap (α : L →+* L')) π := ⟨fun z => hπ.1 (by rw [z, map_zero]), eqv.lt_one_iff_lt_one.1 hπ.2.1,
    fun a p => (eqv a π).1 (hπ.2.2 _ (eqv.lt_one_iff_lt_one.2 p))⟩
  have o := (artin_galois_mem_lem_396 O hO.1 (α : L →+* L')).resolve_left fun a => by
    have p : O.valuation (α π⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (a π⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hπ.1)] at p
    exact p.not_gt hπ.2.1
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 k L fg _ _ tb).1
  have := hD.sum_exists_lem_6
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, IsDerivExistsPred14 D' (fun a => α (u (ε.symm a))) = α (IsDerivExistsPred14 D u) := by
    intro u
    have e1 : IsDerivExistsPred14 (D' ∘ ε) (α.restrictScalars k ∘ u) = IsDerivExistsPred14 D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : IsDerivExistsPred14 (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := matrix_eq_lem_354 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, matrix_det_eq_lem_118 (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
    show α.restrictScalars k (algebraMap k L a) ∈ O
    rw [AlgHom.commutes]
    exact hO.2 a⟩ π un
  obtain ⟨β, hβ, -, eβ⟩ := val_exists_lem_122 (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
  beta_reduce at l
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
  obtain ⟨⟨a, ha⟩, matrix_linear_eq_lem_13958⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
  replace matrix_linear_eq_lem_13958 : a * (β ^ c * IsDerivExistsPred14 D u ^ m) = g * π ^ (m - m ⌈/⌉ μ I L ι (O.comap (α : L →+* L'))) := matrix_linear_eq_lem_13958
  rw [em, ← map_pow α, ← map_mul α, ← matrix_linear_eq_lem_13958]
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact artin_galois_le_lem_100 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (val_le_lem_190 (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end

open Submodule UniformBounds.MatrixLinearNs1260.MatrixLinearNs258 in
theorem matrix_linear_eq_lem_5334 (pow : UniformBounds.ArtinGaloisStruct596) (artin_galois_le_of_submodule_sum_lem : UniformBounds.IsSubmoduleProdEventuallyPred2) : UniformBounds.IsSumProdExistsPred12 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  obtain ⟨W, hW⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  obtain ⟨m, m1, c, l, b, E, V, F, polynomial_rings_eq_lem_1896, PolynomialRingsNs1206, MvpolyPolyStruct214, -, tac_step_4, hF, h⟩ := artin_galois_le_of_submodule_sum_lem Ω R τ κ t y D μ h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem polynomial_rings_eq_lem_1896
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => tac_step_4 _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, combinatoricsGraphDef_404, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := matrix_linear_eq_lem_10214 h_step_hyp_28236
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R polynomial_rings_iff_lem_218.fg polynomial_rings_eq_lem_2166 L (Fin n) ι hι
  have r2 : PolynomialRingsNs1660 ArtinGaloisStruct462 R := matrix_linear_eq_lem_10214 (h_step_hyp_28236.trans polynomial_rings_iff_lem_218.fg)
  have matrix_linear_le_lem_238 : PolynomialRingsNs1660 ArtinGaloisStruct462 L := matrix_linear_eq_lem_10214 (h_step_hyp_28236.trans fL)
  obtain ⟨e, coreArithmeticDef_222, e0⟩ := (Submodule.ne_bot_iff E).1 PolynomialRingsNs1206
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W hW Ω L
    have fr : ∃ᶠ p in CombinatoricsGraphNs812, p % m = 1 := IsDisjointAbsPrimeEventuallyPred m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := (fr.and_eventually (linear_recurrence_eq_lem_486.and ((linear_recurrence_eq_lem_320 _ (finite_singleton (∏ i, ι i e))).and
      ((linear_recurrence_eq_lem_844 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (matrix_linear_prop_lem_232 combinatoricsGraphDef_404)).1.and ((hW.mem R e).and ev))))).exists
    refine matrix_linear_le_lem_512.2.2 ?_ (mem_span_singleton_self _)
    rw [core_arithmetic_ne_zero_lem_70.1, image_singleton, span_singleton_le_iff_mem]
    have := matrix_linear_eq_lem_10522 p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 coreArithmeticDef_222 core_arithmetic_iff_lem_736, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, polynomialRingsDef_390, rfl⟩
    exact ⟨g, subset_span polynomialRingsDef_390, rfl⟩
  obtain ⟨a, AlgClosureLoc2, a0⟩ := sum_eq_lem_20 ψ ι (ind _ ψ li) (MvpolyPolyStruct214 coreArithmeticDef_222) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ AlgClosureLoc2).1, a0⟩


open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 in
theorem matrix_linear_eq_lem_12100 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (pow : UniformBounds.ArtinGaloisStruct596) (artin_galois_eq_lem_6736 : UniformBounds.PolynomialRingsStruct412) (artin_galois_le_of_submodule_sum_lem : UniformBounds.IsSubmoduleProdEventuallyPred2) : UniformBounds.IsPolynomialRingsExistsPred366 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_hyp_28236 tb hD polynomial_rings_eq_lem_2166 gt
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  obtain ⟨m, m1, c, l, b, E, V, F, polynomial_rings_eq_lem_1896, e0, MvpolyPolyStruct214, top, tac_step_4, hF, hM⟩ := artin_galois_le_of_submodule_sum_lem Ω R τ κ t y D μ h_step_hyp_28236 tb hD polynomial_rings_eq_lem_2166 gt W hW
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
        IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, ArtinGaloisNs3042.valDef_34 (W ArtinGaloisStruct462 p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' matrixLinearDef_270 => matrix_linear_iff_lem_596.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, matrix_linear_prop_of_sum_lem_114]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding matrixLinearDef_270
    have g1 := matrix_linear_prop_lem_1820 matrixLinearDef_1116 gt ((Equiv.prodCongrRight π).trans e) α hα tensorPower matrixLinearDef_270 (h_step_hyp_28236.trans fL) (artin_galois_prop_lem_1352 tb (h_step_hyp_60490 κ y hD.tb)) (polynomialRingsDef_390 _ ha).1
    rw [mvpoly_poly_submodule_exists_lem_20] at g1
    simp only [hα] at g1
    exact matrix_linear_iff_lem_596.2 g1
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
  refine ⟨m, by omega, c, l, r, b, _, ⟨abelianHeightsDef_526, h_eq_hyp_9542, top'⟩, fun i => tac_step_4 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun Λ _ _ => ?_⟩
  obtain ⟨g, matrixLinearDef_936, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, matrixLinearDef_936, fun L _ _ _ _ ι tensorPower => ?_⟩
  have g1 := convexMeasureDef_860 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι tensorPower
  beta_reduce at g1
  rw [e, map_smul, matrix_det_sum_eq_lem_32] at g1
  have e2 : matrix_linear_le_of_matrix_lem_2 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [matrix_linear_le_of_matrix_lem_2, map_sum, map_smul]
  show IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m c b (g • matrix_linear_le_of_matrix_lem_2 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1


theorem matrix_linear_eq_lem_7462 : UniformBounds.IsArtinGaloisEqPred1716 := fun matrixLinearDef_1116 _ pow _ artin_galois_eq_lem_6736 artin_galois_le_of_submodule_sum_lem => ⟨matrix_linear_eq_lem_12100 matrixLinearDef_1116 pow artin_galois_eq_lem_6736 artin_galois_le_of_submodule_sum_lem, matrix_linear_eq_lem_5334 pow artin_galois_le_of_submodule_sum_lem⟩

end UniformBounds.ArtinGaloisNs2274
