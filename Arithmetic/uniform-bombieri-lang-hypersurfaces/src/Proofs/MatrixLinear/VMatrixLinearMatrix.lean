import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs1928
import Proofs.ArtinGalois.UniformBoundsCoeffStruct6
import Proofs.MatrixLinear.ArtinGaloisNs2274MatrixLinearEq
import Proofs.MatrixLinear.AbelianHeightsNs408PassMatrixLinearLe

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints2.ArtinGaloisNs2566.V
open IntermediateField Set Filter UniformBounds UniformBounds.ArtinGaloisNs2274 MatrixLinearNs2160.MatrixLinearNs718.J MatrixLinearNs800.AbelianHeightsNs408
open MatrixLinearNs2160.MatrixLinearNs718 (CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844
open DynamicalSetting (ArtinGaloisStruct462)

theorem matrix_linear_prop_of_matrix_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (pow : UniformBounds.ArtinGaloisStruct596) (artin_galois_eq_lem_6736 : UniformBounds.PolynomialRingsStruct412) {Ω R τ κ κ' : Type} [Field Ω] [Field R] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R]
    [Algebra ArtinGaloisStruct462 R] [IsScalarTower ArtinGaloisStruct462 Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {t : τ → Ω} {y : κ → R} {D : κ → Derivation Ω R R} (h_step_hyp_28236 : ArtinGaloisNs ArtinGaloisStruct462 Ω) (tb : IsTranscendenceBasis ArtinGaloisStruct462 t) (hD : ArtinGaloisNs1316 y D)
    (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (hW : PolynomialRingsNs6 W) {m m' c' l' : ℕ} {b' : Fin l' → Ω} {V : Submodule Ω R} (polynomial_rings_eq_lem_1896 : V.FG) {x₀ : κ' → R}
    (m1 : 1 < m) {F : ℕ → Set R} (hF : ∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p)
    (hh : ∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → ∃ h ∈ F p, matrixLinearDef_666 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, matrixLinearDef_666 (W R p) g = matrixLinearDef_666 _ h * matrixLinearDef_666 _ (x₀ i))
    (hM : ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧
      (∀ g ∈ M, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m' c' b' g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → MatrixLinearNs1724 W ι p (F p) M) :
    ∃ (r : ℕ) (ψ : Fin r → R) (h : R), LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧
      (∀ c ∈ insert 1 (range x₀), h * c ∈ UniformBounds.coreArithmeticDef_62 Ω ψ) ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω),
        IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m' c' b' (g • matrix_linear_le_of_matrix_lem_2 ψ ι) := by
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
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hF p g hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 (hF p _ hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → ArtinGaloisStruct462), LinearIndependent ArtinGaloisStruct462 w ∧
      (∀ (c : Fin n → ArtinGaloisStruct462) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun _ _ _ _ _ ι =>
        CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m' c' b' (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, c i • w i))) ∧ ∀ᶠ p in U, ArtinGaloisNs3042.valDef_34 (W ArtinGaloisStruct462 p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun c I _ _ e L' _ _ _ _ ι' matrixLinearDef_270 => submodule_iff_lem_52.1 ?_, hT⟩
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
  obtain ⟨r1, -⟩ := pass (κ := fun p => PolynomialRingsNs1156 (W Ω p)) (O := fun p => W Ω p) (fun p => matrixLinearDef_284 (W Ω p))
    (fun p a z => (val_iff_lem_218 a.2).1 ((matrix_linear_eq_zero_lem_258 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, norm_sum_le_lem_4⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => matrix_eq_zero_lem_168 ((congrFun norm_sum_le_lem_4 J₀).trans z)
  rw [norm_sum_le_lem_4] at r1
  have pr := fun N => polynomial_rings_eq_lem_86 u0 (s0 N) (r1 N)
  have h_eq_hyp_9542 := mvpoly_poly_val_le_lem li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine matrix_eq_zero_lem_168 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, prodDef_108, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨μ, φ, c, h_step_hyp_9190, hc⟩ := matrix_linear_ne_zero_lem_22 (Ω := Ω) ψ x₀
  obtain ⟨q, hq, eq⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 (Q := ArtinGaloisStruct462) (n := n) 1 (w 1)
  obtain ⟨a, a0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_prop_of_mvpoly_poly_lem_406 (κ := fun p => PolynomialRingsNs1156 (W Ω p)) (O := fun p => W Ω p) (fun p => matrixLinearDef_284 (W Ω p))
    (fun p a z => (val_iff_lem_218 a.2).1 ((matrix_linear_eq_zero_lem_258 a).trans z)) (H Ω) (fun _ => matrix_linear_exists_of_lin_indep_lem_6) (fun J : Fin r → Fin ν => q (J ∘ Prod.snd)) (fun _ => hq _) c J₀
    (fun J => (eq T' _).trans (congrFun norm_sum_le_lem_4 J)) u0 (by
      filter_upwards [hT 1, hB, hF', hU hh, hm, hU (matrix_linear_eventually_lem_124 hW Ω R), hU (matrix_linear_eventually_lem_18 hW ψ), hU (matrix_linear_eventually_lem_18 hW φ), hU (matrix_linear_eventually_lem_18 hW x₀), hU (hW.ind Ω R _ _ h_step_hyp_9190),
        hU (matrix_linear_eventually_lem_18 hW (Function.uncurry c))] with p hT hB hF' hh hm o m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 sqrtNormIntegralDef val_fld_1812
      obtain ⟨o⟩ := o
      have val_fld_5106 : ∀ x y, c x y ∈ W Ω p := fun x y => val_fld_1812 (x, y)
      obtain ⟨-, u, d, e1, e2⟩ := hT
      obtain ⟨h, h1, h0, hg⟩ := hh hm
      choose g g1 g2 using hg
      have ex : ∀ o : Option κ', ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = o.elim h g ∧ o.elim h g ∈ F p := fun o => by
        cases o with
        | none => exact (hF' h h1).imp fun _ e => ⟨e, h1⟩
        | some i => exact (hF' _ (g1 i)).imp fun _ e => ⟨e, g1 i⟩
      choose a matrix_linear_eq_lem_13958 fa using ex
      refine ⟨fun J => u (J ∘ Prod.snd), fun x y => ⟨c x y, val_fld_5106 x y⟩, fun x => matrixLinearDef_284 _ (a x.1 x.2),
        fun J => (eq (fun v => T v.1 p v.2) _).trans (congrFun e1 _), fun _ _ => rfl, fun z => h0 ?_, fun y' => ?_, fun o j => ?_⟩
      · refine (congrArg (matrixLinearDef_666 (W R p)) (matrix_linear_eq_lem_13958 none).symm).trans ((sum_eq_lem_1140 m1 (a none)).trans (Finset.sum_eq_zero fun j _ => ?_))
        exact (congrArg (· • matrixLinearDef_666 (W R p) (ψ j)) (congrFun z (none, j))).trans (zero_smul _ _)
      · obtain ⟨i, l⟩ := y'
        have matrix_linear_eq_lem_9940 : ∑ l, (∑ x : Option κ' × Fin ν, (a x.1 x.2 : Ω) * c x (i, l)) • φ l = g i - h * x₀ i :=
          (hc (fun x => a x.1 x.2) i).trans (congrArg₂ (fun s t => s - t * x₀ i) (matrix_linear_eq_lem_13958 (some i)) (matrix_linear_eq_lem_13958 none))
        have core_arithmetic_le_lem_4728 := (hF p _ (g1 i)).2
        have core_arithmetic_le_lem_2850 := mul_mem (hF p _ h1).2 (abelian_heights_eq_lem_2914 i)
        have matrix_linear_eq_lem_662 := (co log_sum_prod_exists_lem sqrtNormIntegralDef (matrix_linear_eq_lem_9940 ▸ sub_mem core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850)).2 (by rw [matrix_linear_eq_lem_9940, matrix_linear_mem_lem_964 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, matrix_linear_mem_lem_1366 (hF p _ h1).2 (abelian_heights_eq_lem_2914 i), g2, sub_self]) l
        rw [abs_sum_prod_mem_lem_14 _ fun x => mul_mem (a x.1 x.2).2 (val_fld_5106 x (i, l))] at matrix_linear_eq_lem_662
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) matrix_linear_eq_lem_662
        exact ((matrix_linear_mem_lem_1366 (a x.1 x.2).2 (val_fld_5106 x (i, l))).trans (congrArg₂ (· * ·) (matrix_linear_eq_zero_lem_258 (a x.1 x.2)) (matrix_linear_eq_lem_8380 (val_fld_5106 x (i, l))))).symm
      · have matrix_linear_eq_lem_9940 : ∀ J : Fin r → Fin ν, matrixLinearDef_284 (W Ω p) (u (J ∘ Prod.snd)) = d * polynomial_rings_eq_lem (B p) J := fun J =>
          (congrFun e2 _).trans (congrArg (d * ·) (Fin.prod_univ_one _))
        simp only [matrix_linear_eq_lem_9940]
        exact matrix_linear_eq_zero_of_submodule_lem_36 d (B p) (e := matrixLinearDef_284 (W Ω p) ∘ a o) (hB.2.1 ⟨a o, (matrix_linear_eq_lem_13958 o).symm ▸ fa o, rfl⟩) J₀ j)
  have mvpolyPolyMvpolyDef_202 : ∀ i, ∑ j, a (some i, j) • ψ j = (∑ j, a (none, j) • ψ j) * x₀ i := fun i =>
    sub_eq_zero.1 ((hc a i).symm.trans (Finset.sum_eq_zero fun l _ => by rw [matrix_linear_mem_lem_1776, zero_smul]))
  have sp := fun o => submodule_sum_mem_lem_10 ψ u0 (e := fun j => a (o, j)) (matrix_linear_ne_zero_lem_38 o)
  refine ⟨r, _, ∑ j, a (none, j) • ψ j, h_eq_hyp_9542, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun z => a0 (funext fun x => ?_), ?_, fun Λ _ _ => ?_⟩
  · rcases x with ⟨_ | i, j⟩
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (none, j)) z j
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (some i, j)) ((mvpolyPolyMvpolyDef_202 i).trans (by rw [z, zero_mul])) j
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [mul_one]
      exact sp none
    · rw [← mvpolyPolyMvpolyDef_202]
      exact sp (some i)
  obtain ⟨g, matrixLinearDef_936, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, matrixLinearDef_936, fun L _ _ _ _ ι tensorPower => ?_⟩
  have g1 := convexMeasureDef_860 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι tensorPower
  beta_reduce at g1
  rw [e, map_smul, matrix_det_sum_eq_lem_32] at g1
  have e2 : matrix_linear_le_of_matrix_lem_2 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [matrix_linear_le_of_matrix_lem_2, map_sum, map_smul]
  show CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m' c' b' (g • matrix_linear_le_of_matrix_lem_2 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

theorem matrixDef_8 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {n m : ℕ} (e : Fin n ≃ σ)
    {D : σ → Derivation k K K} {g : K} (h : GT.Regular2 (D ∘ e) m g) : g ∈ CombinatoricsGraphNs470 D m := submodule_iff_lem_30.2 fun O o => by
  obtain ⟨a, u, rfl⟩ := h O o.1 o.2
  refine ⟨fun i => u (e.symm i), fun i => (u _).2, ?_⟩
  have e1 : (Matrix.of fun i j => (D ∘ e) i (u j : K)).det = IsDerivExistsPred14 D fun i => (u (e.symm i) : K) := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self e _)
    ext a b
    exact congrArg (fun x => D (e a) (u x : K)) (e.symm_apply_apply b).symm
  rw [e1, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _

end UniformPoints2.ArtinGaloisNs2566.V
