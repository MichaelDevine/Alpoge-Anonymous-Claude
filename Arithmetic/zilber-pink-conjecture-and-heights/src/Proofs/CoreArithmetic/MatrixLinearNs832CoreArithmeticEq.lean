import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 IsMultiplicativeSpectrumPoint AbelianHeightsNs314 CoreArithmeticNs1252 ArtinGaloisNs1938 ArtinGaloisNs2378 ZetaLSeriesNs44 ConvexMeasureNs58 IsValExistsPred CoprimeValStruct)

theorem core_arithmetic_eq_lem_2132 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : IsPrimeValExistsPred4 P) (hQ : IsPrimeValExistsPred4 Q) :
    IsPrimeValExistsPred4 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem core_arithmetic_eq_lem_16836 {P Q : ∀ p, CoreArithmeticNs226 p → Prop} (hP : PolynomialRingsNs402 P) (h : ∀ p v, P p v → Q p v) : PolynomialRingsNs402 Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem core_arithmetic_eq_lem_20140 {P Q : ∀ p, CoreArithmeticNs226 p → Prop} (hP : PolynomialRingsNs402 P) (hQ : PolynomialRingsNs402 Q) : PolynomialRingsNs402 fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := core_arithmetic_eq_lem_2132 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem core_arithmetic_eq_lem_4670 {K K' : CoreArithmeticNs2402} (hle : K ≤ K') {V : ValuationSubring ℂ} {p : ℕ} (h : ConvexMeasureNs1308 K' V p) : ConvexMeasureNs1308 K V p :=
  fun a ha => h a (hle ha)

theorem core_arithmetic_eq_lem_3688 {P Q : ∀ p, CoreArithmeticNs226 p → Prop} (hP : ComplexAnalyticNs6 P) (hQ : ComplexAnalyticNs6 Q) : ComplexAnalyticNs6 fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, core_arithmetic_eq_lem_16836 (core_arithmetic_eq_lem_20140 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact core_arithmetic_eq_lem_4670 le_sup_left hs
  · exact core_arithmetic_eq_lem_4670 le_sup_right hs

theorem core_arithmetic_eq_lem_10320 {P Q R : ∀ p, CoreArithmeticNs226 p → Prop} (hP : ComplexAnalyticNs6 P) (hQ : PolynomialRingsNs402 Q) (h : ∀ p v, P p v → Q p v → R p v) : ComplexAnalyticNs6 R := by
  obtain ⟨K, hK, hP⟩ := hP
  exact ⟨K, hK, core_arithmetic_eq_lem_16836 (core_arithmetic_eq_lem_20140 hP hQ) fun p v h' hs => h p v (h'.1 hs) h'.2⟩

theorem core_arithmetic_eq_lem_1446 : IsArtinGaloisEqPred456 := by
  intro h_step_hyp_29878 h_step_hyp_33620 hRA h_step_hyp_49380 h_step_hyp_56832 h_step_hyp_1230 h_step_hyp_28636 h_step_hyp_21180 h_step_hyp_11578 h_step_hyp_54570 h_step_hyp_4928 h_step_hyp_41244
  intro S hS D c 𝔱 M T o m val_fld_6034 hM h3 hIs
  have coeffSumPolyDef : CombinatoricsGraphNs544 (S.C D) c 𝔱 := h_step_hyp_4928 D (S.C D) c 𝔱 ⟨S⟩ val_fld_6034
  obtain ⟨r, -, hr, hrM, h_eq_hyp_1110⟩ := h_step_hyp_28636.2 _ (h_step_hyp_41244 S hS D c 𝔱 M T o m val_fld_6034 hM h3 hIs) M hM
  have h_eq_hyp_5520 := h_step_hyp_56832 D (S.C D) M T o m hM h3 hIs c 𝔱 r val_fld_6034 coeffSumPolyDef hr hrM h_eq_hyp_1110
  have h_step_hyp_39844 := (h_step_hyp_21180 D c 𝔱 val_fld_6034).1
  obtain ⟨x, hxc, hxQ⟩ := (h_step_hyp_1230 D (S.C D) M T o m hM h3 hIs).1 c h_step_hyp_39844
  have h_step_hyp_29500 : PolynomialRingsNs402 fun p v => m.ArtinGaloisNs1088 v.V x := by
    obtain ⟨N, hN, h⟩ := (h_step_hyp_29878 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have h_step_hyp_61142 := h_step_hyp_49380 D c 𝔱 3 val_fld_6034 (by norm_num)
  have h_compact_hyp_6 := (h_step_hyp_11578 D c 𝔱 val_fld_6034).1
  have hG := (h_step_hyp_1230 D (S.C D) M T o m hM h3 hIs).2
  have hL := h_step_hyp_54570 D (S.C D) M T o m hM h3 hIs
  have val_fld_4420 := hL.2.2 c 𝔱 val_fld_6034
  refine core_arithmetic_eq_lem_10320 (core_arithmetic_eq_lem_3688 h_eq_hyp_5520 h_step_hyp_61142)
    (core_arithmetic_eq_lem_20140 hG (core_arithmetic_eq_lem_20140 hL.2.1 (core_arithmetic_eq_lem_20140 val_fld_4420 h_step_hyp_29500))) ?_
  rintro p v ⟨hb, ht⟩ ⟨hgd, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_log_le_hyp_540, matrix_linear_exists_lem_288⟩ N j A hN hA
  obtain ⟨δ', prop_fld_1140⟩ := ht _ h_compact_hyp_6
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := prop_fld_1140.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_hyp_33620 T m v.V p hgd.1 x).1 matrix_linear_exists_lem_288
  obtain ⟨s, Φ, h_subset_hyp_210, -⟩ := hb δ x I τ prop_fld_1140 hxc hxQ hτ
  obtain ⟨A', hA', h_step_hyp_62280, -⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_170 N j hN
  have h_step_hyp_46682 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst h_step_hyp_46682
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A h_subset_hyp_210 h_step_hyp_62280 (h_log_le_hyp_540 N j A δ hN hA prop_fld_1140)

end PureShimura.MatrixLinearNs832
