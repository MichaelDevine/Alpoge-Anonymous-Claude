import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.PolynomialRings.WPolynomialRings504
import Proofs.PolynomialRings.CMatrixLinearLt

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs960.C
open IntermediateField Set UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J UniformPoints2.W UniformPoints2.ArtinGaloisNs1172.W
open ArtinGaloisNs3042 (Over)

theorem polynomial_rings_iff_lem_290 (core_arithmetic_eq_lem_4136 : UniformPoints2.W.IsPolynomialRingsEqPred160) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {u : σ → K}
    {E : σ → Derivation k K K} (f : ArtinGaloisNs1316 u E) {T : Finset K} (MatrixLinearNs2180 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ CoreArithmeticNs3552 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := core_arithmetic_eq_lem_4136
  have f' := matrix_linear_eq_lem_3746 f (Fintype.equivFin σ).symm
  obtain ⟨s, θ, a, b, d, e, g⟩ := matrixLinearDef_14 core_arithmetic_eq_of_matrix_lem_476 f' T
  obtain ⟨Ξ, -, -, IsNormLePred22⟩ := hc s _ k K _ θ T ⟨a, f'.tb, b, d, e, MatrixLinearNs2180, fun t m => g t (by simpa using m)⟩
  obtain ⟨A, β, h, -, m, ⟨p, q, D, mvpolyPolyDerivDef_68, r⟩⟩ := IsNormLePred22 O o
  exact ⟨A, β, h ∘ Fintype.equivFin σ, m, ⟨p.1, p.2.1, fun i => p.2.2 _⟩, fun O o m v t ht => q O o m v t (ht.imp_right fun x => range_comp_subset_range _ _ x),
    _, matrix_linear_eq_lem_3746 mvpolyPolyDerivDef_68 _, fun i => r _⟩

theorem matrix_linear_exists_lem_146 (core_arithmetic_eq_lem_4136 : UniformPoints2.W.IsPolynomialRingsEqPred160) (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) (polynomial_rings_eq_lem_5734 : UniformPoints2.W.IsValLePred8) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred)
    (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (log : UniformBounds.IsPolynomialRingsEqPred1598) : UniformPoints2.C.ValStruct58 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ _ lo cs f d p matrixLinearDef_666 f' A μ g m m0 ⟨_, _, ⟨core_arithmetic_mem_lem_1174, D, mvpolyPolyDerivDef_68, abs_ne_zero_lem_140⟩, LinearRecurrenceNs164, only⟩ ⟨T, hT⟩ one artinGaloisDef_1108
  obtain rfl : D = E := (matrixLinearDef_1116 k L f.fg σ u f.tb).1.unique mvpolyPolyDerivDef_68 f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have u0 := f.tb.1.ne_zero i
  have int : ArtinGaloisNs846 k A (u i ^ (m + 1) * g) := polynomial_rings_eq_lem_2624 k L f.fg σ u D f A (CoreArithmeticNs3826.W.mvpoly_poly_exists_of_ideal_prime_lem f.tb core_arithmetic_mem_lem_1174) _ fun U pa => by
    have h_step_hyp_27776 := fun a => (artin_galois_eq_lem_4852 k L f.fg σ A U (D a) pa).1 (polynomialRingsDef_504 k A) (fun b => polynomial_rings_eq_lem_780) (polynomial_rings_eq_lem_6790 f.tb core_arithmetic_mem_lem_1174)
    obtain ⟨OptimalSubvarieties, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := val_abs_ne_zero_lem_4 k L f.fg σ U t j dt
    have coreArithmeticDef_570 := (core_arithmetic_eq_lem_4714 k L f.fg σ u D f U u o.2 ⟨fun j => OptimalSubvarieties _ (core_arithmetic_mem_lem_1174 j), D, f, fun a => h_step_hyp_27776 a fun x hx => ⟨hx U o.2 OptimalSubvarieties, abs_ne_zero_lem_140 a x hx⟩⟩).2.1
    simp only [matrix_det_mem_lem_18 f, map_one, one_pow, mul_one] at coreArithmeticDef_570
    have a := polynomial_rings_eq_lem_92 (artinGaloisDef_1108 U o π q)
    rcases ((U.valuation_le_one_iff _).2 (OptimalSubvarieties _ (core_arithmetic_mem_lem_1174 i))).eq_or_lt with e | l
    · rw [one U o OptimalSubvarieties e, matrix_linear_lt_lem_72, pow_zero, mul_one, coreArithmeticDef_570] at a
      exact mul_mem (pow_mem (OptimalSubvarieties _ (core_arithmetic_mem_lem_1174 i)) _) ((U.valuation_le_one_iff _).1 a)
    · refine (U.valuation_le_one_iff _).1 (le_trans ?_ ((coreArithmeticDef_570 _ _ _).1 (matrix_linear_prop_lem_40 q a)))
      rw [mul_comm, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (q.2.2 _ l) _)
  have h_step_hyp_61580 : Over k O := fun c => (cs c).1
  refine ⟨fun U n o => ?_, int O h_step_hyp_61580 LinearRecurrenceNs164, fun P o π q => ?_⟩
  · have pl : (∀ a ∈ A, a ∈ U) → ArtinGaloisNs1958 D U 1 (u i)⁻¹ 1 := fun OptimalSubvarieties => (artin_galois_exists_lem_16 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 deriv_sum_eq_of_coeff_lem f o fun j => OptimalSubvarieties _ (core_arithmetic_mem_lem_1174 j)).resolve_right fun x => n (only U OptimalSubvarieties x)
    refine ⟨fun π q => ?_, pl⟩
    rw [polynomial_rings_eq_lem_3906]
    by_cases OptimalSubvarieties : ∀ a ∈ A, a ∈ U
    · have := ((pl OptimalSubvarieties).pow (m + 1)).smul (g' := u i ^ (m + 1) * g * π ^ m) (γ' := 1) (by
        rw [one_pow, mul_one, U.valuation_le_one_iff]
        exact mul_mem (int U o.2 OptimalSubvarieties) (pow_mem ((U.valuation_le_one_iff _).1 q.2.1.le) _))
      rwa [mul_one, mul_comm, mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)] at this
    · obtain ⟨a, x⟩ := not_forall.1 OptimalSubvarieties
      obtain ⟨ha, x⟩ := Classical.not_imp.1 x
      exact polynomial_rings_ne_zero_lem_214 q x (polynomial_rings_eq_lem_2068 (matrix_linear_prop_lem_40 q (artinGaloisDef_1108 U o π q)) ⟨a, ha⟩)
  rw [polynomial_rings_eq_lem_3906]
  obtain ⟨Q, hQ⟩ := comp φ P
  have h_step_hyp_13986 : Over k Q := fun c => (hQ _).2 ⟨(cs c).1, (cs c).2 ▸ o.2 c⟩
  have h_mem_hyp_1070 : π ∈ P := (P.valuation_le_one_iff _).1 q.2.1.le
  by_cases mvpolyPolyDef_588 : ∀ a ∈ A, a ∈ Q
  · refine polynomial_rings_eq_lem_6140 f' (fun j => ?_) (mul_mem ((hQ _).1 (int Q h_step_hyp_13986 mvpolyPolyDef_588)).2 (pow_mem h_mem_hyp_1070 _))
    obtain ⟨j, rfl⟩ := ε.surjective j
    exact (matrixLinearDef_666 j).2 ▸ ((hQ _).1 (mvpolyPolyDef_588 _ (core_arithmetic_mem_lem_1174 j.1))).2
  obtain ⟨a, x⟩ := not_forall.1 mvpolyPolyDef_588
  obtain ⟨ha, x⟩ := Classical.not_imp.1 x
  classical
  obtain ⟨B, β, h, h_step_hyp_41918, matrix_linear_le_lem_368⟩ := polynomial_rings_iff_lem_290 core_arithmetic_eq_lem_4136 core_arithmetic_eq_of_matrix_lem_476 f (Finset.notMem_erase 0 T) h_step_hyp_13986
  obtain ⟨D', sum_exists_lem_330, -⟩ := matrix_linear_le_lem_368.deriv_sum_eq_of_coeff_lem
  have ConvexMeasureNs1902 := ((matrixLinearDef_1116 k L f.fg σ h sum_exists_lem_330.tb).2 u D f).1
  have H : ArtinGaloisNs846 k B (a * g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ (m + 1)) := polynomial_rings_eq_lem_2624 k L f.fg σ u D f B (CoreArithmeticNs3826.W.mvpoly_poly_exists_of_ideal_prime_lem sum_exists_lem_330.tb matrix_linear_le_lem_368.mem.2.2) _ fun U pa => by
    obtain ⟨c1, c2⟩ := (polynomial_rings_eq_lem_5734 k L f.fg σ h D' sum_exists_lem_330 _ B β matrix_linear_le_lem_368).2 U pa
    obtain ⟨CombinatoricsGraphNs356, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := val_abs_ne_zero_lem_4 k L f.fg σ U t j dt
    rcases ((U.valuation_le_one_iff _).2 (CombinatoricsGraphNs356 _ matrix_linear_le_lem_368.mem.1)).eq_or_lt with e | l
    · have b := polynomial_rings_eq_lem_2068 (artinGaloisDef_1108 U o π q) ⟨a, ha⟩
      rw [hT U o fun t m => ?_, matrix_linear_lt_lem_72, pow_zero, mul_one, (core_arithmetic_eq_lem_4714 k L f.fg σ u D f U h o.2 (c1 e)).2.1, one_mul, ← map_pow,
        ← CoreArithmeticNs3826.W.val_iff_lem_160 (pow_ne_zero _ ConvexMeasureNs1902)] at b
      · rw [div_pow, mul_div_left_comm]
        exact mul_mem (pow_mem (prod_mem fun j _ => CombinatoricsGraphNs356 _ (matrix_linear_le_lem_368.mem.2.2 j)) _) b
      · by_cases z : t = 0
        · exact z ▸ U.zero_mem
        · exact (U.valuation_le_one_iff _).1 (matrix_linear_le_lem_368.unit U o.2 CombinatoricsGraphNs356 e t (Or.inl (Finset.mem_erase.2 ⟨z, m⟩))).le
    · exact matrixLinearDef_900 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_exists_lem_172 f sum_exists_lem_330 dt (c2 l) fun π q => (mul_assoc a g _).symm ▸ polynomial_rings_eq_lem_2068 (matrix_linear_prop_lem_40 q (artinGaloisDef_1108 U o π q)) ⟨a, ha⟩
  obtain ⟨h_step_hyp_24624, HP⟩ := (hQ _).1 (H Q h_step_hyp_13986 h_step_hyp_41918)
  obtain ⟨r, coreArithmeticDef_1504, hr⟩ := InjValStruct2 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 deriv_sum_eq_of_coeff_lem log φ lo ε cs f d p matrixLinearDef_666 f' (fun b => ((hQ _).1 (h_step_hyp_41918 _ (matrix_linear_le_lem_368.mem.2.2 b))).1) sum_exists_lem_330.tb.1.ne_zero
  refine polynomial_rings_ne_zero_lem_214 q (a := φ ⟨a, LinearRecurrenceNs164 a ha⟩) (fun y => x ((hQ a).2 ⟨_, y⟩)) ?_
  have := ((hr P π o q).pow (m + 1)).smul (γ' := 1) (by rw [one_pow, mul_one]; exact (P.valuation_le_one_iff _).2 HP)
  rw [mul_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at this
  rw [← mul_assoc, ← map_mul]
  convert this using 3
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => sum_exists_lem_330.tb.1.ne_zero j
  refine Subtype.ext (show a * (u i ^ (m + 1) * g) = a * g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ (m + 1) * (r : L) ^ (m + 1) from ?_)
  rw [coreArithmeticDef_1504, mul_assoc _ _ (_ ^ _), ← mul_pow, mul_left_comm _ (u i), div_mul_div_cancel₀ ConvexMeasureNs1902, div_self P0]
  ring

end UniformPoints2.PolynomialRingsNs960.C
