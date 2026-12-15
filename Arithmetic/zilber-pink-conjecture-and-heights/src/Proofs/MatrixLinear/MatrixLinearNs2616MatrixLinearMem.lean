import Proofs.MatrixLinear.MatrixLinearNs2616ConvexMeasure662
import Proofs.CoreArithmetic.QCoreArithmeticMemPart2
import Proofs.LinearRecurrence.LinearRecurrenceNs146ComplexAnalyticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832 PureShimura.MatrixLinearNs832.Q
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324)
open PureShimura.MatrixLinearNs806 (matrixMatrixDef_106 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564)
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear mvpoly_poly_eq_lem_4)
open PolynomialRingsNs1434 (submoduleMatrixDef MatrixLinearNs2076)
variable {D : PolynomialRingsNs280} {p M : ℕ} {γ : matrixLinearDef_768 D.n} {δ β : CoreArithmeticNs1920 D.n ℚ}

theorem matrix_linear_mem_lem_2120 (γ : matrixLinearDef_768 D.n) : matrixMatrixDef_106 γ⁻¹.1 * matrixMatrixDef_106 γ.1 = 1 ∧ matrixMatrixDef_106 γ.1 * matrixMatrixDef_106 γ⁻¹.1 = 1 :=
  ⟨by rw [← matrix_eq_lem_1324, Units.inv_mul, matrix_eq_lem_350], by rw [← matrix_eq_lem_1324, Units.mul_inv, matrix_eq_lem_350]⟩
theorem schemes_curves_mem_lem_272 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ArtinGaloisNs3002 D D 1 (matrixMatrixDef_106 γ.1) := ⟨one_pos, (core_arithmetic_exists_lem_732 h).choose_spec.2.1, matrixMatrixDef_106 γ⁻¹.1, (core_arithmetic_exists_lem_732 (inv_mem h)).choose_spec.2.1,
  (matrix_linear_mem_lem_2120 γ).1, (matrix_linear_mem_lem_2120 γ).2, fun i j => by simp⟩
theorem matrix_linear_mem_lem_268 (b : β ∈ submoduleMatrixDef D p M δ) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : matrixMatrixDef_106 γ.1 * β ∈ submoduleMatrixDef D p M δ ∧ β * matrixMatrixDef_106 γ.1 ∈ submoduleMatrixDef D p M δ := by
  obtain ⟨a, b, d, η, η', c, k, k', e⟩ := b
  have q : Eqv p M (matrixMatrixDef_106 γ.1) 1 := matrix_eq_lem_350 (n := D.n) ▸ coprime_eq_lem_22 (core_arithmetic_mem_lem_1012 h)
  exact ⟨⟨one_mul p ▸ LinearRecurrenceNs146.complex_analytic_prop_lem_10 (schemes_curves_mem_lem_272 h) a, LinearRecurrenceNs146.tensor_liouville_eq_lem_70 q b, d, η, _, c, k, one_mul d ▸ LinearRecurrenceNs146.complex_analytic_prop_lem_10 (schemes_curves_mem_lem_272 h) k', by rw [mul_assoc, e, mul_assoc]⟩,
    mul_one p ▸ LinearRecurrenceNs146.complex_analytic_prop_lem_10 a (schemes_curves_mem_lem_272 h), LinearRecurrenceNs146.tensor_liouville_eq_lem_70 b q, d, _, η', c, one_mul d ▸ LinearRecurrenceNs146.complex_analytic_prop_lem_10 (schemes_curves_mem_lem_272 (inv_mem h)) k, k', by
      rw [mul_assoc, ← mul_assoc (matrixMatrixDef_106 _), (matrix_linear_mem_lem_2120 γ).2, one_mul, e]⟩
theorem matrix_linear_eq_lem_7622 : IsCoreArithmeticEqPred488 := by
  classical
  intro _ cn D C M T o m M0 LinearRecurrenceNs110 is c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134
  refine core_arithmetic_eq_of_prime_lem_18 (cn D c 𝔱 M matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (artin_galois_iff_lem_124 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact matrix_linear_mem_lem_268 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (artin_galois_iff_lem_124 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem val_prod_lt_lem_4 {ι : Type} [Fintype ι] {V : ValuationSubring ℂ} {a b : ι → ℂ} (h : ∀ i, a i ∈ V ∧ b i ∈ V ∧ V.valuation (a i - b i) < 1) :
    V.valuation (∏ i, a i - ∏ i, b i) < 1 := by
  have := Finset.prod_induction (s := Finset.univ) (fun i => (a i, b i)) (fun q => q.1 ∈ V ∧ q.2 ∈ V ∧ V.valuation (q.1 - q.2) < 1)
    (fun x y u v => ⟨mul_mem u.1 v.1, mul_mem u.2.1 v.2.1, by
      convert V.valuation.map_add_lt (artin_galois_le_of_matrix_prime_lem u.1 v.2.2) (small u.2.2 v.2.1) using 2
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩) ⟨one_mem _, one_mem _, by simp⟩ fun i _ => h i
  simpa only [Prod.fst_prod, Prod.snd_prod] using this.2.2
theorem matrix_linear_eq_lem_3972 : IsPrimeIffPred28 := by
  classical
  rintro D C _ T o m - - is rfl p v x x' hp pt
  obtain ⟨a, e, prodDef_104, -, χ⟩ := is.prodDef_104
  simp only [matrix_linear_ne_zero_lem_240] at prodDef_104
  have k : ∀ y i, C.θ 3 (o.pr y) i ≠ 0 → ∀ l, T.ev y (m.z l) = T.ev y (m.z (e.symm fun _ => i)) *
      ∏ j, C.θ 3 (o.pr y) (e l j) / C.θ 3 (o.pr y) i := fun y i n l => by
    obtain ⟨s, h⟩ := prodDef_104 y
    simp only [h, Equiv.apply_symm_apply, Finset.prod_div_distrib, mul_assoc]
    rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n)]
  refine ⟨fun ⟨_, u, h⟩ => ?_, fun ⟨i, c, c', h⟩ => ⟨pt, T.ev x (m.z (e.symm fun _ => i)) ^ p / T.ev x' (m.z (e.symm fun _ => i)), fun l => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := (MatrixLinearNs1644.supp_val_iff_lem.1 pt).2
    obtain ⟨l, l1⟩ := MatrixLinearNs1644.coreArithmeticDef_100 c1
    obtain ⟨i, i0, core_arithmetic_le_lem_4728⟩ := tensorLiouvilleDef_6 v.V (C.θ 3 (o.pr x)) ⟨e l 0, fun z => (mvpoly_poly_tot_deg_iff_lem_10.1 (c2 l l1)).1 (by
      obtain ⟨s, h⟩ := prodDef_104 x
      rw [h, Finset.prod_eq_zero (Finset.mem_univ 0) z, mul_zero])⟩
    have q := fun l r => schemes_curves_eq_lem_1120 (pt.1 _) (prod_mem fun j _ => core_arithmetic_le_lem_4728 (e l j)) (k x i i0 l ▸ c2 l r)
    have u1 := sum_ne_zero_of_abs_lem (by rw [map_pow, (q l l1).1, one_pow]) (h (e.symm fun _ => i))
    have core_arithmetic_le_lem_2850 : C.θ 3 (o.pr x') i ≠ 0 := fun z => (mvpoly_poly_tot_deg_iff_lem_10.1 u1).1 (by obtain ⟨s, h⟩ := prodDef_104 x'; simp [h, z])
    have f : ∀ j, v.V.valuation (C.θ 3 (o.pr x') j / C.θ 3 (o.pr x') i - (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) ^ p) < 1 := fun j => by
      have := h (e.symm (Fin.cons j fun _ => i))
      rw [k x i i0, k x' i core_arithmetic_le_lem_2850] at this
      simp only [Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_self i0, div_self core_arithmetic_le_lem_2850, Finset.prod_const_one,
        mul_one] at this
      rw [← val_mem_lem_64 u1]
      convert v.V.valuation.map_sub_lt this (small (h (e.symm fun _ => i)) (pow_mem (core_arithmetic_le_lem_4728 j) p)) using 2
      ring
    obtain ⟨A, A1, A2⟩ := ((χ c).1 c1).2
    have t : ∀ j ∈ A, v.V.valuation (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) = 1 := fun j r => by
      obtain ⟨l, r', n, rfl⟩ := A2 j r
      have := (q l r').2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)] at this
      exact (schemes_curves_eq_lem_1120 (core_arithmetic_le_lem_4728 _) (prod_mem fun j _ => core_arithmetic_le_lem_4728 _) this).1
    exact ⟨i, ⟨artin_galois_iff_lem_260 x, i0, core_arithmetic_le_lem_4728, A, A1, t⟩, ⟨artin_galois_iff_lem_260 x', core_arithmetic_le_lem_2850, fun j => by simpa using add_mem (val_ne_zero_lem_46 (f j)) (pow_mem (core_arithmetic_le_lem_4728 j) p), A, A1,
      fun j r => sum_ne_zero_of_abs_lem (by rw [map_pow, t j r, one_pow]) (f j)⟩, f⟩
  obtain ⟨n, n0⟩ := m.prod_ne_zero_lem_6 x'
  rw [k x i c.2.1 l, k x' i c'.2.1 l, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul (k x' i c'.2.1 n ▸ n0)), mul_pow, ← mul_sub,
    ← Finset.prod_pow]
  exact artin_galois_le_of_matrix_prime_lem (pow_mem (pt.1 _) p) (val_prod_lt_lem_4 fun j => ⟨c'.2.2.1 _, pow_mem (c.2.2.1 _) p, h _⟩)
theorem finrank_submodule_le_lem_2 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) : IsCoreArithmeticEqPred630 := by
  rintro _ _ MatrixLinearSizeNs abs_lt_lem_418 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 matrixLinearDef_900 mk rec mvpoly_poly_tot_deg_exists_lem_44 S al D c 𝔱 _ T o m matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110 is rfl
  obtain ⟨x₀, rfl, r⟩ := (abs_lt_lem_418 D _ 3 T o m M0 LinearRecurrenceNs110 is).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨E, ev⟩ := core_arithmetic_eventually_lem_74 tensor_liouville_eq_lem e2 MatrixLinearSizeNs abs_lt_lem_418 matrixLinearDef_900 mk is
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (rec D (S.C D) _ 𝔱 ⟨S⟩ matrix_linear_mem_of_mvpoly_poly_lem_134).1.2 (mvpoly_poly_tot_deg_exists_lem_44 S al D _ 𝔱 3 T o m matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110 is))
    (core_arithmetic_eq_lem_14050 (prime_eq_lem_160 ev) (val_lt_lem_18 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 is r (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1).2)) ?_
  rintro p v hp ⟨⟨rc, measurableDef_2⟩, ev, fx⟩ δ x y i ty polynomialRingsDef_452 matrix_linear_mem_lem_1776 pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.matrixLinearDef_900 N j k
  have F' : IsCoeffExistsPred14 v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ polynomialRingsDef_452 matrix_linear_mem_lem_1776
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((prime_coprime_exists_lem hp ev.core_arithmetic_ne_zero_lem_70).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← polynomialRingsDef_452] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (artin_galois_prop_of_prime_coprime_lem ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (measurableDef_2 N j A k l)
  obtain ⟨γ, d, d'⟩ := (artin_galois_iff_lem_124 is).1 b.1
  obtain ⟨γ', f, f'⟩ := (artin_galois_iff_lem_124 is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp k)) (pow_pos hp.pos j)
  have matrix_linear_mem_lem_1776 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, tensorLiouvilleDef_56, n₂, c⟩ := (matrixLinearDef_1564 (S.C D)).tot _ σ _ _ u₀ matrix_linear_mem_lem_1776 (Dvd.intro _ rfl) n₀ _ (artin_galois_iff_lem_260 (g • y))
  obtain ⟨β, q, rfl, c'⟩ := core_arithmetic_exists_lem_518 n₂ (artin_galois_eq_lem_326 d' y ▸ core_arithmetic_eq_lem_21866 n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (artin_galois_mem_lem_1330 ev.P ev.i l) _ x₂ tensorLiouvilleDef_56 n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (MatrixLinearNs1644.val_lt_lem_84 (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := artin_galois_exists_lem_82 is q
  have e : matrixMatrixDef_106 β.1 * o.mat δ * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, matrix_eq_lem_1324, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.abs_lt_lem_418 N j A k l (measurableDef_2 N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.polynomialRingsDef_124] using core_arithmetic_mem_lem_84 L r cg⟩
  rw [artin_galois_eq_lem_326 r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← core_arithmetic_eq_lem_9512, ← core_arithmetic_eq_lem_9512, e] at sp
  have complex_analytic_eq_lem_432 := matrix_linear_eq_lem_14044 ev.P ev.i γ d (matrix_linear_eq_lem_13402 ev.P ev.i (matrix_linear_mem_lem_992 ev.P ev.i β.1 rc) (matrix_eq_lem_1324 β.1 _ ▸ matrix_linear_eq_lem_7030 ev.P ev.i (matrix_eq_lem_450
    (core_arithmetic_dvd_lem_168 (c' _ z0) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 (core_arithmetic_dvd_lem_168 (core_arithmetic_ne_zero_lem_468 n₂ _ _ matrix_linear_mem_lem_1776 (Dvd.intro_left _ rfl)) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) c)
      (matrix_eq_lem_450 (core_arithmetic_ne_zero_lem_468 n₀ _ _ matrix_linear_mem_lem_1776 (Dvd.intro_left _ rfl))))))))))
  rw [← matrix_eq_lem_1324, Units.inv_mul_cancel_right, e] at complex_analytic_eq_lem_432
  exact ⟨_, mul_mem q f, by rwa [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512], (artin_galois_iff_of_prime_lem ev.P ev.i hp (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp k)) (core_arithmetic_ne_zero_lem_468 n)).1 complex_analytic_eq_lem_432⟩
theorem submodule_le_lem_102 {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} (h : c ∈ matrixLinearDef_666 𝔱) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) : mvpoly_poly_eq_lem_4 (D' := D) δ c = c :=
  (Submodule.span_le.2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm.trans (congrArg (Rat.cast : ℚ → ℝ) (congrFun (k a r) i))) :
      matrixLinearDef_666 𝔱 ≤ LinearMap.eqLocus (δ.map (Rat.cast : ℚ → ℝ)).mulVecLin .id) h
theorem matrix_linear_eq_lem_5884 (S : WittSubspaceNs1120) (al : ∀ S, CoreArithmeticNs3762.IsPrimeExistsPred136 S) : PolynomialRingsNs1434.IsLinearRecurrenceNePred := fun D C => by
  classical
  simpa only [Function.update_self] using matrix_eq_lem_2064 (al ⟨Function.update S.C D C⟩) D
theorem matrix_linear_eq_lem_12650 (matrixLinearDef_1292 : IsFinrankEqPred26) : IsPolynomialRingsEqPred494 := by
  intro n1 hb IsNormAbsLtPred IsMvpolyPolyCardExistsPred10 abs_lt_lem_418 matrixLinearDef_900 abs_ne_zero_lem_140 D C M T o m M0 LinearRecurrenceNs110 is c 𝔱 r matrix_linear_mem_of_mvpoly_poly_lem_134 rec IsMvpolyPolyCoeffEventuallyPred _ den
  obtain ⟨Δ, -, nat_deg_eq_fld_2, -⟩ := (matrixLinearDef_900 D C M T o m M0 LinearRecurrenceNs110 is).1 r M ⊤
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 den (core_arithmetic_eq_lem_14050 (hb D C M T o m M0 LinearRecurrenceNs110 is c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134) (IsNormAbsLtPred D C M T o m M0 LinearRecurrenceNs110 is c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134 rec))) (prime_eq_lem_160 (matrix_linear_eq_lem_9710
    (matrix_linear_eq_lem_9710 (IsMvpolyPolyCardExistsPred10 D C) (abs_ne_zero_lem_140 D C M T o m M0 LinearRecurrenceNs110 is)) (matrix_linear_eq_lem_9710 (abs_lt_lem_418 D C M T o m M0 LinearRecurrenceNs110 is).2 (prime_eq_lem_202 (card_prod_zmod_mem_lem D.n IsMvpolyPolyCoeffEventuallyPred.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, IsNormAbsLtPred⟩, ⟨IsMvpolyPolyCardExistsPred10, abs_ne_zero_lem_140⟩, abs_lt_lem_418, al⟩ δ x I τ ty polynomialRingsDef_452 IsMvpolyPolyCoeffNeZeroPred matrix_linear_le_lem_368
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, polynomialRingsDef_452, submodule_le_lem_102 matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.prod_ne_zero_lem_6 (δ • x)
  obtain ⟨Φ, b⟩ := (matrixLinearDef_1292 T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (MatrixLinearNs1644.schemes_curves_eq_lem_1672 s _ i).symm, ← e]
    exact div_mem (IsMvpolyPolyCoeffNeZeroPred i) (mem_algebraicClosure_iff.2 (by simpa only [artin_galois_eq_lem_146, inv_inv] using MatrixLinearNs1644.artin_galois_eq_lem_9266 IsMvpolyPolyCoeffNeZeroPred (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p abs_lt_lem_418.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm matrix_linear_le_lem_368 IsMvpolyPolyCoeffNeZeroPred (den Δ x nat_deg_eq_fld_2 polynomialRingsDef_452 matrix_linear_le_lem_368.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((nat_deg_eq_fld_2 η).1 l).1
  have q := prime_coprime_exists_lem hp (core_arithmetic_lt_lem_556 al j)
  have k := abs_ne_zero_lem_140 IsMvpolyPolyCardExistsPred10 _ q (.inl (core_arithmetic_lt_lem_556 al j))
  obtain ⟨η', h', a⟩ := IsNormAbsLtPred δ η x _ ty polynomialRingsDef_452 IsMvpolyPolyCoeffNeZeroPred q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 matrix_linear_le_lem_368.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem cont_eq_zero_lem : IsPolynomialRingsEqPred540 := by
  rintro mvpoly_poly_ideal_mem_lem_2 mvpolyPolyAbsDef_78 ub fg hb st polynomial_rings_eq_lem_7266 matrix_linear_le_lem_842 IsMvpolyPolyCardExistsPred10 abs_lt_lem_418 fx matrix_linear_iff_lem_120 matrixLinearDef_900 abs_ne_zero_lem_140 rec deriv_norm_integral_le_lem_2 - S al D c 𝔱 _ T o m matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110 is rfl
  obtain ⟨x, i, rfl, IsMvpolyPolyCoeffNeZeroPred, z⟩ : ∃ x i, o.pr x = c ∧ m.WittSubspaceNs42 AlgebraicNumbers x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (abs_lt_lem_418 D _ 3 T o m M0 LinearRecurrenceNs110 is).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
    obtain ⟨i, n⟩ := m.prod_ne_zero_lem_6 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (polynomial_rings_exists_lem_664 _ x).trans a, fun l => (MatrixLinearNs1644.schemes_curves_eq_lem_1672 _ x l).symm ▸ mul_mem (inv_mem (b i)) (b l),
      (MatrixLinearNs1644.schemes_curves_eq_lem_1672 _ x i).trans (inv_mul_cancel₀ n)⟩
  obtain ⟨r, -, IsMvpolyPolyCoeffEventuallyPred, matrix_linear_le_lem_238, den⟩ := fx.2 _ (deriv_norm_integral_le_lem_2 S al D _ 𝔱 3 T o m matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110 is) 3 M0
  obtain ⟨Δ, -, nat_deg_eq_fld_2, -⟩ := (matrixLinearDef_900 D _ 3 T o m M0 LinearRecurrenceNs110 is).1 r 3 ⊤
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 den (IsMvpolyPolyCardExistsPred10 D _ 3 T o m M0 LinearRecurrenceNs110 is _ 𝔱 r matrix_linear_mem_of_mvpoly_poly_lem_134 (rec D _ _ 𝔱 ⟨S⟩ matrix_linear_mem_of_mvpoly_poly_lem_134) IsMvpolyPolyCoeffEventuallyPred matrix_linear_le_lem_238 den))
    (core_arithmetic_eq_lem_14050 (hb D _ 3 T o m M0 LinearRecurrenceNs110 is _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134) (core_arithmetic_eq_lem_14050 (st D (S.C D) _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134) (matrix_linear_le_lem_842 S al D _ 𝔱 3 T o m matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110 is rfl)))) (prime_eq_lem_160 (matrix_linear_eq_lem_9710
    (matrix_linear_eq_lem_9710 (matrix_eq_lem_2064 al D) (abs_ne_zero_lem_140 D _ 3 T o m M0 LinearRecurrenceNs110 is)) (matrix_linear_eq_lem_9710 (abs_lt_lem_418 D _ 3 T o m M0 LinearRecurrenceNs110 is).2 (matrix_linear_eq_lem_9710 (prime_eq_lem_202 (card_prod_zmod_mem_lem D.n IsMvpolyPolyCoeffEventuallyPred.pos))
      (prime_eq_lem_202 ((mvpoly_poly_ideal_mem_lem_2 T m m).2 x IsMvpolyPolyCoeffNeZeroPred))))))) ?_
  rintro p v hp ⟨⟨⟨den, matrix_linear_le_of_matrix_lem_2⟩, hb, st, matrix_linear_le_lem_842⟩, ⟨IsMvpolyPolyCardExistsPred10, abs_ne_zero_lem_140⟩, abs_lt_lem_418, al, pt⟩ δ ty
  obtain ⟨I, τ, matrix_linear_le_lem_368⟩ := (mvpolyPolyAbsDef_78 T m v.V p abs_lt_lem_418.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := matrix_linear_le_of_matrix_lem_2 δ x I τ ty rfl IsMvpolyPolyCoeffNeZeroPred matrix_linear_le_lem_368
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => matrix_linear_le_lem_842 δ x y i ty rfl z c.1
    (fg T m v.V p abs_lt_lem_418.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p abs_lt_lem_418.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (abs_lt_lem_418.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x nat_deg_eq_fld_2 rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((nat_deg_eq_fld_2 η).1 l).1
    have := (((abs_ne_zero_lem_140 IsMvpolyPolyCardExistsPred10 _ (prime_coprime_exists_lem hp (core_arithmetic_lt_lem_556 al j)) (.inl (core_arithmetic_lt_lem_556 al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).tensor_liouville_prop_lem_2 u
    exact mvpoly_poly_val_lt_lem_4 (m.artin_galois_mem_lem_456 this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩ := (abs_lt_lem_418.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← polynomial_rings_exists_lem_664 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ polynomial_rings_eq_of_mvpoly_poly_lem_1356 ((f2 _ polynomial_rings_eq_of_mvpoly_poly_lem_1356).1 un)
  obtain ⟨γ, q, e⟩ := (artin_galois_iff_lem_124 is).1 a
  replace polynomial_rings_eq_lem_7266 := fun y' => polynomial_rings_eq_lem_7266 D _ 3 T o m M0 LinearRecurrenceNs110 is rfl p v _ y' hp polynomial_rings_eq_of_mvpoly_poly_lem_1356
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (polynomial_rings_eq_lem_7266 _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (artin_galois_iff_lem_124 is).1 (d β l ((polynomial_rings_eq_lem_7266 _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩

end PureShimura.MatrixLinearNs2616
