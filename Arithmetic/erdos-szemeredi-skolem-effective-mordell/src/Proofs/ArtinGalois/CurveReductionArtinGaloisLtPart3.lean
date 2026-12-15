module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNePart2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart10
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEq

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

namespace ArtinGaloisNs2982

variable (V : ArtinGaloisNs2982 s d Ω)

private theorem artin_galois_lt_lem_552 : 0 < s.σ.coreArithmeticDef_362 := by
  have := s.σ.two_le
  unfold WittSubspaceNs8.coreArithmeticDef_362
  omega

private theorem artin_galois_eq_lem_7596 (c : s.σ.Γ) :
    ∃ G : V.PolynomialRingsNs28[X][Y], CoreArithmeticNs3424 s.σ.coreArithmeticDef_362 G ∧ ∀ o, G.map (mapRingHom (V.value_2 o)) = (V.C o).G c := by
  obtain ⟨G, -, -, hG⟩ := matrix_linear_eq_lem_13686 (la := V.measurableDef_6 c) s.σ.two_le
    (fun o => (V.admissible o).toCoreArithmeticNs10) (fun o => ⟨_, (V.C o).schemes_curves_mem_lem_198 c⟩)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ o, G.map (mapRingHom (V.value_2 o)) = (V.C o).G c := fun o =>
    (hG o).artin_galois_eq_lem_3658.convex_measure_mem_lem_14 ((V.C o).schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658
  refine ⟨G, PolynomialRingsNs822.coeff_mem_lem_72.polynomial.polynomial_rings_prop_lem_1958 fun o => ?_, mvpoly_poly_coeff_eq_lem_106⟩
  rw [mvpoly_poly_coeff_eq_lem_106]
  exact coeff_nat_deg_eq_lem_26 ((V.C o).schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658.monic
    (((V.C o).schemes_curves_mem_lem_198 c).coeff_nat_deg_eq_lem s.σ.two_le)

private theorem convex_measure_prop_lem_20 (A : s.σ.Γ) {w : ∀ o, (V.X o).K}
    (hw : w ∈ ArtinGaloisNs702 (fun o => (V.X o).F) V.J (fun o => (V.C o).artinGaloisDef_1550 A) fun o => (V.C o).artinGaloisDef_428 A)
    {N : ∀ o, (V.X o).F[X][Y]} (hN : ∀ o, (V.C o).ArtinGaloisNs666 A (N o) (w o)) :
    ∃ q : V.PolynomialRingsNs28[X][Y], ∀ o, q.map (mapRingHom (V.value_2 o)) = N o := by
  obtain ⟨G, h_measurable_hyp_90, hG⟩ := artin_galois_eq_lem_7596 V A
  obtain ⟨P, Q, h⟩ := hw
  refine PolynomialRingsNs822.core_arithmetic_exists_of_deg_lem (x := fun o => (V.C o).artinGaloisDef_1550 A)
    (y := fun o => (V.C o).artinGaloisDef_428 A) artin_galois_lt_lem_552 h_measurable_hyp_90
    (fun o => by rw [hG]; exact ((V.C o).schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658) Q P (fun o => (h o).1) N
    (fun o => (hN o).degree_lt) fun o => ?_
  have h2 := (h o).2
  rw [core_arithmetic_eq_lem_15256, core_arithmetic_eq_lem_15256] at h2
  rw [map_sub, map_mul, (hN o).eq, h2, sub_self]

private theorem artin_galois_mem_lem_372 (A B : s.σ.Γ) (j : Fin 3) :
    (fun o => (V.C o).artinGaloisDef_1590 A B j) ∈
      ArtinGaloisNs702 (fun o => (V.X o).F) V.J (fun o => (V.C o).artinGaloisDef_1550 A) fun o => (V.C o).artinGaloisDef_428 A := by
  have : (fun o => (V.C o).artinGaloisDef_1590 A B j) =
      ∑ a, ((V.measurableDef_6 B j a : ℕ) : ∀ o, (V.X o).K) * fun o => V.e o a / artinGaloisDef_1340 (V.e o) (V.measurableDef_6 A) 0 := by
    funext o
    simp [ArtinGaloisNs1470.artinGaloisDef_1590, artinGaloisDef_1340, submoduleSumDef, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (matrix_linear_mem_lem_1816 s.σ.two_le
    (fun o => (V.admissible o).toCoreArithmeticNs10) (fun o => ⟨_, (V.C o).schemes_curves_mem_lem_198 A⟩) a)

private theorem artin_galois_mem_lem_20 (A c : s.σ.Γ) :
    (fun o => (V.C o).matrixDef_20 c) ∈
      ArtinGaloisNs702 (fun o => (V.X o).F) V.J (fun o => (V.C o).artinGaloisDef_1550 A) fun o => (V.C o).artinGaloisDef_428 A := by
  obtain ⟨G, -, hG⟩ := artin_galois_eq_lem_7596 V c
  obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := matrix_linear_mem_lem_2618 s.σ.two_le (fun o => (V.admissible o).toCoreArithmeticNs10)
    (fun o => ⟨_, (V.C o).schemes_curves_mem_lem_198 A⟩) (V.measurableDef_6 c)
  convert ArtinGaloisNs702.core_arithmetic_mem_lem_552 hu core_arithmetic_eq_lem_15176 (derivative G) using 1
  funext o
  rw [core_arithmetic_eq_lem_15256, ← derivative_map, hG]

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 (A : s.σ.Γ) (p : V.PolynomialRingsNs28[X]) :
    (fun o => aeval ((V.C o).artinGaloisDef_1550 A) (p.map (V.value_2 o))) ∈
      ArtinGaloisNs702 (fun o => (V.X o).F) V.J (fun o => (V.C o).artinGaloisDef_1550 A) fun o => (V.C o).artinGaloisDef_428 A := by
  convert ArtinGaloisNs702.core_arithmetic_le_lem_10 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).artinGaloisDef_1550 A)
    (y := fun o => (V.C o).artinGaloisDef_428 A) (Polynomial.C p) using 1
  funext o
  simp [core_arithmetic_eq_lem_15256]

private theorem artin_galois_exists_lem_580 (A : s.σ.Γ) (o : Ω) :
    ∃ N, (V.C o).ArtinGaloisNs666 A N
      (aeval ((V.C o).artinGaloisDef_1550 A) ((V.C o).matrix_linear_eq_lem_10600 A ^ s.artinGaloisDef_754) / (V.C o).matrixDef_20 A ^ s.σ.coreArithmeticDef_362) := by
  have hpd : 0 < s.σ.coreArithmeticDef_362 := artin_galois_lt_lem_552
  have hle : s.σ.coreArithmeticDef_362 ≤ s.artinGaloisDef_754 := by
    unfold ArtinGaloisNs502.artinGaloisDef_754
    nlinarith
  have hP := ((V.C o).schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658
  have IsPolyCoeffNatDegLePred6 : ((V.C o).G A).natDegree = s.σ.coreArithmeticDef_362 := ((V.C o).schemes_curves_mem_lem_198 A).coeff_nat_deg_eq_lem s.σ.two_le
  obtain ⟨U, W, hUW⟩ := deriv_eq_of_nat_deg_lem_4 (n := s.σ.coreArithmeticDef_362) (G := (V.C o).G A) hpd IsPolyCoeffNatDegLePred6.le
  have hY : (V.C o).matrixDef_20 A ≠ 0 := ((V.C o).schemes_curves_mem_lem_198 A).matrix_linear_ne_zero_lem_18.2.1
  have core_arithmetic_eq_lem_15176 := congrArg (aevalAeval ((V.C o).artinGaloisDef_1550 A) ((V.C o).artinGaloisDef_428 A)) hUW
  rw [map_add, map_mul, map_mul, hP.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at core_arithmetic_eq_lem_15176
  refine ⟨(derivative ((V.C o).G A) ^ (s.artinGaloisDef_754 - s.σ.coreArithmeticDef_362) * W ^ s.artinGaloisDef_754) %ₘ (V.C o).G A, ?_⟩
  convert (V.C o).artin_galois_prop_lem_1964 A
    (derivative ((V.C o).G A) ^ (s.artinGaloisDef_754 - s.σ.coreArithmeticDef_362) * W ^ s.artinGaloisDef_754) using 1
  have deriv_coeff_nat_deg_le_lem_6 : (V.C o).matrixDef_20 A ^ s.artinGaloisDef_754 =
      (V.C o).matrixDef_20 A ^ (s.artinGaloisDef_754 - s.σ.coreArithmeticDef_362) * (V.C o).matrixDef_20 A ^ s.σ.coreArithmeticDef_362 := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [ArtinGaloisNs1470.matrix_linear_eq_lem_10600, map_pow, ← core_arithmetic_eq_lem_15176, div_eq_iff (pow_ne_zero _ hY), map_mul, map_pow, map_pow, mul_pow, deriv_coeff_nat_deg_le_lem_6]
  ring

private theorem artin_galois_eq_lem_6088 (A B : s.σ.Γ) :
    ∃ χ : V.PolynomialRingsNs28[X][Y], ∀ o, χ.map (mapRingHom (V.value_2 o)) = (V.C o).artinGaloisDef_1290 A B := by
  obtain ⟨G, h_measurable_hyp_90, hG⟩ := artin_galois_eq_lem_7596 V A
  let L : ArtinGaloisNs1328 Empty V.PolynomialRingsNs28 :=
    { G := G, π := Polynomial.X, b := 0, ρ := 1, val_fld_4166 := 1, D := 1, num := fun e => e.elim,
      wt := fun e => e.elim }
  have hL : L.ArtinGaloisNs664 s.σ.coreArithmeticDef_362 1 := ⟨h_measurable_hyp_90, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
  have hpr : (fun o => (V.C o).artinGaloisDef_350 A B) ∈
      ArtinGaloisNs702 (fun o => (V.X o).F) V.J (fun o => (V.C o).artinGaloisDef_1550 A) fun o => (V.C o).artinGaloisDef_428 A :=
    mul_mem (pow_mem (artin_galois_mem_lem_372 V A B 0) _) (artin_galois_mem_lem_20 V A B)
  exact artin_galois_eq_lem_5754 (η := fun o => (V.C o).matrixDef_10 (.inl A)) artin_galois_lt_lem_552 one_pos hL
    (fun o => by
      show ArtinGaloisNs1122 _ _ (G.map _)
      rw [hG]
      exact ((V.C o).schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658)
    (fun o => by
      show (V.C o).artinGaloisDef_1550 A = aeval _ (Polynomial.C (V.value_2 o 1) *
        (Polynomial.X.map (V.value_2 o) - Polynomial.C (V.value_2 o 0)))
      simp)
    hpr (fun o => (V.C o).artin_galois_eq_lem_9900 A B)

private theorem coeff_sum_eq_zero_of_nat_deg_lem_2 {M : ℕ} (hM : M ≠ 0) (m n : V.PolynomialRingsNs28[X]) (hm : ∀ o, CoreArithmeticNs3424 M (m.map (V.value_2 o)))
    (hc : ∀ o, IsCoprime (m.map (V.value_2 o)) (n.map (V.value_2 o))) :
    ∃ a : V.PolynomialRingsNs28[X], ∀ o, (a.map (V.value_2 o)).degree < (m.map (V.value_2 o)).degree ∧
      m.map (V.value_2 o) ∣ 1 - a.map (V.value_2 o) * n.map (V.value_2 o) := by
  have h_deg_hyp_10 : m.natDegree ≤ M := PolynomialRingsNs822.coeff_mem_lem_72.nat_deg_abs_le_lem_2 fun o => (hm o).2
  obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_add_mul_eq_C_resultant m n h_deg_hyp_10 le_rfl (Or.inl hM)
  have hr0 : ∀ o, (resultant m n M n.natDegree).1 o ≠ 0 := fun o => by
    have e1 : (resultant m n M n.natDegree).1 o =
        resultant (m.map (V.value_2 o)) (n.map (V.value_2 o)) M n.natDegree := by
      rw [resultant_map_map]
      rfl
    rw [e1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := V.value_2 o) (p := n))
    rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, (hm o).1, one_pow, one_mul, ← (hm o).coeff_nat_deg_eq_lem]
    exact resultant_ne_zero _ _ (hc o)
  let sum_le_lem_556 : V.PolynomialRingsNs28 := ⟨fun o => ((resultant m n M n.natDegree).1 o)⁻¹,
    PolynomialRingsNs822.convex_measure_mem_lem_6 (resultant m n M n.natDegree).2⟩
  refine ⟨Polynomial.C sum_le_lem_556 * q, fun o => ⟨?_, ?_⟩⟩
  · rw [degree_eq_natDegree (hm o).coeff_le_lem_2.ne_zero, (hm o).coeff_nat_deg_eq_lem,
      Polynomial.map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hq)
  · have h1 := congrArg (Polynomial.map (V.value_2 o)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h1
    have h_eq_hyp_2206 : Polynomial.C (V.value_2 o sum_le_lem_556) * Polynomial.C (V.value_2 o (resultant m n M n.natDegree)) = 1 := by
      rw [← map_mul]
      simp [sum_le_lem_556, hr0 o]
    refine ⟨Polynomial.C (V.value_2 o sum_le_lem_556) * p.map (V.value_2 o), ?_⟩
    rw [Polynomial.map_mul, map_C]
    linear_combination (-Polynomial.C (V.value_2 o sum_le_lem_556)) * h1 - h_eq_hyp_2206

end ArtinGaloisNs2982

theorem ArtinGaloisNs2982.artin_galois_prop_of_coprime_lem (V : ArtinGaloisNs2982 s d Ω) (A B : s.σ.Γ)
    (hm : ∀ o, CoreArithmeticNs3424 (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362) ((V.C o).polyCoeffDef_4 A B))
    (hc : ∀ o, IsCoprime ((V.C o).polyCoeffDef_4 A B) ((V.C o).matrix_linear_eq_lem_10600 A)) :
    ∃ P : CoreArithmeticNs244 V.PolynomialRingsNs28, ∀ o, (V.C o).ArtinGaloisNs1794 A B (P.schemesCurvesDef_528 (V.value_2 o)) := by
  classical
  obtain ⟨G, h_measurable_hyp_90, hG⟩ := artin_galois_eq_lem_7596 V A
  choose CoreArithmeticNs3504 h_le_hyp_12796 h_step_hyp_38578 using fun o => (V.C o).artin_galois_exists_lem_272 A B 1
  choose CombinatoricsGraphNs1088 h_tot_deg_le_hyp_6 h_dvd_hyp_80 using fun o => (V.C o).artin_galois_exists_lem_272 A B 0
  obtain ⟨num, hnum⟩ := convex_measure_prop_lem_20 V A (mul_mem (artin_galois_mem_lem_372 V A B 1) (artin_galois_mem_lem_20 V A A)) h_le_hyp_12796
  obtain ⟨den, hden⟩ := convex_measure_prop_lem_20 V A (mul_mem (artin_galois_mem_lem_372 V A B 0) (artin_galois_mem_lem_20 V A A)) h_tot_deg_le_hyp_6
  have h_step_hyp_52294 : ∀ o, (V.C o).ArtinGaloisNs666 A (num.map (mapRingHom (V.value_2 o)))
      ((V.C o).artinGaloisDef_1590 A B 1 * (V.C o).matrixDef_20 A) := fun o => by rw [hnum]; exact h_le_hyp_12796 o
  have h_eq_hyp_1110 : ∀ o, (V.C o).ArtinGaloisNs666 A (den.map (mapRingHom (V.value_2 o)))
      ((V.C o).artinGaloisDef_1590 A B 0 * (V.C o).matrixDef_20 A) := fun o => by rw [hden]; exact h_tot_deg_le_hyp_6 o
  set matrix_linear_le_lem_1332 : V.PolynomialRingsNs28[X] := derivDef_84 s.σ.coreArithmeticDef_362 G ^ s.artinGaloisDef_754 with hnB
  have hn : ∀ o, matrix_linear_le_lem_1332.map (V.value_2 o) = (V.C o).matrix_linear_eq_lem_10600 A ^ s.artinGaloisDef_754 := fun o => by
    rw [hnB, Polynomial.map_pow, ← artin_galois_eq_lem_2936, hG]
  obtain ⟨l, hl⟩ := PolynomialRingsNs822.nat_deg_prop_lem_24 matrix_linear_le_lem_1332 fun o => by
    rw [hn]
    exact pow_ne_zero _ ((V.C o).polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 A)
  choose MatrixLinearNs1202 h_lt_hyp_628 using artin_galois_exists_lem_580 V A
  obtain ⟨pc, hpc⟩ := convex_measure_prop_lem_20 V A (ArtinGaloisNs702.core_arithmetic_mem_lem_34 (artin_galois_mem_of_mvpoly_poly_lem_90 V A matrix_linear_le_lem_1332)
    (pow_mem (artin_galois_mem_lem_20 V A A) _)) (N := MatrixLinearNs1202) fun o => by
      rw [hn]
      exact h_lt_hyp_628 o
  obtain ⟨χ, h_step_hyp_268⟩ := artin_galois_eq_lem_6088 V A B
  let lc : V.PolynomialRingsNs28 := ⟨fun o => (((χ.coeff 0).coeff (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362)).1 o)⁻¹,
    PolynomialRingsNs822.convex_measure_mem_lem_6 ((χ.coeff 0).coeff _).2⟩
  have hlc : ∀ o, V.value_2 o lc = (V.C o).coeffDef_88 A B := fun o => by
    simp only [lc, PolynomialRingsNs822.mvpoly_poly_eq_lem_820, ArtinGaloisNs1470.coeffDef_88, ← h_step_hyp_268 o, coeff_map, coe_mapRingHom]
  have hpn : ∀ o, (Polynomial.C lc * χ.coeff 0).map (V.value_2 o) = (V.C o).polyCoeffDef_4 A B := fun o => by
    rw [Polynomial.map_mul, map_C, hlc, ArtinGaloisNs1470.polyCoeffDef_4, ← h_step_hyp_268 o, coeff_map, coe_mapRingHom]
  have h_step_hyp_6414 : ∀ o, (V.C o).coeffDef_88 A B ≠ 0 := fun o => by
    have h1 := (hm o).1
    rw [ArtinGaloisNs1470.polyCoeffDef_4, coeff_C_mul] at h1
    exact left_ne_zero_of_mul_eq_one h1
  choose CombinatoricsGraphNs300 h_deg_tot_deg_le_hyp using fun o => (V.C o).artin_galois_exists_lem_310 A B (h_step_hyp_52294 o) (h_eq_hyp_1110 o) (h_step_hyp_6414 o)
  have hw : (fun o => aeval ((V.C o).artinGaloisDef_1550 A)
      ((matrix_linear_le_lem_1332 * (Polynomial.C lc * χ.coeff 0) ^ s.artinGaloisDef_754).map (V.value_2 o)) /
      aevalAeval ((V.C o).artinGaloisDef_1550 A) ((V.C o).artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 ((V.C o).G A)
        (den.map (mapRingHom (V.value_2 o))) (num.map (mapRingHom (V.value_2 o))))) ∈
      ArtinGaloisNs702 (fun o => (V.X o).F) V.J (fun o => (V.C o).artinGaloisDef_1550 A) fun o => (V.C o).artinGaloisDef_428 A := by
    refine ArtinGaloisNs702.core_arithmetic_mem_lem_34 (artin_galois_mem_of_mvpoly_poly_lem_90 V A _) ?_
    convert ArtinGaloisNs702.core_arithmetic_le_lem_10 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).artinGaloisDef_1550 A)
      (y := fun o => (V.C o).artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 G den num) using 1
    funext o
    rw [core_arithmetic_eq_lem_15256, ← core_arithmetic_eq_lem_5680, hG]
  obtain ⟨cont_eq_lem_72, hwc⟩ := convex_measure_prop_lem_20 V A hw (N := CombinatoricsGraphNs300) fun o => by
    rw [Polynomial.map_mul, hn, Polynomial.map_pow, hpn]
    exact h_deg_tot_deg_le_hyp o
  have hmo : ∀ o, CoreArithmeticNs3424 (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362 * s.artinGaloisDef_754)
      (((Polynomial.C lc * χ.coeff 0) ^ s.artinGaloisDef_754).map (V.value_2 o)) := fun o => by
    rw [Polynomial.map_pow, hpn]
    refine coeff_nat_deg_eq_lem_26 ((hm o).coeff_le_lem_2.pow _) ?_
    rw [(hm o).coeff_le_lem_2.natDegree_pow, (hm o).coeff_nat_deg_eq_lem]
    ring
  obtain ⟨a, ha⟩ := coeff_sum_eq_zero_of_nat_deg_lem_2 V (by have := artin_galois_lt_lem_552 (s := s); unfold ArtinGaloisNs502.artinGaloisDef_754; positivity)
    _ matrix_linear_le_lem_1332 hmo fun o => by
      rw [Polynomial.map_pow, hpn, hn]
      exact (hc o).pow
  refine ⟨⟨num, den, pc, cont_eq_lem_72, matrix_linear_le_lem_1332, l, matrix_linear_le_lem_1332.natDegree, a, χ, lc⟩, fun o => ?_⟩
  refine ⟨h_step_hyp_52294 o, h_eq_hyp_1110 o, hn o, hl.map _, ?_, h_step_hyp_268 o, hlc o, ?_, ?_, ?_⟩
  · show (V.C o).ArtinGaloisNs666 A (pc.map _) (aeval _ (matrix_linear_le_lem_1332.map (V.value_2 o)) / _)
    rw [hpc, hn]
    exact h_lt_hyp_628 o
  · show (V.C o).ArtinGaloisNs666 A (cont_eq_lem_72.map _) _
    rw [hwc, CoreArithmeticNs244.poly_coeff_eq_lem_42]
    convert h_deg_tot_deg_le_hyp o using 2
    · show aeval _ (matrix_linear_le_lem_1332.map (V.value_2 o) * ((Polynomial.C lc * χ.coeff 0).map (V.value_2 o)) ^ s.artinGaloisDef_754) = _
      rw [hn, hpn]
    · rfl
  · rw [CoreArithmeticNs244.poly_coeff_eq_lem_42, ← Polynomial.map_pow]
    exact (ha o).1
  · rw [CoreArithmeticNs244.poly_coeff_eq_lem_42, ← Polynomial.map_pow]
    exact (ha o).2

end Arithmetic2.CurveReduction
