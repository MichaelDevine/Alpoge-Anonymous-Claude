module
public import Proofs.ArtinGalois.CurveReductionCombinatoricsGraphLe
public import Proofs.CoreArithmetic.CurveReductionPolyEq250
public import Proofs.CoreArithmetic.CurveReductionCoeffMem72
public import Proofs.MatrixLinear.CurveReductionDiscrFinrankSubmodule
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart4

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] [∀ o, Field (K o)]
  [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ} {x y : ∀ o, K o} {κ : Type} {n m : ℕ} {L : ArtinGaloisNs1328 κ (PolynomialRingsNs822 F J)}
  {η : ∀ o, Frame (F o) (K o)}

open PolynomialRingsNs822


private theorem artin_galois_eq_lem_4764 {k K : Type} [Field k] [Field K] [Algebra k K]
    {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

private theorem artin_galois_eq_lem_8730 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : ArtinGaloisNs1328 κ k}
    (hL : L'.ArtinGaloisNs664 n m) (x₀ : K) : aeval x₀ L'.π = aeval (L'.artinGaloisDef_50 x₀) (C L'.ρ * X + C L'.b) := by
  have h : L'.artinGaloisDef_50 x₀ = algebraMap k K L'.val_fld_4166 * (aeval x₀ L'.π - algebraMap k K L'.b) := by
    rw [ArtinGaloisNs1328.artinGaloisDef_50, ArtinGaloisNs1328.mvpolyPolyDef_630, map_mul, map_sub, aeval_C, aeval_C]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h, ← mul_assoc, ← map_mul, hL.unit, map_one, one_mul,
    sub_add_cancel]

private theorem artin_galois_eq_lem_4918 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : ArtinGaloisNs1328 κ k}
    {x₀ y₀ : K} (hL : L'.ArtinGaloisNs664 n m) (hn : 0 < n) (hm : 0 < m) (h : ArtinGaloisNs1122 x₀ y₀ L'.G) (P : k[X][Y])
    {T : K} (hT : T = L'.artinGaloisDef_50 x₀) :
    Algebra.trace k⟮T⟯ K (aevalAeval x₀ y₀ P) =
      aeval (AdjoinSimple.gen k T) ((IsArtinGaloisLtPred10 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b)) := by
  apply (algebraMap k⟮T⟯ K).injective
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_comp]
  subst hT
  rw [← artin_galois_eq_lem_8730 hL x₀, ← h.artin_galois_eq_lem_1220 hL.val_fld_782 hn hm hL.val_fld_1472]
  exact artin_galois_eq_lem_4764 (hL.artin_galois_eq_lem_10368 x₀) _

private theorem artin_galois_eq_lem_10040 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : ArtinGaloisNs1328 κ k}
    {x₀ y₀ : K} (hL : L'.ArtinGaloisNs664 n m) (hn : 0 < n) (hm : 0 < m) (h : ArtinGaloisNs1122 x₀ y₀ L'.G) (P : k[X][Y])
    {ζ : Frame k K} (hζ : ζ.T = L'.artinGaloisDef_50 x₀) :
    ζ.artinGaloisDef_116 (aevalAeval x₀ y₀ P) = (IsArtinGaloisLtPred10 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b) :=
  Frame.artin_galois_eq_lem_8428 (artin_galois_eq_lem_4918 hL hn hm h P hζ)

private theorem artin_galois_eq_lem_7298 {k K : Type} [Field k] [Field K] [Algebra k K] {ζ : Frame k K} {T : K}
    (hζ : ζ.T = T) {w : K} (hw : ζ.LinearRecurrenceNs w) :
    Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) (ζ.artinGaloisDef_116 w) := by
  subst hζ
  exact hw.prod_mem_lem_156

private theorem artin_galois_eq_lem_4134 (o : Ω) (p : (PolynomialRingsNs822 F J)[X]) :
    aevalAeval (x o) (y o) ((C (p.comp L.mvpolyPolyDef_630)).map (mapRingHom (value_2 o))) =
      aeval ((L.schemesCurvesDef_528 (value_2 o)).artinGaloisDef_50 (x o)) (p.map (value_2 o)) := by
  rw [map_C, coe_mapRingHom, aevalAeval_C, Polynomial.map_comp, aeval_comp, ← ArtinGaloisNs1328.poly_eq_lem_250]
  rfl

private theorem artin_galois_eq_lem_5642 (hn : 0 < n) (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (L.schemesCurvesDef_528 (value_2 o)).G)
    (hη : ∀ o, (η o).T = (L.schemesCurvesDef_528 (value_2 o)).artinGaloisDef_50 (x o)) {u : ∀ o, K o} (hu : u ∈ ArtinGaloisNs702 F J x y)
    (hreg : ∀ o, (η o).LinearRecurrenceNs (u o)) :
    ∃ q : (PolynomialRingsNs822 F J)[X], ∀ o, q.map (value_2 o) = (η o).artinGaloisDef_116 (u o) := by
  obtain ⟨P, Q, hPQ⟩ := hu
  obtain ⟨U, D, hD, W, hW⟩ := core_arithmetic_exists_lem_730 hn hm (G := L.G) hL.val_fld_782 hxy hL.val_fld_1472 (b := L.b) hL.unit Q
    fun o => (hPQ o).1
  refine mvpoly_poly_ne_zero_lem_52 D ((IsArtinGaloisLtPred10 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) hD _ fun o => ?_
  have hG : aevalAeval (x o) (y o) (L.G.map (mapRingHom (value_2 o))) = 0 := (hxy o).aeval_eq_zero
  have h_le_hyp_15030 := congrArg (fun p => aevalAeval (x o) (y o) (p.map (mapRingHom (value_2 o)))) hW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, hG, zero_mul] at h_le_hyp_15030
  rw [show C L.val_fld_4166 * (L.π - C L.b) = L.mvpolyPolyDef_630 from rfl, artin_galois_eq_lem_4134, sub_eq_zero] at h_le_hyp_15030
  have hmul : aeval ((η o).T) (D.map (value_2 o)) * u o =
      aevalAeval (x o) (y o) ((P * U).map (mapRingHom (value_2 o))) := by
    have h2 := (hPQ o).2
    rw [core_arithmetic_eq_lem_15256, core_arithmetic_eq_lem_15256] at h2
    rw [hη o, ← h_le_hyp_15030, Polynomial.map_mul, map_mul, ← h2]
    ring
  have matrix_linear_mem_lem_1702 := Frame.artin_galois_eq_lem_1204 (hreg o) (D.map (value_2 o))
  rw [hmul, artin_galois_eq_lem_10040 (hL.map (value_2 o)) hn hm (hxy o) _ (hη o)] at matrix_linear_mem_lem_1702
  rw [mul_comm, ← matrix_linear_mem_lem_1702, Polynomial.map_comp, ← artin_galois_eq_lem_7910 (value_2 o) hm hL.val_fld_782.coeff_le_lem_2 hL.val_fld_1472]
  simp [ArtinGaloisNs1328.schemesCurvesDef_528]

theorem coeff_mem_lem_182 (hn : 0 < n) (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (L.schemesCurvesDef_528 (value_2 o)).G)
    (hη : ∀ o, (η o).T = (L.schemesCurvesDef_528 (value_2 o)).artinGaloisDef_50 (x o)) {u : ∀ o, K o} (hu : u ∈ ArtinGaloisNs702 F J x y)
    (hreg : ∀ o, (η o).LinearRecurrenceNs (u o)) (i : ℕ) :
    (fun o => ((η o).artinGaloisDef_116 (u o)).coeff i) ∈ PolynomialRingsNs822 F J := by
  obtain ⟨q, hq⟩ := artin_galois_eq_lem_5642 hn hm hL hxy hη hu hreg
  simp_rw [← hq, coeff_map, mvpoly_poly_eq_lem_820]
  exact (q.coeff i).2

private theorem artin_galois_eq_lem_4052 (hn : 0 < n) (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (L.schemesCurvesDef_528 (value_2 o)).G)
    (hη : ∀ o, (η o).T = (L.schemesCurvesDef_528 (value_2 o)).artinGaloisDef_50 (x o)) (o : Ω) : (η o).degree_2 = n * m := by
  rw [Frame.degree_2, hη o]
  exact (hL.map (value_2 o)).finrank_eq_lem_232 hn hm (hxy o)

theorem artin_galois_eq_lem_5754 (hn : 0 < n) (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (L.schemesCurvesDef_528 (value_2 o)).G)
    (hη : ∀ o, (η o).T = (L.schemesCurvesDef_528 (value_2 o)).artinGaloisDef_50 (x o)) {u : ∀ o, K o} (hu : u ∈ ArtinGaloisNs702 F J x y)
    {D : ℕ} (hreg : ∀ o, (η o).MatrixLinearNs102 D (u o)) :
    ∃ χ : (PolynomialRingsNs822 F J)[X][Y], ∀ o, χ.map (mapRingHom (value_2 o)) = (η o).coeffSumDef (u o) := by
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_lem_4052 hn hm hL hxy hη
  have hc := Frame.coeff_mem_lem_52 η IsPolyCoeffNatDegLePred6 (fun o => (hreg o).1) fun j _ i =>
    coeff_mem_lem_182 hn hm hL hxy hη (pow_mem hu (j + 1)) (fun o => (hreg o).1.pow _) i
  obtain ⟨χ, -, -, hχ⟩ := poly_coeff_nat_deg_le_lem_34 (fun o => (η o).coeffSumDef (u o)) (n * m * (D + 1))
    (fun o => by
      rw [Frame.coeff_nat_deg_eq_lem_48, IsPolyCoeffNatDegLePred6 o]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
    (fun o j => ((hreg o).coeff_nat_deg_le_lem_50 j).trans (by
      rw [IsPolyCoeffNatDegLePred6 o]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ D)))
    fun i j => hc i j
  exact ⟨χ, hχ⟩

private theorem core_arithmetic_mem_lem_138 (c : κ) :
    (fun o => (L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c) ∈ ArtinGaloisNs702 F J x y := by
  have h : (fun o => (L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c) = fun o =>
      IsCoreArithmeticEqPred2526 x y o (L.num c) / IsCoreArithmeticEqPred2526 x y o (C (L.D.comp L.mvpolyPolyDef_630)) ^ L.wt c := by
    funext o
    rw [core_arithmetic_eq_lem_15256, core_arithmetic_eq_lem_15256, artin_galois_eq_lem_4134]
    rfl
  rw [h]
  exact ArtinGaloisNs702.core_arithmetic_mem_lem_34 (ArtinGaloisNs702.core_arithmetic_le_lem_10 _) (pow_mem (ArtinGaloisNs702.core_arithmetic_le_lem_10 _) _)

theorem artin_galois_eq_lem_7480 [Fintype κ] (N : ℕ) (hn : 0 < n) (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (L.schemesCurvesDef_528 (value_2 o)).G) (hD : ∀ o, (L.schemesCurvesDef_528 (value_2 o)).D ≠ 0)
    (hη : ∀ o, (η o).T = (L.schemesCurvesDef_528 (value_2 o)).artinGaloisDef_50 (x o)) {D : ℕ}
    (hreg : ∀ o c, (η o).MatrixLinearNs102 D ((L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c)) :
    ∃ t : CoreArithmeticNs704 κ N (PolynomialRingsNs822 F J), ∀ o, (t.schemesCurvesDef_528 (value_2 o)).CoreArithmeticNs294 (L.schemesCurvesDef_528 (value_2 o)) n m ∧
      (∀ c, (t.schemesCurvesDef_528 (value_2 o)).χ c = (η o).coeffSumDef ((L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c)) ∧
      ∀ γ, (t.schemesCurvesDef_528 (value_2 o)).τ γ =
        (η o).artinGaloisDef_116 (∏ c, (L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c ^ (γ c : ℕ)) := by
  choose χ hχ using fun c => artin_galois_eq_lem_5754 hn hm hL hxy hη (core_arithmetic_mem_lem_138 c) fun o => hreg o c
  have hmem : ∀ γ : κ → Fin N, (fun o => ∏ c, (L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c ^ (γ c : ℕ)) ∈
      ArtinGaloisNs702 F J x y := fun γ => by
    have h : (∏ c, (fun o => (L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c) ^ (γ c : ℕ)) ∈
        ArtinGaloisNs702 F J x y := prod_mem fun c _ => pow_mem (core_arithmetic_mem_lem_138 c) _
    convert h using 1
    funext o
    simp [Finset.prod_apply]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (γ : κ → Fin N) o,
      (η o).LinearRecurrenceNs (∏ c, (L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c ^ (γ c : ℕ)) := fun γ o =>
    IsIntegral.prod _ fun c _ => ((hreg o c).1).pow _
  choose τ hτ using fun γ : κ → Fin N => artin_galois_eq_lem_5642 hn hm hL hxy hη (hmem γ) (mvpoly_poly_tot_deg_le_lem_206 γ)
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_lem_4052 hn hm hL hxy hη
  refine ⟨⟨χ, τ⟩, fun o => ⟨?_, fun c => hχ c o, fun γ => hτ γ o⟩⟩
  have h_step_hyp_18768 : ∀ c, CoreArithmeticNs3424 (n * m) ((η o).coeffSumDef ((L.schemesCurvesDef_528 (value_2 o)).value_2 (x o) (y o) c)) := fun c =>
    coeff_nat_deg_eq_lem_26 (Frame.artin_galois_eq_zero_lem_814 _) (by rw [Frame.coeff_nat_deg_eq_lem_48, IsPolyCoeffNatDegLePred6 o])
  refine (CoreArithmeticNs704.artin_galois_iff_lem_852 (hL.map (value_2 o)) hn hm (hxy o) (hD o)).2
    ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · show CoreArithmeticNs3424 _ ((χ c).map (mapRingHom (value_2 o)))
    rw [hχ c o]
    exact h_step_hyp_18768 c
  · show aevalAeval _ _ ((χ c).map (mapRingHom (value_2 o))) = 0
    rw [hχ c o, ← hη o]
    exact (hreg o c).1.artin_galois_eq_zero_lem_124
  · show _ = aeval _ ((τ γ).map (value_2 o))
    rw [hτ γ o]
    exact artin_galois_eq_lem_7298 (hη o) (mvpoly_poly_tot_deg_le_lem_206 γ o)

end Arithmetic2.CurveReduction
