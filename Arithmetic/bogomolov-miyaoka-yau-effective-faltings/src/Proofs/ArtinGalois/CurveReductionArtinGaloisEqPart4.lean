module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.ArtinGalois.CurveReductionArtinGalois2456

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e)

omit C in
theorem artin_galois_eq_lem_5746 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

theorem artin_galois_eq_lem_5852 (c : s.σ.Γ) : Transcendental X.F (C.artinGaloisDef_1550 c) :=
  (C.schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658.transcendental

theorem artin_galois_eq_lem_4938 (c : s.σ.Γ) :
    matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 c)) = 1 := by
  have hx := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental
  have hu := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L (C.artin_galois_eq_lem_5852 c)
  rw [artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L X.transcendental, mul_comm, ← artin_galois_eq_lem_5720 hx hu, artin_galois_eq_lem_9070 hx]

theorem artin_galois_eq_lem_7496 (c : s.σ.Γ) {k : ℕ} {w : X.K} {N : X.F[X][Y]}
    (hN : X.DerivInjStruct2 (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) (C.G c) k w N) :
    derivDef_126 (algebraMap X.K X.L (C.artinGaloisDef_1550 c)) (algebraMap X.K X.L (C.artinGaloisDef_428 c))
        ((C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) s.σ.coreArithmeticDef_362 k
        (N.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) =
      algebraMap X.K X.L w * matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 c)) (algebraMap X.K X.L X.x) ^ k := by
  obtain ⟨-, hP, -⟩ := (C.schemes_curves_mem_lem_198 c).matrix_linear_ne_zero_lem_18
  have h1 := congrArg (algebraMap X.K X.L) hN.eq
  have h2 := C.artin_galois_eq_lem_4938 c
  have hP' : algebraMap X.K X.L (C.matrixDef_20 c) ≠ 0 := (_root_.map_ne_zero _).2 hP
  rw [derivDef_126, derivative_map, artin_galois_eq_lem_5746, artin_galois_eq_lem_5746,
    div_eq_iff (pow_ne_zero _ hP')]
  simp only [map_mul, map_pow] at h1
  have h3 : (matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 c))) ^ k = 1 := by rw [h2, one_pow]
  have hn : s.σ.coreArithmeticDef_362 = 8 * s.σ.g - 8 := rfl
  rw [hn]
  linear_combination (-(algebraMap X.K X.L (aevalAeval (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) N))) * h3 +
    matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 c)) (algebraMap X.K X.L X.x) ^ k * h1

omit C in
theorem artin_galois_eq_lem_5152 (u : Fin 3 → X.K) :
    artinGaloisDef_278 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (artinGaloisDef_278 u) :=
  (map_div₀ _ _ _).symm

omit C in
theorem artin_galois_eq_lem_8950 (u : Fin 3 → X.K) :
    artinGaloisDef_1564 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (artinGaloisDef_1564 u) :=
  (map_div₀ _ _ _).symm

theorem artin_galois_eq_lem_9638 {Nf : s.σ.CoreArithmeticStepNs2 → X.F[X][Y]} {W : s.σ.CoreArithmeticStepNs2 → X.K} (u : s.σ.CoreArithmeticStepNs2)
    (hN : X.DerivInjStruct2 (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236) (C.G s.σ.polynomial_rings_eq_lem_6236) (s.σ.wt u) (W u)
      (Nf u)) :
    s.σ.artinGaloisDef_68 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) u =
      algebraMap X.K X.L (W u) *
        matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L X.x) ^ s.σ.wt u :=
  C.artin_galois_eq_lem_7496 _ hN

theorem matrixLinearDef_8 {Nf : s.σ.CoreArithmeticStepNs2 → X.F[X][Y]} {W : s.σ.CoreArithmeticStepNs2 → X.K} {t : X.F} (ht : t ≠ 0)
    (hW : ∀ u, W u ∈ X.SchemesCurvesStruct118 (s.σ.wt u))
    (hN : ∀ u, X.DerivInjStruct2 (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236) (C.G s.σ.polynomial_rings_eq_lem_6236) (s.σ.wt u)
      (W u) (Nf u))
    (h_step_hyp_260 : ∀ c j, W (s.σ.s c j) = t • artinGaloisDef_1340 e (la c) j) :
    s.σ.MatrixLinearNs52 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) ∧
      (∀ c, s.σ.artinGaloisDef_1550 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) c = algebraMap X.K X.L (C.artinGaloisDef_1550 c)) ∧
      ∀ c, s.σ.artinGaloisDef_428 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) c = algebraMap X.K X.L (C.artinGaloisDef_428 c) := by
  have hu0 := C.artin_galois_eq_lem_5852 s.σ.polynomial_rings_eq_lem_6236
  have h_le_hyp_4490 : ∀ c j, s.σ.artinGaloisDef_798 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
      (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) c j =
      algebraMap X.F X.convex_measure_eq_lem_122 t • (algebraMap X.K X.L (artinGaloisDef_1340 e (la c) j) *
        matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L X.x) ^ 4) := by
    intro c j
    have h := C.artin_galois_eq_lem_9638 (s.σ.s c j) (hN (s.σ.s c j))
    rw [s.σ.prop_fld_1860 c j, h_step_hyp_260 c j] at h
    rw [WittSubspaceNs8.artinGaloisDef_798, ← s.σ.prop_fld_1860 c j]
    refine h.trans ?_
    rw [s.σ.prop_fld_1860 c j, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply X.F X.convex_measure_eq_lem_122 X.L]
    ring
  have hmem : ∀ u, s.σ.artinGaloisDef_68 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
      (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) u ∈
      submoduleDef_316 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (s.σ.wt u) := by
    intro u
    rw [C.artin_galois_eq_lem_9638 u (hN u), ← artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L hu0, ← map_pow, ← map_mul]
    exact (artin_galois_iff_lem_846 X.transcendental hu0).1 (hW u)
  have key := WittSubspaceNs8.artin_galois_prop_lem_2600 (k := X.convex_measure_eq_lem_122) (K := X.L) (σ := s.σ) X.finrank_mem_lem_8
    (artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental) (s := fun c j => algebraMap X.K X.L (artinGaloisDef_1340 e (la c) j))
    (fun c => C.schemes_curves_mem_lem_198 c) (artin_galois_eq_lem_5152 _).symm (artin_galois_eq_lem_8950 _).symm
    ((_root_.map_ne_zero _).2 ht) h_le_hyp_4490 hmem
    (fun P => by simpa only [artin_galois_eq_lem_5152, artin_galois_eq_lem_8950] using C.covers P) (fun P => C.simple P)
  refine ⟨key.1, fun c => (key.2.1 c).trans (artin_galois_eq_lem_5152 _), fun c => (key.2.2 c).trans (artin_galois_eq_lem_8950 _)⟩

theorem artin_galois_prop_lem_1660 {x' : s.σ.AbsVariant6 → X.convex_measure_eq_lem_122}
    (hx : WittSubspaceNs8.MatrixLinearNs2520 x' (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)))
    (hG : ∀ c, WittSubspaceNs8.mvpolyPolyDef_636 x' c = (C.G c).map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
    (hcx : ∀ c, s.σ.artinGaloisDef_1550 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
      (WittSubspaceNs8.mvpolyPolyDef_636 x') (WittSubspaceNs8.coreArithmeticDef_2572 x') c = algebraMap X.K X.L (C.artinGaloisDef_1550 c))
    (h_mem_hyp_4048 : ∀ c, s.σ.artinGaloisDef_428 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
      (WittSubspaceNs8.mvpolyPolyDef_636 x') (WittSubspaceNs8.coreArithmeticDef_2572 x') c = algebraMap X.K X.L (C.artinGaloisDef_428 c))
    {u : s.σ.CoreArithmeticStepNs2} {w : X.K} {Nf : X.F[X][Y]} (h_le_hyp_1094 : WittSubspaceNs8.coreArithmeticDef_2572 x' u = Nf.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))
    (hN : X.DerivInjStruct2 (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236) (C.G s.σ.polynomial_rings_eq_lem_6236) (s.σ.wt u) w Nf)
    (c : s.σ.Γ) {M : X.F[X][Y]} (hM : WittSubspaceNs8.coreArithmeticDef_472 x' c u = M.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) :
    aevalAeval (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) M * matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 c) ^ s.σ.wt u =
      w * C.matrixDef_20 c ^ (s.σ.wt u * s.σ.coreArithmeticDef_362) := by
  have hns : s.σ.artinGaloisDef_68 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
      (algebraMap X.K X.L (C.artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)) (WittSubspaceNs8.mvpolyPolyDef_636 x') (WittSubspaceNs8.coreArithmeticDef_2572 x') u =
      algebraMap X.K X.L w *
        matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L X.x) ^ s.σ.wt u := by
    simp only [WittSubspaceNs8.artinGaloisDef_68, WittSubspaceNs8.artinGaloisDef_1272]
    rw [h_le_hyp_1094, hG]
    exact C.artin_galois_eq_lem_7496 _ hN
  have h := hx.deriv_eq_lem_790 c u
  rw [hns, hcx, h_mem_hyp_4048, hM, hG, derivative_map, artin_galois_eq_lem_5746, artin_galois_eq_lem_5746] at h
  have hx0 := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental
  have hξ := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L (C.artin_galois_eq_lem_5852 s.σ.polynomial_rings_eq_lem_6236)
  rw [artin_galois_eq_lem_5720 hξ hx0 (algebraMap X.K X.L (C.artinGaloisDef_1550 c)),
    ← artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L X.transcendental (C.artinGaloisDef_1550 c)] at h
  have hδ : matrixLinearDef_196 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) (algebraMap X.K X.L X.x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.artin_galois_eq_lem_4938 s.σ.polynomial_rings_eq_lem_6236)
  refine (algebraMap X.K X.L).injective ?_
  simp only [map_mul, map_pow]
  refine mul_left_cancel₀ (pow_ne_zero (s.σ.wt u) hδ) ?_
  linear_combination (-1 : X.L) * h

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
