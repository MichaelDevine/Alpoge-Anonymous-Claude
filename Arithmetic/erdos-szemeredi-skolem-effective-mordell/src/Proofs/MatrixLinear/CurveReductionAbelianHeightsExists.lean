module
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs820
public import Proofs.ArtinGalois.CurveReductionArtinGalois1256
public import Proofs.CombinatoricsGraph.CurveReductionCoeffNatDeg
public import Proofs.ArtinGalois.CurveReductionSum368

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace SchemesCurvesNs262

variable {g d : ℕ} (X : SchemesCurvesNs262 g d) {c : ℕ}

abbrev abelian_heights_exists_lem_138 : CoreArithmeticNs1746 X.convex_measure_eq_lem_122 X.L := ((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L X.x)

def PolynomialRingsNs2092 {α : Type} [Fintype α] (e : α → X.K) (la : Fin 3 → α → Fin (c + 1)) (G : X.F[X][Y]) : Prop :=
  ArtinGaloisNs2528 X.abelian_heights_exists_lem_138 (fun i => algebraMap X.K X.L (artinGaloisDef_1340 e la i))
    (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)))

def CoreArithmeticNs150 {α : Type} [Fintype α] (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) : Prop :=
  ∀ P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L,
    ArtinGaloisNs3078 (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la))) (algebraMap X.K X.L (artinGaloisDef_1564 (artinGaloisDef_1340 e la)))
      (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) P ∨
    ArtinGaloisNs3078 (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la'))) (algebraMap X.K X.L (artinGaloisDef_1564 (artinGaloisDef_1340 e la')))
      (G'.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) P

structure DerivInjStruct2 (u v : X.K) (G : X.F[X][Y]) (k : ℕ) (s : X.K) (N : X.F[X][Y]) : Prop where
  degree_lt : N.degree < (8 * g - 8 : ℕ)
  coeff_nat_deg_le_lem_88 : ArtinGaloisNs2758 (k * (8 * g - 8) ^ 2) N
  eq : aevalAeval u v N * matrixLinearDef_196 X.F X.x u ^ k = s * aevalAeval u v (derivative G) ^ (k * (8 * g - 8))

variable {X} {α : Type} [Fintype α] {e : α → X.K} {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

private theorem matrix_linear_eq_of_inj_lem_28 :
    Function.Injective fun G : X.F[X][Y] => G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)) :=
  map_injective _ (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective)

private theorem artin_galois_eq_lem_8688 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

private theorem matrix_linear_eq_lem_6086 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (artinGaloisDef_278 s) = artinGaloisDef_278 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem matrix_linear_eq_lem_11510 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (artinGaloisDef_1564 s) = artinGaloisDef_1564 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem deg_le_lem_18 : IsDerivCoeffExistsPred2 X.convex_measure_eq_lem_122 (algebraMap X.K X.L X.x) :=
  artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental

theorem deg_eq_lem_48 (hg : 2 ≤ g) : X.abelian_heights_exists_lem_138.degree = (8 * g - 8 : ℕ) := by
  have hd := (deg_eq_lem_46 (deg_le_lem_18 (X := X))).1
  rw [X.finrank_mem_lem_8] at hd
  rw [abelian_heights_exists_lem_138, map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem matrix_linear_eq_lem_10370 (i : Fin 3) :
    algebraMap X.K X.L (artinGaloisDef_1340 e la i) = artinGaloisDef_1340 (fun a => algebraMap X.K X.L (e a)) la i := by
  simp [artinGaloisDef_1340, submoduleSumDef, map_sum]

theorem artin_galois_exists_lem_202 {G₁ : X.convex_measure_eq_lem_122[X][Y]}
    (h : ArtinGaloisNs2528 X.abelian_heights_exists_lem_138 (artinGaloisDef_1340 (fun a => algebraMap X.K X.L (e a)) la) G₁) :
    ∃ G : X.F[X][Y], G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122)) = G₁ ∧ X.PolynomialRingsNs2092 e la G := by
  have hm : artinGaloisDef_1340 (fun a => algebraMap X.K X.L (e a)) la = fun i => algebraMap X.K X.L (artinGaloisDef_1340 e la i) :=
    funext fun i => (matrix_linear_eq_lem_10370 i).symm
  rw [hm] at h
  have hp := h.CombinatoricsGraphNs350
  rw [← matrix_linear_eq_lem_6086, ← matrix_linear_eq_lem_11510] at hp
  obtain ⟨G₀, hG₀, -⟩ := hp.core_arithmetic_eq_lem_18102 (F := X.F)
  exact ⟨G₀, hG₀, by rw [PolynomialRingsNs2092, hG₀]; exact h⟩

theorem PolynomialRingsNs2092.artin_galois_eq_lem_3658 (h : X.PolynomialRingsNs2092 e la G) :
    ArtinGaloisNs1122 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G := by
  have hc : ArtinGaloisNs2528 _ _ _ := h
  have hp := hc.CombinatoricsGraphNs350
  rw [← matrix_linear_eq_lem_6086, ← matrix_linear_eq_lem_11510] at hp
  obtain ⟨G₀, hG₀, h₀⟩ := hp.core_arithmetic_eq_lem_18102 (F := X.F)
  rwa [matrix_linear_eq_of_inj_lem_28 hG₀] at h₀

theorem PolynomialRingsNs2092.coeff_nat_deg_eq_lem (hg : 2 ≤ g) (h : X.PolynomialRingsNs2092 e la G) : G.natDegree = 8 * g - 8 := by
  have hc : ArtinGaloisNs2528 _ _ _ := h
  have := hc.coeff_nat_deg_eq_lem
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective),
    deg_eq_lem_48 hg] at this
  exact_mod_cast this

theorem PolynomialRingsNs2092.coeff_nat_deg_le_lem_88 (hg : 2 ≤ g) (h : X.PolynomialRingsNs2092 e la G) : ArtinGaloisNs2758 (8 * g - 8) G := by
  have hc : ArtinGaloisNs2528 _ _ _ := h
  have ht := hc.nat_deg_fld_2
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective),
    h.coeff_nat_deg_eq_lem hg] at ht
  exact ht.matrix_linear_prop_of_mvpoly_poly_lem (algebraMap X.F X.convex_measure_eq_lem_122).injective

theorem PolynomialRingsNs2092.matrix_linear_ne_zero_lem_18 (h : X.PolynomialRingsNs2092 e la G) : artinGaloisDef_1340 e la 0 ≠ 0 ∧
    aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (derivative G) ≠ 0 ∧
    matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ≠ 0 := by
  have hc : ArtinGaloisNs2528 _ _ _ := h
  have hy := hc.CombinatoricsGraphNs350.deriv_iff_lem_8.2 hc.IsMvpolyPolyExistsPred114
  rw [← matrix_linear_eq_lem_6086, ← matrix_linear_eq_lem_11510, derivative_map, artin_galois_eq_lem_8688] at hy
  have hx := (artin_galois_iff_lem_552 deg_le_lem_18).1 hc.IsMvpolyPolyExistsPred114
  rw [← matrix_linear_eq_lem_6086, ← artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L X.transcendental] at hx
  refine ⟨fun h0 => hc.matrix_linear_ne_zero_lem_18.1 (by rw [h0, map_zero]), fun h0 => hy (by rw [h0, map_zero]),
    fun h0 => hx (by rw [h0, map_zero])⟩

theorem artin_galois_exists_lem_578 (hg : 2 ≤ g) (hc : 8 * (8 * g - 8) ^ 4 ≤ c)
    (he : Submodule.span X.F (Set.range e) = X.SchemesCurvesStruct118 4) :
    ∃ (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]), X.PolynomialRingsNs2092 e la G ∧ X.PolynomialRingsNs2092 e la' G' ∧
      X.CoreArithmeticNs150 e la la' G G' ∧
      ∀ P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L, P.nat_deg_exists_lem (algebraMap X.K X.L (artinGaloisDef_1340 e la 0)) + X.abelian_heights_exists_lem_138 P ≤ 1 := by
  have hm (la : Fin 3 → α → Fin (c + 1)) : artinGaloisDef_1340 (fun a => algebraMap X.K X.L (e a)) la =
      fun i => algebraMap X.K X.L (artinGaloisDef_1340 e la i) := funext fun i => (matrix_linear_eq_lem_10370 i).symm
  have matrix_linear_eq_zero_lem_1192 : Submodule.span X.convex_measure_eq_lem_122 (Set.range fun a => algebraMap X.K X.L (e a)) = matrixDef_200 X.abelian_heights_exists_lem_138 :=
    submodule_eq_lem_48 X.transcendental he
  have hg' : 2 * genus X.convex_measure_eq_lem_122 X.L + 1 ≤ 8 * g - 8 := by rw [X.finrank_mem_lem_8]; omega
  obtain ⟨la, la', G₁, val_fld_2232, h₁, h₁', h_step_hyp_59630, -, hcov⟩ :=
    combinatorics_graph_exists_of_submodule_deg_lem_2 (deg_eq_lem_48 hg) hg' (submodule_card_sum_exists_lem _ c) hc matrix_linear_eq_zero_lem_1192
  obtain ⟨G, hG, h_cont_hyp_150⟩ := artin_galois_exists_lem_202 h₁
  obtain ⟨G', hG', h_step_hyp_30264⟩ := artin_galois_exists_lem_202 h₁'
  refine ⟨la, la', G, G', h_cont_hyp_150, h_step_hyp_30264, fun P => ?_, fun P => ?_⟩
  · simpa only [hG, hG', hm, matrix_linear_eq_lem_6086, matrix_linear_eq_lem_11510] using hcov P
  · rw [matrix_linear_eq_lem_10370]
    exact h_step_hyp_59630 P

theorem PolynomialRingsNs2092.mvpoly_poly_exists_lem_32 (hg : 2 ≤ g) (h : X.PolynomialRingsNs2092 e la G) {s : X.K} (hs : s ∈ X.SchemesCurvesStruct118 4) :
    ∃ A : X.F[X][Y], A.degree < (8 * g - 8 : ℕ) ∧ ArtinGaloisNs2758 (8 * g - 8) A ∧
      s / artinGaloisDef_1340 e la 0 * aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (derivative G) =
        aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) A := by
  have hc : ArtinGaloisNs2528 _ _ _ := h
  have hinj := map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective
  have hs' : algebraMap X.K X.L s ∈ matrixDef_200 (((1 : ℕ) : ℤ) • X.abelian_heights_exists_lem_138) := by
    rw [Nat.cast_one, one_smul]
    exact hs
  obtain ⟨q, h_step_hyp_9328, hqt, hq⟩ :=
    hc.CombinatoricsGraphNs350.deriv_deg_nat_deg_lt_lem_2 hc.nat_deg_fld_2 hc.IsMvpolyPolyExistsPred114 ((hc.matrix_linear_iff_lem_174 1 _).1 hs')
  have hp := hc.CombinatoricsGraphNs350
  rw [natDegree_map_eq_of_injective hinj, h.coeff_nat_deg_eq_lem hg, Nat.add_sub_cancel_left] at hqt
  rw [← matrix_linear_eq_lem_6086, ← matrix_linear_eq_lem_11510] at hp hq
  rw [derivative_map, artin_galois_eq_lem_8688, pow_one, ← map_div₀, ← map_mul] at hq
  obtain ⟨A, hA, h_eq_hyp_822⟩ := hp.witt_subspace_exists_of_supp_lem (F := X.F) h_step_hyp_9328 hq.symm
  subst hA
  refine ⟨A, ?_, hqt.matrix_linear_prop_of_mvpoly_poly_lem (algebraMap X.F X.convex_measure_eq_lem_122).injective, h_eq_hyp_822.symm⟩
  rw [degree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, h.coeff_nat_deg_eq_lem hg] at h_step_hyp_9328
  exact h_step_hyp_9328

end SchemesCurvesNs262

end Arithmetic2.CurveReduction
