import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394
import Proofs.PolynomialRings.CurveReductionPolynomialRingsExists
import Proofs.CoreArithmetic.ComplexAnalyticNs108PrimeExistsPred194
import Proofs.PolynomialRings.ComplexAnalyticNs108MvpolyPolyExists
import Proofs.MatrixLinear.ArtinGaloisNs1388ZmodPrime34
import Proofs.PolynomialRings.CoreArithmeticInjNsPolynomialRingsNs2
import Proofs.MatrixLinear.CurveReductionPolynomialRingsNs1260
import Proofs.WittSubspace.ArtinGaloisNs1548AbsEqZero
import Proofs.ArtinGalois.IArtinGaloisMem
import Proofs.ArtinGalois.PolynomialRingsNs1186CardProdMem
import Proofs.ArtinGalois.IArtinGaloisNs678
import Proofs.ArtinGalois.RArtinGaloisLe
import Proofs.ArtinGalois.RContLt12
import Proofs.ArtinGalois.CoreArithmeticNs1376MvpolyPolyFinrank
set_option autoImplicit false
noncomputable section
section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open MvPolynomial MatrixLinearNs2372.CurveReduction
theorem combinatorics_graph_eq_lem_5680 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrFinrankLogExistsPred32 := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => MatrixLinearNs2372.CoreArithmeticInjNs.ArtinGaloisNs1388.P.AbelianHeightsNs278 k⟩
theorem combinatorics_graph_eq_lem_3574 (H : MatrixLinearNs1854) (h_step_hyp_50750 : MatrixLinearNs1458) : IsMvpolyPolyCardExistsPred4 := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ PolynomialRingsNs1210 hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := h_step_hyp_50750 σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul PolynomialRingsNs1210 PolynomialRingsNs1210)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ PolynomialRingsNs1210
  have hP : PolynomialRingsNs2 (ConvexMeasureNs736 p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (MatrixLinearNs1270.core_arithmetic_prop_lem_8 _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have linear_recurrence_eq_lem_486 := Finset.mem_range.1 hk
      have c : PolynomialRingsNs2 (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [mvpoly_poly_deriv_eq_lem_106]
      exact (c.mul (PolynomialRingsNs2.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (ConvexMeasureNs736 p) = 0 := by rw [polynomial_rings_eq_of_mvpoly_poly_lem_390, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (ConvexMeasureNs736 p)) = abelian_heights_lt_lem_46 T u := by
    rw [mvpoly_poly_deriv_eq_zero_lem_42, polynomial_rings_eq_of_mvpoly_poly_lem_390, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, abelian_heights_lt_lem_46]
  have key : ∃ g, PolynomialRingsNs2 g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      abelian_heights_lt_lem_46 T u ^ (2 * Λ.card) * polyDef_4 δ Λ (aeval x q) = aeval x g := by
    have matrixLinearDef_1370 : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, PolynomialRingsNs2.mono hq (by simp; omega) (by simp; omega), by simp [polyDef_4]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (PolynomialRingsNs2.matrix_linear_le_lem_32 H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← matrix_linear_eq_lem_192 δ x (a := none) (b := some i₀) (y := polyDef_4 δ Λ (aeval x q)) (by simp) h1 (fun i n1 polynomial_rings_not_lem_24 => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => polynomial_rings_not_lem_24 (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [polyDef_4, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [polyDef_4]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have matrix_linear_prop_lem_1706 : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left PolynomialRingsNs1210 6)
  have mvpoly_poly_eq_lem_1986 : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have polynomial_rings_eq_lem_4406 : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (CoreArithmeticNs1650.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (CoreArithmeticNs1650.polynomialRingsDef_42 i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end MatrixLinearNs2372.CoreArithmeticInjNs
end

section
namespace MatrixLinearNs2372.CurveReduction
open Polynomial
theorem combinatorics_graph_prop_lem_276 (p1 : PolynomialRingsNs244) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (sg : CardAbsSumStruct) (refl : MvpolyPolyDegStruct8) (ext : IsMatrixExistsPred210) (h4 : ArtinGaloisNs2688) (core_arithmetic_eq_lem_23628 : ArtinGaloisNs122) (prim : FinrankSumStruct2)
    (matrix_linear_eq_lem_10600 : IsMatrixLinearEqPred1560) (combinatorics_graph_eq_lem_444 : PolynomialRingsStruct108) (polynomial_rings_eq_lem_3332 : IsMvpolyPolyCardExistsPred4) : IsMvpolyPolyFinrankExistsPred52 := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, polynomial_rings_eq_lem_3332⟩ := polynomial_rings_eq_lem_3332 R₀ hR
  let combinatorics_graph_mem_lem_228 : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (combinatorics_graph_mem_lem_228 W + 1) * combinatorics_graph_mem_lem_228 W * (2 * combinatorics_graph_mem_lem_228 W) + combinatorics_graph_mem_lem_228 W ^ c₀
  let f2 : ℕ → ℕ := fun W => combinatorics_graph_mem_lem_228 W + (combinatorics_graph_mem_lem_228 W + (f1 W + 1) * combinatorics_graph_mem_lem_228 W)
  let h_step_hyp_60198 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let linear_recurrence_eq_lem_228 : ℕ → ℕ := fun W => h_step_hyp_60198 W + ((h_step_hyp_60198 W + f2 W) * h_step_hyp_60198 W + combinatorics_graph_mem_lem_228 W * combinatorics_graph_mem_lem_228 W) + (combinatorics_graph_mem_lem_228 W + 1) * combinatorics_graph_mem_lem_228 W
  have mvpoly_poly_eq_lem_126 : CoreArithmeticNs1418.ArtinGaloisNs394 _ combinatorics_graph_mem_lem_228 := (CoreArithmeticNs1418.ArtinGaloisNs394.const _).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow 3)
  have mvpoly_poly_eq_lem_1986 : CoreArithmeticNs1418.ArtinGaloisNs394 _ f1 := (((mvpoly_poly_eq_lem_126.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul mvpoly_poly_eq_lem_126).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul mvpoly_poly_eq_lem_126)).add (mvpoly_poly_eq_lem_126.pow c₀)
  have polynomial_rings_eq_lem_4406 : CoreArithmeticNs1418.ArtinGaloisNs394 _ f2 := mvpoly_poly_eq_lem_126.add (mvpoly_poly_eq_lem_126.add ((mvpoly_poly_eq_lem_1986.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul mvpoly_poly_eq_lem_126))
  have convexMeasureDef_440 : CoreArithmeticNs1418.ArtinGaloisNs394 _ h_step_hyp_60198 := (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow _).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  have polynomial_rings_eq_lem_3516 : CoreArithmeticNs1418.ArtinGaloisNs394 _ linear_recurrence_eq_lem_228 := (convexMeasureDef_440.add (((convexMeasureDef_440.add polynomial_rings_eq_lem_4406).mul convexMeasureDef_440).add (mvpoly_poly_eq_lem_126.mul mvpoly_poly_eq_lem_126))).add ((mvpoly_poly_eq_lem_126.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul mvpoly_poly_eq_lem_126)
  obtain ⟨c, e₁, hc⟩ := polynomial_rings_eq_lem_3516.ex
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hn₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 0) b₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  clear e₁ polynomial_rings_eq_lem_3516
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O MatrixLinearNs770 B h_subset_hyp_216 hN hκ hx matrix_eq_zero_lem_168 hC hS hO hB card_le_of_mvpoly_poly_lem_20
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (CoreArithmeticNs98 T) L κ x
  rw [← h_subset_hyp_216] at he hu
  set u := ∑ i, (e i : L) * x i with h_step_hyp_13926
  have hi : IsIntegral (CoreArithmeticNs98 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (CoreArithmeticNs98 T) MatrixLinearNs770 := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : deg_ne_lem T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have IsMatrixCardIffPred : u ∈ MatrixLinearNs770 := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have h_step_hyp_47238 : ∀ i, T i ∈ MatrixLinearNs770 := fun i => MatrixLinearNs770.algebraMap_mem ⟨T i, artin_galois_mem_lem_278 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = combinatorics_graph_mem_lem_228 W := ⟨_, rfl⟩
  have abelianHeightsDef_260 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have complexAnalyticDef_128 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have complexAnalyticDef_66 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans abelianHeightsDef_260
  have h_le_hyp_11112 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have polynomial_rings_le_lem_1078 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have mvpoly_poly_ideal_mem_lem_34 : CoreArithmeticNs1650 T u X₂ (2 ^ X) := (CoreArithmeticNs1650.core_arithmetic_prop_lem_8 Finset.univ fun i _ => (((CoreArithmeticNs1650.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((AbelianHeightsNs314.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 le_rfl).pow le_rfl).mul (AbelianHeightsNs314.submoduleDef_184 X₂))).le (by omega))
  obtain ⟨sd, Δ, h_ne_zero_hyp_52, -, ⟨b, artin_galois_le_lem_2234, hb⟩, -⟩ := matrix_linear_eq_lem_10600 _ L T hT u X₂ _ (polynomial_rings_le_lem_1078 X) mvpoly_poly_ideal_mem_lem_34
  rw [hN'] at sd artin_galois_le_lem_2234
  obtain ⟨a, Δ', rfl, h_step_hyp_55418⟩ := (core_arithmetic_ne_zero_lem_70 _ Δ 0 0 0).2.2 h_ne_zero_hyp_52
  obtain ⟨δ, hδ⟩ := combinatorics_graph_eq_lem_444 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using artin_galois_eq_lem_4124 MatrixLinearNs770
  have artinGaloisDef_92 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (CoreArithmeticNs98 T) MatrixLinearNs770 L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (deg_ne_lem T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have injDef_44 : ∀ m, mon m ∈ MatrixLinearNs770 := fun m => mul_mem (prod_mem fun i _ => pow_mem (h_step_hyp_47238 i) _) (pow_mem IsMatrixCardIffPred _)
  have sp : ∀ k ≤ N, CoreArithmeticNs1650 T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (mvpoly_poly_ideal_mem_lem_34.pow k).mono (Nat.mul_le_mul_right _ hk) ((AbelianHeightsNs314.submoduleDef_184 X).pow (by omega)).2
  have matrix_linear_le_lem_2338 : ∀ m, CoreArithmeticNs1650 T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (CoreArithmeticNs1650.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun i _ => ((CoreArithmeticNs1650.polynomialRingsDef_42 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => matrix_det_prod_eq_lem_42 δ ext refl h4 core_arithmetic_eq_lem_23628 hT d0 d1 hN matrix_eq_zero_lem_168 hC hS hO hB g hg
    (Δ' ^ (2 * (MatrixLinearNs596 N t.1).card)) (mul_mem (injDef_44 m) (pow_mem IsMatrixCardIffPred t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (MatrixLinearNs596 N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (MatrixLinearNs596 N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (polynomial_rings_le_lem_1078 _) (polynomial_rings_le_lem_1078 _)) (polynomial_rings_le_lem_1078 (f1 W))
    (((matrix_linear_le_lem_2338 m).mul (sp t.2 (t.2.2.le.trans artinGaloisDef_92))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (MatrixLinearNs596 N t.1).card ≤ X := (card_nat_deg_le_lem_18 N t.1).trans (complexAnalyticDef_128 _ _ _ (by omega) (by omega) (by omega))
      have hq : MatrixLinearNs1270 ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have linear_recurrence_eq_lem_486 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have linear_recurrence_eq_lem_500 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine artin_galois_le_lem_50 (B := 1) (by positivity) ?_ r1 h_le_hyp_11112 (polynomial_rings_le_lem_1078 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (by positivity) (by positivity)
      have s1 := polynomial_rings_eq_lem_3332 _ L T hT δ 0 d0 d1 u X _ (MatrixLinearNs596 N t.1) (by omega) (mvpoly_poly_ideal_mem_lem_34.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (card_iff_lem_46 (e := p.1) (m := p.2)).1 hp
          have := complexAnalyticDef_128 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((artin_galois_le_lem_2234.pow (2 * (MatrixLinearNs596 N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((AbelianHeightsNs314.IsCoreArithmeticEqPred2 X).pow (m := X) (by have := complexAnalyticDef_128 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (AbelianHeightsNs314.submoduleDef_184 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l val_fld_2938 val_fld_4718 val_fld_1424 val_fld_2760 using main
  have hκ' := mvpoly_poly_val_eq_lem (mvpoly_poly_eq_lem_2446 hT.1)
  have val_fld_852 : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have h_card_le_hyp_142 : Fintype.card μ ≤ h_step_hyp_60198 W := by
    rw [val_fld_852, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, surjDef_24⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 sg (mvpoly_poly_eq_lem_2446 hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.matrix_linear_ne_zero_of_matrix_lem_2 (mvpoly_poly_ne_zero_lem_210 matrix_eq_zero_lem_168)))
    (fun t => hκ'.matrix_linear_ne_zero_of_matrix_lem_2 (by rw [map_pow]; exact pow_ne_zero _ (mvpoly_poly_ne_zero_lem_210 h_step_hyp_55418))) val_fld_4718 val_fld_2760
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (val_fld_2938 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (val_fld_1424 m t)).2 s).trans (((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Y := X) (by omega)).mul ((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Y := X) (by omega)).mul
        ((AbelianHeightsNs314.IsCoreArithmeticEqPred2 _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [val_fld_852]; simpa using card_le_of_mvpoly_poly_lem_20)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have h_mem_hyp_878 : Ψ ∈ MatrixLinearNs770 := sum_mem fun m _ => mul_mem (intCast_mem _ _) (injDef_44 m)
  have abelianHeightsDef_568 : abelian_heights_lt_lem_46 T u ∈ MatrixLinearNs770 := by
    rw [abelian_heights_lt_lem_46, deriv_coeff_exists_lem]; exact sum_mem fun i _ => mul_mem (MatrixLinearNs770.algebraMap_mem _) (pow_mem IsMatrixCardIffPred i)
  have h_ne_zero_hyp_626 : Ψ ≠ 0 := fun e => z0 (matrix_linear_eq_lem_4824 hT.1 u D₀ z e)
  have h_eq_hyp_6174 := CoreArithmeticNs1650.core_arithmetic_prop_lem_8 Finset.univ fun m _ => ((CoreArithmeticNs1650.combinatorics_graph_eq_lem_22 (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast surjDef_24 m)).mul (matrix_linear_le_lem_2338 m)
  refine ⟨⟨Ψ * abelian_heights_lt_lem_46 T u, mul_mem h_mem_hyp_878 abelianHeightsDef_568⟩, fun e => mul_ne_zero h_ne_zero_hyp_626 (deriv_separable_ne_zero_lem u) (congrArg Subtype.val e),
    (h_eq_hyp_6174.mul sd).mono (le_of_eq (by ring)) ((((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 h_card_le_hyp_142).mul ((((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 h_card_le_hyp_142).mul (AbelianHeightsNs314.submoduleDef_184 _)).pow h_card_le_hyp_142).mul (AbelianHeightsNs314.submoduleDef_184 _))).mul
      ((AbelianHeightsNs314.IsCoreArithmeticEqPred2 X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := val_prop_of_mvpoly_poly_lem hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.IsSumLtPred δ hT.1 d0 d1
  have wittSubspaceDef_448 : ∀ (g : L ≃ₐ[CoreArithmeticNs98 T] L), ∀ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.polynomial_rings_mem_of_mvpoly_poly_lem_112 (abs_lt_lem_536 (g : L →+* L) (artin_galois_eq_lem_5568 g) ha))
  have matrix_det_eq_lem_252 := prod_le_of_card_sum_lem (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => wittSubspaceDef_448 _ _ mvpoly_poly_ideal_mem_lem_34.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := mul_mem h_eq_hyp_6174.1 (pow_mem mvpoly_poly_ideal_mem_lem_34.1 i)
      obtain ⟨b, hb⟩ := d.linear_recurrence_le_lem hB M ⟨_, mul_mem h_mem_hyp_878 (pow_mem IsMatrixCardIffPred i)⟩ fun σ => hO.polynomial_rings_mem_of_mvpoly_poly_lem_112 (polynomial_rings_mem_lem_36 σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.polynomial_rings_le_lem_78 δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => wittSubspaceDef_448 _ _ m1) hb fun k hk => ?_
      have e1 : polyDef_4 δ (MatrixLinearNs596 N k) (Ψ * u ^ i) = ∑ m, (z m : L) * polyDef_4 δ (MatrixLinearNs596 N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, abs_eq_lem_1016 δ (δ.map_intCast _)]
      have e2 : polyDef_4 δ (MatrixLinearNs596 N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (polyDef_4 δ (MatrixLinearNs596 N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [polynomial_rings_eq_lem_6486 δ _ (artin_galois_eq_lem_8300 δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.nat_deg_exists_lem_2 k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (artin_galois_le_lem_2120 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, sum_eq_lem_1098, hs⟩ := polynomial_rings_eq_of_deriv_lem (K := CoreArithmeticNs98 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at sum_eq_lem_1098
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), sum_eq_lem_1098, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans matrix_det_eq_lem_252
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (wittSubspaceDef_448 _ _ mvpoly_poly_ideal_mem_lem_34.1)) ((O.valuation_le_one_iff _).1 (wittSubspaceDef_448 (g' * g ι) _ mvpoly_poly_ideal_mem_lem_34.1))
end MatrixLinearNs2372.CurveReduction
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open NumberField
theorem combinatorics_graph_ne_zero_lem_510 : IsPrimeExistsPred194 := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y CoreArithmeticNs1070 WittSubspaceNs1126 MatrixLinearNs996 hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : CoreArithmeticNs1070.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd MatrixLinearNs996 (Nat.prod_primeFactors_dvd CoreArithmeticNs1070)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ CoreArithmeticNs1070.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) MatrixLinearNs996.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have matrix_linear_eq_lem_12938 : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have combinatoricsGraphDef_634 : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans matrix_linear_eq_lem_12938)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have combinatoricsGraphDef_290 := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul matrix_linear_eq_lem_12938 combinatoricsGraphDef_634)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at combinatoricsGraphDef_290
  have polynomial_rings_prop_lem_1164 : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left WittSubspaceNs1126 5)
  nlinarith
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.I
open MvPolynomial
open MatrixLinearNs2372.CurveReduction
theorem combinatorics_graph_eq_lem_3470 (p1 : CurveReduction.PolynomialRingsNs244) (st : CurveReduction.PolynomialRingsStruct424) : IsMvpolyPolyExistsPred238 := fun m R₀ hR _ => ⟨5, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX IsConvexMeasureExistsPred82 f hf e => by
  have a1 := artin_galois_mem_lem_56 h
  have v : ∀ φ : mvpolyPolyDef_588 T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [artin_galois_mem_lem_24 φ (pow_mem (natCast_mem _ N) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ a1 f), artin_galois_eq_zero_lem_8 φ (natCast_mem _ N),
      mvpoly_poly_mem_lem_304 φ a1]
    simp
  have linear_recurrence_eq_lem_486 := Nat.mul_le_mul_right Y hX
  have linear_recurrence_eq_lem_500 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ IsConvexMeasureExistsPred82)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (convex_measure_le_lem_1108 h (mul_mem (pow_mem (natCast_mem _ N) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_500
    (by rw [v, funext h.mvpoly_poly_eq_lem_994, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_le_lem_1214 h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem combinatorics_graph_eq_lem_6300 (r : IsMvpolyPolyExistsPred238) : IsPolynomialRingsExistsPred376 := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 1) b₁)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h core_arithmetic_le_lem_5742 IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ IsConvexMeasureExistsPred82⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, MatrixLinearNs1270 f D B → MatrixLinearNs1270 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_val_hyp_172 _ (((p.mono d le_rfl).core_arithmetic_prop_lem_12 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := MatrixLinearNs1270.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (card_prod_mem_lem_46 T I.u)) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (card_prod_mem_lem_46 T I.u')) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).core_arithmetic_prop_lem_12 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).core_arithmetic_prop_lem_12 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, h1, h2, h3, h4, q⟩
    refine ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (MatrixLinearNs1270.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := matrix_linear_ne_zero_lem_334 c
      have := matrix_linear_ne_zero_lem_334 c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end MatrixLinearNs2372.ComplexAnalyticNs108.I
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
open MatrixLinearNs2372.CurveReduction MvPolynomial Filter Topology
theorem combinatorics_graph_eq_lem_6124 (core_arithmetic_ne_zero_lem_70 : CurveReduction.MatrixLinearNs1854) (h3 : CurveReduction.MatrixLinearNs1458) (matrix_linear_eq_lem_10600 : CurveReduction.IsMatrixLinearEqPred1560) : IsMvpolyPolyCardExistsPred38 := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hq₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have prodDef_92 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, mvpolyPolyDef_146 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have submoduleMatrixSubmoduleDef : ∀ k, (N k * T 0 ^ e k : L) ∈ CoreArithmeticNs98 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (artin_galois_mem_lem_278 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, CurveReduction.deg_ne_lem T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold CurveReduction.deg_ne_lem
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := CoreArithmeticNs98 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (CoreArithmeticNs98 T) {b k}).algebraMap_mem ⟨_, submoduleMatrixSubmoduleDef k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd combinatorics_graph_eq_lem_5482 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ h_ne_zero_hyp_52 h_step_hyp_39518 h_step_hyp_27720 h_step_hyp_46342 using fun k => (matrix_linear_eq_lem_10600 _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_step_hyp_43616, matrix_eq_zero_lem_168⟩ := (core_arithmetic_ne_zero_lem_70 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => h_ne_zero_hyp_52 k)
  have ConvexMeasureNs1902 : J ≠ 0 := fun h => matrix_eq_zero_lem_168 (h ▸ dvd_zero _)
  have h_dvd_hyp_58 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_step_hyp_43616 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have matrix_linear_eq_lem_13958 : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, mvpolyPolyInjDef_2 n (s k) ∣ mvpolyPolyInjDef_2 n (X 0) ^ e k := fun k => by
    have : IsUnit (mvpolyPolyInjDef_2 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ k i, i ≤ Y + 1 → mvpolyPolyInjDef_2 n (s k) ^ i * mvpolyPolyInjDef_2 n (Δ k) ∣ mvpolyPolyInjDef_2 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_dvd_hyp_58 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := matrix_linear_eq_lem_13958 k
    omega
  have fs : ∀ k, mvpolyPolyInjDef_2 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (inj_eq_lem_238 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let mvpolyPolyDef_1070 : MvPolynomial (Fin (n + 1)) ℤ →+* mvpolyPolyDef_588 T := (mvpolyPolyDef_146 T).codRestrict _ (artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T))
  have ev : ∀ k (x : mvpolyPolyDef_588 T), ((((p k).map mvpolyPolyDef_1070).eval x : mvpolyPolyDef_588 T) : L) = Polynomial.aeval (x : L) (minpoly (CoreArithmeticNs98 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map mvpolyPolyDef_1070)).eval x : mvpolyPolyDef_588 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (CoreArithmeticNs98 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← combinatorics_graph_eq_lem_5482,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ mvpolyPolyDef_1070 (mvpolyPolyDef_588 T).subtype x, Polynomial.hom_eval₂ _ mvpolyPolyDef_1070 (mvpolyPolyDef_588 T).subtype x⟩
  have IsMvpolyPolyCoeffNeZeroPred : ∀ k, ((p k).map mvpolyPolyDef_1070).eval ⟨u k, (h k).2.1.artin_galois_le_lem_2152⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X),
    mvpolyPolyInjDef_2 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (inj_eq_lem_238 n)).2 (mul_ne_zero (X_ne_zero _) ConvexMeasureNs1902)),
    fun k => ?_, fun k => ?_⟩, matrix_eq_zero_lem_168, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (matrix_linear_mem_of_mvpoly_poly_lem_134 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := h_step_hyp_46342 k (p k) (combinatorics_graph_eq_lem_5482 k)
    obtain ⟨c, hc⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 k 1 (by omega)
    have := congrArg (fun r => (r.map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * (A.map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have mvpoly_poly_eq_lem_1986 : ∀ k, MatrixLinearNs1270 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : CurveReduction.deg_ne_lem T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_step_hyp_39518 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have polynomial_rings_eq_lem_4406 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (core_arithmetic_ne_zero_lem_70 _ J _ _ 0).2.1 a₀ (h_step_hyp_43616 ▸ (card_prod_mem_lem_46 Finset.univ mvpoly_poly_eq_lem_1986).mono polynomial_rings_eq_lem_4406 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two polynomial_rings_eq_lem_4406
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp mvpolyPolyDef_1070 = mvpolyPolyDef_146 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [artin_galois_iff_of_mvpoly_poly_lem_54, aeval_X, artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_198 T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (IsMvpolyPolyCoeffNeZeroPred k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← artin_galois_eq_lem_2930 φ (h k).2.1.artin_galois_le_lem_2152, ← hy, map_zero] at e2
    have matrix_linear_eq_lem_9940 : eval (mvpolyPolyDef_574 fun i => val φ (T i)) (mvpolyPolyInjDef_2 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (artin_galois_eq_lem_6452 _) _).trans (prodDef_92 _ k)
    simp only [MatrixLinearNs1428.zmodDef_250, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, artin_galois_eq_lem_6452, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, matrix_linear_eq_lem_9940]
    rwa [Polynomial.eval_map]
  · have cont_mem_lem_4 : g (u k) ∈ mvpolyPolyDef_588 T := abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) (h k).2.1.artin_galois_le_lem_2152
    have det_eq_lem_344 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, artin_galois_eq_lem_5568]; ring
    have matrixLinearDef_936 : g (u k) - u k ≠ 0 := by
      rw [det_eq_lem_344, ← prodDef_92]; exact mul_ne_zero (sub_ne_zero.2 hg) ((mvpoly_poly_val_eq_lem hT.1).matrix_linear_ne_zero_of_matrix_lem_2 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map mvpolyPolyDef_1070).binomExpansion ⟨u k, (h k).2.1.artin_galois_le_lem_2152⟩ (⟨_, cont_mem_lem_4⟩ - ⟨u k, (h k).2.1.artin_galois_le_lem_2152⟩)
    rw [add_sub_cancel, IsMvpolyPolyCoeffNeZeroPred] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have polynomial_rings_prop_lem_664 : CurveReduction.abelian_heights_lt_lem_46 T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ matrixLinearDef_936 (by unfold CurveReduction.abelian_heights_lt_lem_46; linear_combination -hc')
    obtain ⟨b', hb', artin_galois_le_lem_2990⟩ := h_step_hyp_27720 k
    obtain ⟨r, hr⟩ := h_dvd_hyp_58 k
    have matrix_linear_eq_lem_662 := congrArg (mvpolyPolyDef_146 T) hr
    simp only [map_mul, map_pow, artin_galois_iff_of_mvpoly_poly_lem_54, aeval_X] at matrix_linear_eq_lem_662
    refine ⟨-(mvpolyPolyDef_146 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T) _) c.2) hb'.artin_galois_le_lem_2152),
      a₀ + 1, ?_⟩
    rw [polynomial_rings_prop_lem_664, det_eq_lem_344] at artin_galois_le_lem_2990
    simp only [map_mul, map_pow, prodDef_92]
    simp only [artin_galois_iff_of_mvpoly_poly_lem_54, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * artin_galois_le_lem_2990 - (T 0 * aeval T J ^ a₀) * matrix_linear_eq_lem_662
end MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.I
open Filter Topology Matrix MvPolynomial
open MatrixLinearNs2372.MatrixLinearNs1428 MatrixLinearNs2372.CurveReduction
variable {g M : ℕ}
theorem combinatorics_graph_prop_lem_432 (sqrtNormIntegralDef : ArtinGaloisNs94) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (matrix_deriv_coeff_eq_lem : MatrixLinearNs1428.IsInjExistsPred34) (c2 : MatrixLinearNs1428.MatrixStruct112) (log_sum_prod_exists_lem : MatrixLinearNs1428.CoreArithmeticNs180) (p1 : CurveReduction.PolynomialRingsNs244)
    (coreArithmeticDef_1672 : CurveReduction.IsMatrixExistsPred210) (d1 : IsComplexAnalyticExistsPred70) (d2 : IsComplexAnalyticExistsPred12) (pr : IsMvpolyPolyAbsExistsPred10) (re : IsMvpolyPolyExistsPred238) (mvpoly_poly_exists_lem_76 : IsMvpolyPolyCardExistsPred38) (op : PolynomialRingsStruct452) : IsPolynomialRingsExistsPred26 :=
    fun g M m n lv R₀ hR h_lt_hyp_1648 hm₀ hn₀ => by
  classical
  choose 𝓔 PolynomialRingsNs1206 CoreArithmeticNs3744 E2 using h_lt_hyp_1648.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨matrixDef_284, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := mvpoly_poly_exists_lem_76 n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, MatrixLinearNs1270 (MvPolynomial.X (none : Option (MatrixLinearNs1568 g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, MatrixLinearNs1270 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨CoreArithmeticNs1418.mvpoly_poly_norm_le_lem_4 _ (by omega), fun c₀ f hf =>
        CoreArithmeticNs1418.polynomial_rings_eq_lem_1320 (PolynomialRingsNs1206 c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * matrixDef_284), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hn₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hm₀)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 h_lt_hyp_1648.1.le.1)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 (le_refl R₀))
    have polynomial_rings_exists_lem_690 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 1) b₁)
    have core_arithmetic_le_lem_4402 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 1) b₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible exact polynomial_rings_exists_lem_690 _
      | with_reducible exact core_arithmetic_le_lem_4402 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D IsConvexMeasureExistsPred82 => ?_⟩
  have core_arithmetic_le_lem_5742 := D.two
  have mvpolyPolyDef_182 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * matrixDef_284) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := artin_galois_mem_lem_56 D.mod
  have SchemesCurvesNs582 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have core_arithmetic_eq_lem_4396 : ∀ j, cond j τ' τ ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (cond j τ' τ) c₀ ≠ 0 ∧
      artin_galois_eq_lem_56 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_eq_hyp_3936 := D.loc.2.2.2.2.1
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self core_arithmetic_le_lem_5742).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : MatrixLinearNs1568 g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (core_arithmetic_le_lem_5742.trans xl) xl
    (pow_mul X _ matrixDef_284 ▸ (mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82) _ (artin_galois_prop_of_mvpoly_poly_lem_46 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le core_arithmetic_le_lem_5742 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      convex_measure_le_lem_1108 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have wittSubspaceDef_1026 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_le_hyp_9824 := fun Y (h : X ^ (c + 1) ≤ Y) => ((MatrixLinearNs1270.X 0).mul core_arithmetic_exists_lem_182).mono (wittSubspaceDef_1026.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := matrix_linear_eq_of_mvpoly_poly_lem coreArithmeticDef_1672 op D.mod (Q := Q) (fun φ i => polynomial_rings_eq_lem_2634 φ i _ (by
    simp [artin_galois_mem_lem_24 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) SchemesCurvesNs582 (sub_eq_zero.1 (by
      simpa using R I.u _ core_arithmetic_le_lem_1694 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_eq_hyp_3936, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, h_eq_hyp_3670, h_eq_hyp_7284⟩ := nz D.ty a1
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := log_sum_prod_exists_lem g M 𝒯 lv c₀ T₀ ((hT _).2 h_eq_hyp_3670)
  have n0 : ∀ p ∈ PolynomialRingsNs1702 T ξ, eval p.1 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, mvpoly_poly_eq_lem_1306, map_mul, aeval_X, e, artin_galois_mem_lem_24 φ (a1 _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ a1 G)] at h
    exact h2 _ ▸ h_eq_hyp_7284 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have IsNormLePred22 := fun j => b.SchemesCurvesNs32 c0 matrix_deriv_coeff_eq_lem h_step_hyp_16924 U (Γ := ArtinGaloisNs678 g M) (u1 ▸ inf_le_left) (by
    rw [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]; exact fun _ h _ h' => artin_galois_exists_lem_906 sqrtNormIntegralDef a2 core_arithmetic_eq_lem_9840 lv h h') matrix_linear_ne_zero_lem_334
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have matrix_linear_eq_lem_6810 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => matrix_linear_eq_lem_6810 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => matrix_linear_eq_lem_6810 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← CoreArithmeticNs3744 c₀ _ (core_arithmetic_eq_lem_4396 j).1 (core_arithmetic_eq_lem_4396 j).2.1 f hf, (core_arithmetic_eq_lem_4396 j).2.2, ← h_eq_hyp_3936]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [mvpoly_poly_mem_lem_304 φ a1, ← funext h2, artin_galois_eq_zero_lem_6, aeval_rename] at this
        rw [← this, ← h_eq_hyp_3936, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, h_eq_hyp_3670, n0 p hp.2 h j⟩
      rw [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]
      exact ⟨_, prod_mem_of_card_lem_18 core_arithmetic_eq_lem_9840 h_eq_hyp_3670.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84] at IsNormLePred22
  have p0 : (mvpolyPolyDef_574 fun i => val ev (T i), S) ∈ PolynomialRingsNs1702 T ξ := ⟨ev, rfl, fun i => (D.mod.mvpoly_poly_eq_lem_994 i).symm⟩
  have p1' : eval (mvpolyPolyDef_574 fun i => val ev (T i)) (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 := fun h => witt_subspace_eq_lem_336 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_le_hyp_9824 Z ((mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82)) ((mvpoly_poly_eq_lem_1306 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := core_arithmetic_exists_of_log_surj_lem sqrtNormIntegralDef a2 core_arithmetic_eq_lem_9840 h_step_hyp_16924 c0 c2 d1 d2 pr lv witt_subspace_eq_lem_336 (size p1 (artin_galois_prop_of_mvpoly_poly_lem_46 (h_le_hyp_9824 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le) (mvpolyPolyDef_182 (Nat.le_add_right _ _))))
    ((p1 _ J _ _ core_arithmetic_exists_lem_182).1.trans (mvpolyPolyDef_182 (by omega))) matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 (mvpolyPolyDef_182 (by rw [Fintype.card_fin]; omega)) core_arithmetic_eq_lem_8902 b
    (fun p hp => ⟨hp.1.trans h_eq_hyp_3936, hp.2⟩) IsNormLePred22 (v₀ := fun j => mvpolyPolySuppDef_10 (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, prod_mem_of_card_lem_18 core_arithmetic_eq_lem_9840 h_eq_hyp_3670.1 (core_arithmetic_eq_lem_4396 j).1 (core_arithmetic_eq_lem_4396 j).2.1 (core_arithmetic_eq_lem_4396 j).2.2 (n0 _ p0 p1' j)⟩
  have cont_sum_eq_lem_2 := ((d2 g).2.2.2 fun j => mvpolyPolySuppDef_10 (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (cont_sum_eq_lem_2 false)).trans ((core_arithmetic_eq_lem_9840 g).1 τ D.loc.1),
    (congrArg sym (cont_sum_eq_lem_2 true)).trans ((core_arithmetic_eq_lem_9840 g).1 τ' D.loc.2.1), rfl⟩
end MatrixLinearNs2372.ComplexAnalyticNs108.I
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36 IsAbsExistsPred380)
open MatrixLinearNs2372.CurveReduction (IC polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)
variable {g M m n : ℕ}
theorem combinatorics_graph_le_lem_1752 (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have mvpoly_poly_eq_lem_1986 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have polynomial_rings_eq_lem_4406 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have polynomial_rings_eq_lem_3516 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have polynomial_rings_exists_lem_690 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (CoreArithmeticNs4000.convex_measure_eq_lem_7308 (by positivity) mvpoly_poly_eq_lem_1986 m)
  have core_arithmetic_le_lem_4402 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW mvpoly_poly_eq_lem_1986 (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (by positivity) polynomial_rings_eq_lem_3516 (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW h3 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406))
  have val_fld_2500 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.convex_measure_eq_lem_7308 (by positivity) (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402) polynomial_rings_eq_lem_3516) c) (Nat.le_add_right _ _),
    CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (by positivity) (hk.trans (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW k))
      (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (by positivity) (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW polynomial_rings_exists_lem_690 val_fld_2500) core_arithmetic_le_lem_4402) val_fld_2500)) (Nat.le_add_left _ _)⟩
theorem combinatorics_graph_eq_lem_5360 (sqrtNormIntegralDef : ArtinGaloisNs94) (p1 : CurveReduction.PolynomialRingsNs244) (h3 : CurveReduction.MatrixLinearNs1458) (artin_galois_eq_lem_10278 : MatrixLinearNs1854.ArtinGaloisNs678) (artin_galois_eq_lem_1364 : CoreArithmeticNs1418.IsFinrankAbsLePred4) : IsMvpolyPolyExistsPred232 := by
  rintro g M m n - R₀ hR ⟨tac_step_4, norm_le_lem_740, -⟩ hm₀ -
  have hM := tac_step_4.nat_deg_exists_lem_2
  have hC := artin_galois_eq_lem_1364 g M R₀ tac_step_4
  obtain ⟨e, e₁, he⟩ := combinatorics_graph_le_lem_1752 m R₀ (CoreArithmeticNs1418.E 4 R₀)
  refine ⟨e, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 4 hm₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 4 (le_refl R₀))
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) (le_refl (CoreArithmeticNs1418.E 4 R₀)))
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ CoreArithmeticNs2062 hX hY ConvexMeasureNs1758 W hW p hp ⟨q, a, q0, witt_subspace_eq_lem_336, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := ConvexMeasureNs1758.matrix_linear_nonempty_lem_12 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, mvpoly_poly_le_lem_312]
  have core_arithmetic_eq_lem_15176 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ N) (witt_subspace_mem_lem_138 CoreArithmeticNs2062.pos (CoreArithmeticNs2062.hs i).1), CurveReduction.sum_mem_lem, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h3 _ L T CoreArithmeticNs2062.basis _ (CoreArithmeticNs2062.hs i).1
      have polynomial_rings_le_lem_1056 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 φ (CoreArithmeticNs2062.hs i).artin_galois_le_lem_2152 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, core_arithmetic_eq_lem_15176] at polynomial_rings_le_lem_1056
      have := CoreArithmeticNs4000.nat_deg_le_of_mvpoly_poly_lem_30 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (polynomial_rings_le_lem_1128 _ _ (one_le_pow₀ one_le_two) (CoreArithmeticNs2062.hs i) k)).1) _ polynomial_rings_le_lem_1056
      exact ⟨this.1, this.2.trans (a2 ▸ convex_measure_le_lem_1108 CoreArithmeticNs2062 i)⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := CoreArithmeticNs4000.discr_finrank_log_eventually_lem _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast CoreArithmeticNs2062.pos.ne')
  have linear_recurrence_eq_lem_844 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (linear_recurrence_eq_lem_320 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have core_arithmetic_prop_lem_2620 : MatrixLinearNs1854.ArtinGaloisNs846 M k (lin_indep_iff_of_mvpoly_poly_lem p.2) := ⟨hτ, linear_recurrence_eq_lem_486, hz ▸ linear_recurrence_eq_lem_844 _, fun c₁ c => by
    have := div_mem (linear_recurrence_eq_lem_844 (I.u c)) (linear_recurrence_eq_lem_844 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, artin_galois_eq_lem_56, artin_galois_eq_lem_56, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : MatrixLinearNs1854.PolynomialRingsNs56 M k (lin_indep_iff_of_mvpoly_poly_lem p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (lin_indep_iff_of_mvpoly_poly_lem p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← artin_galois_eq_lem_56, ← (hr c).1, mul_assoc]
    refine ⟨linear_recurrence_eq_lem_320 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have schemesCurvesDef_666 : ∀ x ∈ mvpolyPolyDef_588 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [CurveReduction.artin_galois_eq_lem_2930 _ hx, CurveReduction.artin_galois_eq_lem_2930 _ hx]; rfl
    have mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs2062.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [schemesCurvesDef_666 _ (CurveReduction.artin_galois_mem_lem_198 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [schemesCurvesDef_666 _ (CoreArithmeticNs2062.hs _).artin_galois_le_lem_2152, core_arithmetic_eq_lem_15176] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (mvpoly_poly_eq_lem_1986.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := he X Y _ W hX hY hW (by simpa using linear_recurrence_eq_lem_500)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := norm_le_lem_740 _ k _ core_arithmetic_prop_lem_2620 ho
  obtain ⟨γ, hγ⟩ := tac_step_4.red.1 _ hτ
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (artin_galois_eq_lem_10278 g γ _).2 M _ _ k tac_step_4.base hM core_arithmetic_prop_lem_2620
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [IsAbsExistsPred380, show sym (complexAnalyticDef_36 γ (complexAnalyticDef_116 false p.2.1)) = _ from matrix_eq_lem_2478 (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).1.1]
  exact ((hC _ k _ (tac_step_4.red.2.1 _ hγ) core_arithmetic_le_lem_4728 (core_arithmetic_le_lem_2850 _ ho) i j).trans polynomial_rings_not_lem_24).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end MatrixLinearNs2372.ComplexAnalyticNs108.R
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36 IsAbsExistsPred380)
open MatrixLinearNs2372.CurveReduction (IC polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)
variable {g M m n : ℕ}
theorem combinatorics_graph_le_lem_3008 (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := CoreArithmeticNs4000.convex_measure_eq_lem_7308 (by positivity) (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (Nat.cast_nonneg l) (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW (m + 1)) (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem combinatorics_graph_eq_lem_6218 (H : IsCoreArithmeticLtPred76) : IsPolynomialRingsExistsPred498 := by
  intro g M m n h_norm_lt_hyp_22 hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := combinatorics_graph_le_lem_3008 g m
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hm₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G CoreArithmeticNs2062 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h_norm_lt_hyp_22
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := artin_galois_eq_lem_7138 H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := artin_galois_eq_lem_7138 H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := artin_galois_prop_lem_2044 hM h4 hl (CoreArithmeticInjNs.matrix_linear_eq_lem_6698 s1 N) fun b c hc => by rw [s2 b c hc]; exact CoreArithmeticNs2062.hs _
  obtain ⟨-, p'⟩ := artin_galois_prop_lem_2044 hM h4 hl (CoreArithmeticInjNs.matrix_linear_eq_lem_6698 t1 N) fun b c hc => by rw [t2 b c hc]; exact CoreArithmeticNs2062.hs _
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hc X l hX
  have convexMeasureDef_106 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two polynomial_rings_not_lem_24
  let x : (Fin m ⊕ Unit) ⊕ ((artinGaloisDef_1040 g → Fin (4 * l)) ⊕ (artinGaloisDef_1040 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a CoreArithmeticNs2062.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_mem_lem_952 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, polynomial_rings_eq_lem_3516⟩ := artin_galois_mem_lem_952 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ CoreArithmeticNs2062.pos (hx (.inl (.inl i))), mvpoly_poly_eq_lem_1986 k, polynomial_rings_eq_lem_4406 a, polynomial_rings_eq_lem_3516 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (CoreArithmeticNs2062.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) convexMeasureDef_106
    · exact (p' _).mono (by omega) convexMeasureDef_106
end MatrixLinearNs2372.ComplexAnalyticNs108.R
end

section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.CurveReduction (CoreArithmeticNs98)
theorem card_eq_lem_412 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (aut : F.IsArtinGaloisExistsPred448) (t0 : IsSumLePred106) : IsArtinGaloisExistsPred248 := by
  intro g M m n lv R₀ hR h_lt_hyp_1648 _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + (8 * M ^ 2 + 7 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)))), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 h_lt_hyp_1648.1.core_arithmetic_le_lem_1050)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 h_lt_hyp_1648.1.le.1)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G mvpolyPolyDef_182 PolynomialRingsNs1210 convexMeasureDef_642 ⟨⟨s1, s2, n1, polynomial_rings_not_lem_24, complexAnalyticDef_58, norm_sum_le_lem_4⟩, IsMvpolyPolyCoeffNeZeroPred, IsMatrixSumEqPred2⟩
  have contDef_4 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨contDef_4.ne'⟩
  have pr := artin_galois_eq_lem_9808 contDef_4
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := mvpolyPolyDef_182.basis.isAlgebraic_field
  have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have artinGaloisDef_1328 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, artin_galois_eq_lem_6108, artin_galois_eq_lem_6108, zpow_natCast, e])⟩)
  have f2 : ∀ (U : ArtinGaloisFramesNs g → L) τ, (∀ a, G.j (U a) = subsetEqualIndicator l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    CoreArithmeticInjNs.matrix_linear_finite_lem_12 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact artin_galois_eq_lem_6212 t0 convexMeasureDef_642 _ _ fun i => ⟨b i, by simp⟩)
  have linear_recurrence_eq_lem_228 := ((f1.union (f2 _ _ fun a => (IsMatrixSumEqPred2 a).1)).union (f2 _ _ fun a => (IsMatrixSumEqPred2 a).2)).to_subtype
  let E := IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (CoreArithmeticNs98 T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPosition.K, ← Set.union_assoc, ← Set.union_assoc]
  have IsConvexMeasureEqPred148 : FiniteDimensional (CoreArithmeticNs98 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have abelianHeightsDef_568 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := mvpoly_poly_finrank_exists_lem (D := Fin (32 * l ^ 2) × PolynomialRingsNs280 g M l × PolynomialRingsNs280 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = absDef_436 c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = absDef_436 c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := artin_galois_eq_lem_6674 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := artin_galois_eq_lem_5278 artin_galois_eq_lem_6502 t0 lv convexMeasureDef_642 s1 n1 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := artin_galois_eq_lem_5278 artin_galois_eq_lem_6502 t0 lv convexMeasureDef_642 s2 polynomial_rings_not_lem_24 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, IsMvpolyPolyCoeffNeZeroPred, artin_galois_eq_lem_6108, map_zpow₀, e],
        fun a h => by rw [hs, (IsMatrixSumEqPred2 a).1, hd], fun a h => by rw [hs, (IsMatrixSumEqPred2 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (CoreArithmeticNs98 T) E K, (Module.finrank_mul_finrank (CoreArithmeticNs98 T) E K).ge.trans ?_⟩
  have mvpoly_poly_eq_lem_1986 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have polynomial_rings_eq_lem_4406 : Fintype.card (PolynomialRingsNs280 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left mvpoly_poly_eq_lem_1986 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (mvpolyPolyDef_182.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul mvpoly_poly_eq_lem_1986 (Nat.mul_le_mul polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406)))
end MatrixLinearNs2372.CoreArithmeticNs1376
end
