module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart4
public import Proofs.CoreArithmetic.CurveReductionCoeffMem72
public import Proofs.CoreArithmetic.CurveReductionAbsLt340

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs2982

variable {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type} (V : ArtinGaloisNs2982 s d Ω)

theorem artin_galois_exists_lem_816 (o : Ω) : (V.X o).CoreArithmeticNs10 (V.J o) (V.e o) := (V.admissible o).toCoreArithmeticNs10

theorem MvpolyPolyMvpolyStruct20 : ∃ G : s.σ.Γ → V.PolynomialRingsNs28[X][Y], (∀ c, (G c).Monic ∧ ArtinGaloisNs2758 s.σ.coreArithmeticDef_362 (G c)) ∧
    ∀ c o, (G c).map (mapRingHom (V.value_2 o)) = (V.C o).G c := by
  choose G hG using fun c => matrix_linear_eq_lem_13686 (X := V.X) (J := V.J) (e := V.e) (la := V.measurableDef_6 c)
    s.σ.two_le V.artin_galois_exists_lem_816 (fun o => ⟨_, (V.C o).schemes_curves_mem_lem_198 c⟩)
  exact ⟨G, fun c => ⟨(hG c).1, (hG c).2.1⟩,
    fun c o => ((hG c).2.2 o).artin_galois_eq_lem_3658.convex_measure_mem_lem_14 ((V.C o).schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658⟩

theorem core_arithmetic_lt_of_matrix_lem : ∃ t : ∀ o, (V.X o).F, (∀ o, t o ≠ 0) ∧ ∀ c j,
    MatrixLinearNs230 V.X V.J V.e (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) 4 fun o => t o • artinGaloisDef_1340 (V.e o) (V.measurableDef_6 c) j := by
  obtain ⟨t, ht, hb⟩ := matrix_linear_ne_zero_lem_624 (la := V.measurableDef_6 (s.σ.base 0)) (la' := V.measurableDef_6 (s.σ.base 1))
    s.σ.two_le V.artin_galois_exists_lem_816
    (fun o => ⟨_, _, (V.C o).schemes_curves_mem_lem_198 _, (V.C o).schemes_curves_mem_lem_198 _, (V.C o).covers⟩)
  refine ⟨t, ht, fun c j => ⟨fun o => ?_, ?_⟩⟩
  · refine Submodule.smul_mem _ _ ?_
    simp only [artinGaloisDef_1340, submoduleSumDef]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ ((V.artin_galois_exists_lem_816 o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have e : (fun o => t o • artinGaloisDef_1340 (V.e o) (V.measurableDef_6 c) j /
        matrixLinearDef_196 (V.X o).F (V.X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (V.e o) (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236))) ^ 4) =
        ∑ a, ((V.measurableDef_6 c j a : ℕ) : ∀ o, (V.X o).K) * fun o => t o • V.e o a /
          matrixLinearDef_196 (V.X o).F (V.X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (V.e o) (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236))) ^ 4 := by
      funext o
      simp only [artinGaloisDef_1340, submoduleSumDef, Finset.smul_sum, Finset.sum_div, Finset.sum_apply, Pi.mul_apply,
        Pi.natCast_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_smul_comm, mul_div_assoc]
    rw [e]
    exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hb a).bounded

theorem artin_galois_prop_lem_698 {G : s.σ.Γ → V.PolynomialRingsNs28[X][Y]} (hG : ∀ c o, (G c).map (mapRingHom (V.value_2 o)) = (V.C o).G c)
    {k : ℕ} (hk : 0 < k) {w : ∀ o, (V.X o).K} (hw : MatrixLinearNs230 V.X V.J V.e (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) k w) :
    ∃ N : V.PolynomialRingsNs28[X][Y], ArtinGaloisNs2758 (k * s.σ.coreArithmeticDef_362 ^ 2) N ∧ ∀ o,
      (V.X o).DerivInjStruct2 ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) ((V.C o).artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236) ((V.C o).G s.σ.polynomial_rings_eq_lem_6236)
        k (w o) (N.map (mapRingHom (V.value_2 o))) := by
  obtain ⟨N, -, hN, hN'⟩ := hw.mvpoly_poly_exists_of_coeff_lem s.σ.two_le V.artin_galois_exists_lem_816 (fun o => ⟨_, (V.C o).schemes_curves_mem_lem_198 _⟩)
    (G' := G s.σ.polynomial_rings_eq_lem_6236) (fun o => by rw [hG]; exact (V.C o).schemes_curves_mem_lem_198 _) hk
  refine ⟨N, hN, fun o => ?_⟩
  have := hN' o
  rwa [hG] at this

theorem artin_galois_eq_lem_9494 {π : V.PolynomialRingsNs28[X]} (hπ : ∀ o, π.map (V.value_2 o) = (V.C o).π) {a : Fin s.β.r → V.PolynomialRingsNs28}
    (ha : ∀ o i, V.value_2 o (a i) = (V.C o).a i) :
    CoreArithmeticNs2576.IsInjNePred (fun o => (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122).comp (V.value_2 o))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236)) π a := by
  intro o
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval (algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
      (π.map ((algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122).comp (V.value_2 o))) =
      algebraMap (V.X o).K (V.X o).L (aeval ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) (V.C o).π) := by
    rw [← Polynomial.map_map, hπ, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hai : ∀ i, ((algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122).comp (V.value_2 o)) (a i) =
      algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122 ((V.C o).a i) := fun i => by rw [RingHom.comp_apply, ha]
  refine ⟨fun i j hij => (V.C o).injective ((algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122).injective (by
    simpa only [hai] using hij)), fun P hP coeff_ne_zero_of_val_lem => ?_⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at coeff_ne_zero_of_val_lem ⊢
  exact (V.C o).branch _ rfl P hP fun i => by rw [← hai]; exact coeff_ne_zero_of_val_lem i

theorem poly_deriv_exists_lem_2 (b : CoreArithmeticNs1012 s V.PolynomialRingsNs28)
    (hG : ∀ c o, (b.mvpolyPolyDef_636 c).map (mapRingHom (V.value_2 o)) = (V.C o).G c)
    (hπ : ∀ o, (CoreArithmeticNs2576.coeffSumDef_10 b.branch).map (V.value_2 o) = (V.C o).π)
    (h_step_hyp_47926 : CoreArithmeticNs2576.MatrixLinearNs118 b.branch b.core) (η : s.CoreArithmeticStruct60) :
    ∃ (U : V.PolynomialRingsNs28[X][Y]) (D : V.PolynomialRingsNs28[X]), (∀ o, D.map (V.value_2 o) ≠ 0) ∧ b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η) ∣
      U * (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * Polynomial.C (derivative (b.coreArithmeticDef_1302 η))) -
        Polynomial.C (D.comp (b.mvpolyPolyDef_630 η)) := by
  have hρ : b.finrankExpDef η * b.coreArithmeticDef_2306 η = 1 := by
    rcases η with c | v
    · simp [CoreArithmeticNs1012.finrankExpDef, CoreArithmeticNs1012.coreArithmeticDef_2306]
    · exact h_step_hyp_47926.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.coreArithmeticDef_362 := lt_of_lt_of_le (by norm_num) s.σ.polynomial_rings_le_lem_472
  refine PolynomialRingsNs822.core_arithmetic_exists_lem_730 (x := fun o => (V.C o).artinGaloisDef_1550 (s.coreArithmeticDef_2152 η))
    (y := fun o => (V.C o).artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) hn (s.abs_lt_lem_340 η) (b.abs_eq_lem_1458 _)
    (fun o => by rw [hG]; exact ((V.C o).schemes_curves_mem_lem_198 _).artin_galois_eq_lem_3658) (b.abs_exists_lem_352 η) hρ _ fun o => ?_
  have hP := ((V.C o).schemes_curves_mem_lem_198 (s.coreArithmeticDef_2152 η)).matrix_linear_ne_zero_lem_18.2.1
  rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hG, map_mul, map_pow, Polynomial.map_C,
    aevalAeval_C]
  refine mul_ne_zero (pow_ne_zero _ hP) ?_
  rcases η with c | v
  · simp [CoreArithmeticNs1012.coreArithmeticDef_1302]
  · have h_eq_hyp_1562 : (b.coreArithmeticDef_1302 (.inr v)).map (V.value_2 o) = (V.C o).π := hπ o
    rw [coe_mapRingHom, ← derivative_map, h_eq_hyp_1562]
    intro h0
    have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
      (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
    have hD : derivative (V.C o).π = 0 :=
      transcendental_iff.1 ((V.C o).artin_galois_eq_lem_5852 s.σ.polynomial_rings_eq_lem_6236) _ h0
    have := derivative_eq_zero.1 hD
    have := s.β.d_pos
    omega

end ArtinGaloisNs2982

end Arithmetic2.CurveReduction
