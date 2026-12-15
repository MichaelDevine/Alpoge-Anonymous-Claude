import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankProdLe
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRings1450

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights Module MvPolynomial IntermediateField

open private IdealPrimeStruct24 from Proofs.ArtinGalois.CoreArithmeticNs2522IdealPrimeStruct24

variable {g M : ℕ}

theorem artin_galois_exists_lem_384 (hM : 0 < M) (h₄ : 4 ∣ M) : IsMvpolyPolyMatrixLtPred16 g M hM (coreArithmeticDef_1120 g M) := by
  intro Ω h_step_hyp_61992 L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a top free
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := FinrankMatrixStruct hM.ne' h₄ hk Ω h_step_hyp_61992 L i y hy
  have := mvpoly_poly_ideal_eq_lem_112 (M := M) z.i h_step_hyp_61992
  obtain ⟨K', _, _, π, ker⟩ := IdealPrimeStruct24 (L := L') (mvpolyPolyIdealDef_176 L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := artin_galois_eq_of_mvpoly_poly_lem_150 ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        mvpolyPolyIdealDef_176, mvpolyPolyIdealDef_176, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => complex_analytic_exists_lem_100 _ h_step_hyp_61992 o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (complex_analytic_exists_lem_100 _ h_step_hyp_61992 o)
  let _ : Algebra (mvpolyPolyDef_804 hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (mvpolyPolyDef_804 hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (matrix_linear_prop_of_finrank_submodule_lem (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : mvpolyPolyDef_804 hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' (u := fun j => mvpolyPolyDef_894 hM ρ (a j)) (fun _ => rfl) top free).imp_right fun h => h.trans ?_
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → CoreArithmeticNs3768 g M =>
      ∏ j, algebraMap (mvpolyPolyDef_804 hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := sum_ne_zero_of_mvpoly_poly_lem_2 z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)
  · rw [coreArithmeticDef_1120, ← ht, show Fintype.card (CoreArithmeticNs3768 g M) = M ^ (2 * g) by simp [two_mul, pow_add]]
    exact Nat.mul_le_mul_right _ d

theorem computable_eq_lem_384 : Computable₂ coreArithmeticDef_1120 := by
  have level : Computable fun x : ℕ × ℕ => coreArithmeticDef_1534 x.1 x.2 := by
    unfold coreArithmeticDef_1534
    fun_prop
  have base : Computable fun x : ℕ × ℕ => ((x.1 + 1) * x.2 ^ 2) ^ x.1 := by fun_prop
  have card : Computable fun x : ℕ × ℕ => x.2 ^ (2 * x.1) := by fun_prop
  have index := Computable.fst.pair (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul Computable.snd (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_30 Computable.fst) base))
  have power := LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow base card
  have product := LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.comp level index) power
  exact product

end CoreArithmeticNs2522
