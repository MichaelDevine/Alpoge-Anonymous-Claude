import Proofs.MatrixLinear.ProjectiveVarietiesDefsFlat
import Proofs.MatrixLinear.MatrixLinearNs992SumZmodLe

noncomputable section

open MvPolynomial SmoothHypersurfaces IsLocalRing
open Filter hiding map

namespace ProjectiveVarieties.PolynomialRingsNs396

theorem abs_eq_lem_542 (L : Type) [Field L] [NumberField L] (O : ValuationSubring L) : PerfectField (ResidueField O) := by
  obtain h | ⟨p, hp, h⟩ := CharP.exists' (ResidueField O)
  · infer_instance
  let _ := ZMod.algebra (ResidueField O) p
  have : Algebra.IsAlgebraic (ZMod p) (ResidueField O) := ⟨fun y => by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨P, p0, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic (x : L))
    have e1 : Polynomial.aeval x P.primPart = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply O.subtype.toIntAlgHom x _).symm.trans
      (Polynomial.aeval_primPart_eq_zero p0 e))
    refine ⟨P.primPart.map (algebraMap ℤ (ZMod p)), fun z => hp.out.ne_one ?_, ?_⟩
    · exact Int.ofNat_isUnit.1 (P.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using congrArg (·.coeff i) z))) |> Nat.isUnit_iff.1
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.ext_int (RingHom.comp _ _) ((residue O).comp (algebraMap ℤ O)), ← Polynomial.hom_eval₂,
        ← Polynomial.aeval_def, e1, map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)

theorem up {K H : ℝ} {a c : ℕ} (h : 1 ≤ H) (k : K ≤ c) (l : a ≤ c) : K * H ^ a ≤ c * H ^ c :=
  mul_le_mul k (pow_le_pow_right₀ h l) (by positivity) c.cast_nonneg

theorem witt_subspace_eq_of_mvpoly_poly_lem {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ c : ℕ in atTop, ∀ (L : Type) [Field L] (y : σ → L) (H : ℝ), 1 ≤ H → (∀ i, PolynomialRingsNs56 H (y i)) →
    PolynomialRingsNs56 (c * H ^ c) (eval₂Hom (Int.castRingHom L) y P) := by
  obtain ⟨a, K, -, h⟩ := MatrixLinearNs992.IsSumZmodLePred8 P
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop ⌈K⌉₊] with c c1 c2 L _ y H h1 hy
  refine ⟨eval₂_mem (s := integralClosure ℤ L) (fun _ _ => intCast_mem _ _) fun i => (hy i).1, fun ι => ?_⟩
  rw [map_eval₂Hom, RingHom.ext_int (ι.comp _) (Int.castRingHom ℂ)]
  exact (h _ _ H 0 h1 le_rfl (fun i => (hy i).2 ι) (fun i => (hy i).2 ι) fun i => by simp).1.trans (up h1 (Nat.ceil_le.1 c2) c1)

theorem card_prod_le_lem_22 {ι : Type} [Fintype ι] {b : ι → ℕ} {H : ℝ} (h : ∀ i, (b i : ℝ) ≤ H) : ((∏ i, b i : ℕ) : ℝ) ≤ H ^ Fintype.card ι := by
  rw [Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exact h i

theorem ideal_exists_of_prime_lem (ms : IsCoeffEqPred10) : IsTendstoCoeffNormIffPred := by
  refine ⟨abs_eq_lem_542, fun s N d => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : PolynomialRingsNs1434 s N (MvPolynomial (IsMatrixSumEqPred s N d ⊕ Fin N × Fin N) ℤ), Q = matrixSumMatrixDef_20 (Matrix.of fun i j => X (.inr (i, j))) (sumDef_518 fun α => X (.inl α)) := ⟨_, rfl⟩
  obtain ⟨c, c1, c2⟩ := (((eventually_all_finset Q.support).2 fun α _ => witt_subspace_eq_of_mvpoly_poly_lem (Q.coeff α)).and
    (eventually_ge_atTop (Fintype.card (IsMatrixSumEqPred s N d) * ((s + 1) * d) + 1))).exists
  have z : ∀ (L : Type) [Field L] (H : ℝ), 1 ≤ H → PolynomialRingsNs56 (c * H ^ c) (0 : L) := fun L _ H h => ⟨isIntegral_zero, fun ι => by
    rw [map_zero, norm_zero]
    positivity⟩
  refine ⟨c, fun L _ _ F H hF h1 => ⟨fun g a b α => ?_, fun d0 a => ?_⟩⟩
  · have e : matrixSumMatrixDef_20 g F = map (eval₂Hom (Int.castRingHom L) (Sum.elim (fun α => F.coeff α.1) fun q => g q.1 q.2)) Q := by
      rw [hQ, ((ms s N _ _).2.2.2.2.2.1 L _).1]
      refine congrArg₂ matrixSumMatrixDef_20 (Matrix.ext fun i j => by simp) (((ms s N L F).2.2.2.1 d hF).2.2.2.symm.trans ?_)
      simp only [sumDef_518, map_sum, map_monomial, eval₂Hom_X', Sum.elim_inl]
    rw [e, coeff_map]
    by_cases m : α ∈ Q.support
    · exact c1 α m L _ H h1 (Sum.rec (fun β => a _) fun q => b _ _)
    · rw [notMem_support_iff.1 m, map_zero]
      exact z L H h1
  choose b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun α : IsMatrixSumEqPred s N d => (a α.1).1
  have CoreArithmeticNs646 : (s + 1) * d ≠ 0 := by positivity
  have o : (1 : ℝ) ≤ c := Nat.one_le_cast.2 ((Nat.le_add_left _ _).trans c2)
  have t := card_prod_le_lem_22 mvpoly_poly_eq_lem_1986
  refine ⟨∏ α, b α, Finset.prod_pos fun α _ => matrix_linear_eq_lem_4104 α, t.trans ((one_mul _).ge.trans (up h1 o
    ((Nat.le_mul_of_pos_right _ CoreArithmeticNs646.bot_lt).trans ((Nat.le_succ _).trans c2)))), fun α => ?_⟩
  rw [coeff_C_mul]
  by_cases m : α ∈ IsMatrixSumEqPred s N d
  swap
  · rw [notMem_support_iff.1 fun w => m (hF w), mul_zero]
    exact z L H h1
  refine ⟨?_, fun ι => ?_⟩
  · obtain ⟨r, e⟩ := dvd_pow (Finset.dvd_prod_of_mem b (Finset.mem_univ ⟨α, m⟩)) CoreArithmeticNs646
    rw [← Nat.cast_pow, e, Nat.cast_mul, mul_right_comm]
    exact (polynomial_rings_eq_lem_4406 _).mul (natCast_mem (integralClosure ℤ L) r)
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine le_trans ?_ ((one_mul _).ge.trans (up h1 o c2))
    rw [pow_succ, pow_mul H]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t _) ((a α).2 ι) (norm_nonneg _) (pow_nonneg (pow_nonneg (zero_le_one.trans h1) _) _)

end ProjectiveVarieties.PolynomialRingsNs396
