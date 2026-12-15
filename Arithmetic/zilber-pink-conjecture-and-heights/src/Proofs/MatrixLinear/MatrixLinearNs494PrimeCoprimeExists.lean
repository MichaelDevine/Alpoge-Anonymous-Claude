import Proofs.CoreArithmetic.MatrixLinearNs228CoreArithmeticNs4008
import Proofs.CombinatoricsGraph.CoreArithmeticNs3388CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs1206CoreArithmeticEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs228.MatrixLinearNs494
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 WittSubspaceNs24 IsSumEqZeroPred4 IsArtinGaloisExistsPred334)

variable {D : PolynomialRingsNs280} {p M N : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {𝔱 : MatrixLinearNs1520 D.n}
theorem prime_coprime_exists_lem {n : ℕ} (hp : p.Prime) (h : N ∈ IsSumEqZeroPred4 n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem matrix_linear_prop_lem_2144 {ι : Type} (b : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) {h} (a : h ∈ core_arithmetic_le_lem 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    CoreArithmeticNs966 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem IdealPrimeStruct40 {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] : ∃ (κ : Type) (_ : Field κ) (r : A →+* κ),
    (∀ a, r a = 0 ↔ a ∈ I) ∧ ∀ b, ∃ a a', b = r a / r a' := by
  refine ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I), fun a =>
    (map_eq_zero_iff (algebraMap (A ⧸ I) _) (IsFractionRing.injective (A ⧸ I) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem MatrixLinearStruct50 (G : ArtinGaloisNs636 m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), ConvexMeasureNs1340 r :=
  let ⟨_, _, _, _, _, h⟩ := G; haveI := h.mvpoly_poly_ideal_eq_zero_lem_18; IdealPrimeStruct40 (m.coreArithmeticDef_62 V ⊤)
theorem matrix_linear_eq_lem_10276 {h δ} (k : M ∣ N) (t : WittSubspaceNs24 v 𝔱 N h δ) : WittSubspaceNs24 v 𝔱 M h δ := by
  obtain ⟨c, rfl⟩ := k
  obtain ⟨a, b, ⟨j, A, e⟩, f⟩ := t
  exact ⟨a, b, ⟨j, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩, f⟩
theorem matrix_linear_eq_lem_5428 (K : CoreArithmeticNs2402) [f : FiniteDimensional ℚ K] : ComplexAnalyticNs6 fun p v => ConvexMeasureNs1308 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem complex_analytic_ne_zero_lem_18 (D : PolynomialRingsNs280) : ArtinGaloisNs3002 D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y h => by rwa [Matrix.map_one _ (by simp) (by simp), one_mulVec]⟩
  exact ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => by constructor <;> (rw [one_apply]; split_ifs <;> simp)⟩

theorem artin_galois_le_lem_1608 (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (nb : ConvexMeasureNs918) (ta : IsMatrixLinearExistsPred460) (div : IsValExistsPred78) (tor : IsFinrankNcardAbsLePred8) (gp : IsPolynomialRingsIffPred) (den : MvpolyPolyStruct118) (matrix_linear_eq_lem_6756 : IsCoprimeMemPred6) (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2)
    (core_arithmetic_prop_of_prime_lem_8 : MatrixLinearNs832.ConvexMeasureNs1604.IsIdealExistsPred12) : DynamicalSetting := by
  intro D 𝔱 ρ C M T o m on M0 LinearRecurrenceNs110 is
  obtain ⟨K, d, x, _, d0, polynomialRingsDef_452, abelianHeightsDef_526, h⟩ := combinatoricsGraphDef_634 D 𝔱 ρ C M T o m on M0 LinearRecurrenceNs110 is
  have r' : m.WittSubspaceNs42 AlgebraicNumbers x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, abelianHeightsDef_526 i⟩ : K)).algHom K.val)
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 LinearRecurrenceNs110 is x polynomialRingsDef_452
  refine core_arithmetic_eq_of_prime_lem_18 (gp D 𝔱 ρ C M T o m on M0 LinearRecurrenceNs110 is) fun r _ hr gp => core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_5428 K)
    (tor D _ 𝔱 (M * d) on.1 (Nat.mul_pos M0 d0))) (core_arithmetic_eq_lem_14050 (core_arithmetic_mem_lem_370 D.n hr.pos) (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_10130 h)
      (core_arithmetic_eq_lem_10130 (nb D 𝔱 ρ M M0 LinearRecurrenceNs110 on.2.1))) (prime_eq_lem_224 gp)) (core_arithmetic_eq_lem_14050 (prime_eq_lem_224 (matrix_linear_eq_lem_6756 D C M T o m M0 LinearRecurrenceNs110 is)) (prime_eq_lem_224 (polynomial_rings_prop_lem_342 D C M T o m M0 LinearRecurrenceNs110 is).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, abs_ne_zero_lem_140, -, matrix_linear_le_of_matrix_lem_2, -⟩ Δ y matrixLinearDef_1292 polynomial_rings_eq_of_mvpoly_poly_lem_1356 mvpoly_poly_eq_zero_lem_82
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (matrix_linear_prop_lem_2144 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := MatrixLinearStruct50 G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have primeDef_258 : ∀ j, primeDef_258 m m (δ j)⁻¹ ≤ p + 1 := fun j => (CoreArithmeticNs3388.combinatorics_graph_eq_lem_20 hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (complex_analytic_ne_zero_lem_18 D) (mul_one _)
      (Commute.one_left _) (matrix_linear_eq_lem_10276 (by simp) (h' j)))
  have cr : ∀ j, ArtinGaloisNs842 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := prod_ne_zero_lem_6 m (δ j • x)
    have q := schemes_curves_eq_lem_1672 (m := m) t (δ j • x) i
    have q' := schemes_curves_eq_lem_1672 (m := m) (s j) (δ j • x) i
    rw [core_arithmetic_le_lem_1308] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, primeDef_258 j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation sqrtNormIntegralDef⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← artin_galois_eq_lem_146]
    exact div_mem (r' _) (linear_recurrence_le_lem r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ matrixLinearDef_1292 fun j => ⟨matrix_linear_eq_lem_10276 (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have deriv_norm_integral_le_lem_2 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((matrixLinearDef_1292 η).1 (le a)).1
    refine abs_ne_zero_lem_140 (fun _ α c k ⟨_, i⟩ => ?_) _ (prime_coprime_exists_lem hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (matrix_linear_le_of_matrix_lem_2 x').2 (matrix_linear_exists_lem_198 cp x')) g primeDef_258 fun j => ⟨(l j).1, core_arithmetic_prop_of_prime_lem_8 T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (polynomialRingsDef_452.trans polynomial_rings_eq_of_mvpoly_poly_lem_1356.symm)
  refine fun a va => deriv_norm_integral_le_lem_2 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, witt_subspace_prop_lem_668 pt mvpoly_poly_eq_zero_lem_82])
  rwa [T.polynomialRingsDef_124, mul_smul, inv_smul_smul] at this

end PureShimura.MatrixLinearNs228.MatrixLinearNs494
