import Proofs.CoreArithmetic.DCoreArithmeticStruct316

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D.MatrixLinearNs992
variable {s N n d a b : ℕ} {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
theorem supp_coeff_eq_lem_2 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : IsMatrixSumEqPred s N d → A) : map f (sumDef_518 x) = sumDef_518 fun α => f (x α) := by
  simp only [sumDef_518, map_sum, map_monomial]
theorem polynomial_rings_exists_lem_12 {ι : Type} (f : K →+* Ω) (y : ι → K) (P : MvPolynomial ι ℚ) : aeval (fun i => f (y i)) P = f (aeval y P) := (comp_aeval_apply y f.toRatAlgHom P).symm
attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem IsTensorLiouvilleLtPred (artin_galois_le_lem_2234 : IsCoeffEqPred10) (gg : IsComplexAnalyticEqPred92) (x : IsMatrixSumEqPred s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (polynomial_rings_exists_of_coeff_lem_6 : ¬ ComplexAnalyticNs74 n d a b (sumDef_518 x)) :
    ∃ u : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x u ≠ 0 ∧ ∀ y : IsMatrixSumEqPred s N d → Ω, ConvexMeasureNs1308 x y → aeval y u ≠ 0 → ¬ ComplexAnalyticNs74 n d a b (sumDef_518 y) := by
  let f : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →+* K := (aeval x : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K (sumDef_518 fun α => Ideal.Quotient.mk _ (X α))
    ((artin_galois_le_lem_2234 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun y h ne p => polynomial_rings_exists_of_coeff_lem_6 ?_⟩
  have r := hu Ω (Ideal.Quotient.lift _ (aeval y : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →ₐ[ℚ] Ω).toRingHom fun P m => h P m) ne (by
    rw [supp_coeff_eq_lem_2]
    exact (congrArg (fun t => ComplexAnalyticNs74 n d a b (sumDef_518 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [supp_coeff_eq_lem_2] at r
  exact (congrArg (fun t => ComplexAnalyticNs74 n d a b (sumDef_518 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem matrix_linear_prop_of_matrix_lem [IsAlgClosed Ω] (o : CoreArithmeticStruct316) (loc : MvpolyPolyMatrixStruct32) (abelian_heights_le_lem_94 : IsMvpolyPolyExistsPred130) (act : IsMvpolyPolyMatrixIffPred12) (fib : IsMvpolyPolyCoeffExistsPred36) (a0 : 0 < a) (mvpolyPolyDef_182 : IsMvpolyPolyCoeffExistsPred2 a b) (f : K →+* Ω) (T : Finset K)
    (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ c : Finset (PolynomialRingsNs1434 s N Ω), ∀ F : PolynomialRingsNs1434 s N K, IsArtinGaloisExistsPred546 n d a b T F → ∃ h : GL (Fin N) Ω, matrixSumMatrixDef_20 h.val (map f F) ∈ c := by
  classical
  obtain ⟨t, ψ, A, ia, hA⟩ := act s N (N - (n + 1)) d
  obtain ⟨q, q0, full⟩ := o.val_fld_5452 s N d
  obtain ⟨c, hc⟩ := abelian_heights_le_lem_94 _ _ K t A ψ _ (insert (q : K)⁻¹ T) ia fg (PolynomialRingsNs1434 s N Ω) (fun y => ComplexAnalyticNs74 n d a b (sumDef_518 y))
    (fun y z => ∃ h : GL (Fin N) Ω, matrixSumMatrixDef_20 h.val (sumDef_518 fun α => f (y α)) = z) fun E _ _ x top => (em (ComplexAnalyticNs74 n d a b (sumDef_518 x))).symm.imp (IsTensorLiouvilleLtPred o.matrixSumMatrixDef_20 o.val_fld_3678 x top) fun polynomial_rings_eq_lem_2166 => by
      obtain ⟨p, τ, g, absDef_232, low⟩ := mvpolyPolyDef_182 s N n d t E x ψ top polynomial_rings_eq_lem_2166 fun O => ((hA E x).1 O).1
      refine ⟨p, τ, loc E _ t p x ψ τ top absDef_232, fun u₀ w hw => (fib s N d p E x τ g u₀ w top hw low).imp fun u hu => ⟨hu.1, fun v => ?_⟩⟩
      refine (hu.2 Ω fun i => f (v i)).imp fun c hc y sp ne _ core_arithmetic_eq_lem_15176 => ?_
      obtain ⟨h, m⟩ := hc (fun α => f (y α)) (fun P z => by rw [polynomial_rings_exists_lem_12, sp P z, map_zero]) (by rw [polynomial_rings_exists_lem_12]; exact (map_ne_zero f).2 ne) fun i => by rw [polynomial_rings_exists_lem_12, polynomial_rings_exists_lem_12, core_arithmetic_eq_lem_15176, map_div₀]
      exact ⟨_, m, h, rfl⟩
  refine ⟨c, fun F ⟨polynomial_rings_eq_lem_2166, matrixLinearDef_580⟩ => ?_⟩
  have ge : ∀ (u : Kˣ) (g : GL (Fin N) K), ComplexAnalyticNs74 n d a b (C (u : K) * matrixSumMatrixDef_20 g.val F) := fun u g =>
    (((o.val_fld_1050 s N n d a b K _).1 (((o.val_fld_1050 s N n d a b K F).1 polynomial_rings_eq_lem_2166).1 g).1).2.1 u).1
  have mv : ∀ (u v : K) g h, C v * matrixSumMatrixDef_20 h (C u * matrixSumMatrixDef_20 g F) = C (v * u) * matrixSumMatrixDef_20 (g * h) F := fun u v g h => by
    rw [(o.matrixSumMatrixDef_20 s N K _).2.2.1, (o.matrixSumMatrixDef_20 s N K F).2.1, map_mul, mul_assoc]
  obtain ⟨y, ⟨u, g, e⟩, z, m, h, rfl⟩ := hc {y | ∃ (u : Kˣ) (g : GL (Fin N) K), sumDef_518 y = C (u : K) * matrixSumMatrixDef_20 g.val F} ⟨fun y ⟨u, g, e⟩ => ⟨fun γ ⟨⟨G, g1, _⟩, V, v1, _⟩ => by
      have v0 : γ (.inr (0, 0)) ≠ 0 := left_ne_zero_of_mul_eq_one (((Matrix.mul_apply.trans (Fin.sum_univ_one _)).symm.trans (congrFun (congrFun v1 0) 0)).trans (Matrix.one_apply_eq 0))
      obtain ⟨w, hw⟩ := (IsUnit.of_mul_eq_one _ g1).map (Rat.castHom K).mapMatrix
      refine ⟨Units.mk0 _ (Rat.cast_ne_zero.2 v0) * u, g * w, ((hA K y).2 _).trans ?_⟩
      rw [e, mv, Units.val_mul g, hw]
      rfl, fun y' ⟨u', g', e'⟩ => ⟨Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => (u' * u⁻¹ : Kˣ), funext fun α => by
      have w : sumDef_518 (polynomial_rings_eq_lem_5700 A (Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => ((u' * u⁻¹ : Kˣ) : K)) y) = C ((u' * u⁻¹ : Kˣ) : K) * matrixSumMatrixDef_20 (g⁻¹ * g').val (sumDef_518 y) := (hA K y).2 _
      rw [e, mv, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, mul_inv_cancel_left, ← e'] at w
      exact (((o.matrixSumMatrixDef_20 s N K F).2.2.2.2.1 d _).2 α).symm.trans ((congrArg (fun G : PolynomialRingsNs1434 s N K => G.coeff α.1) w.symm).trans (((o.matrixSumMatrixDef_20 s N K F).2.2.2.2.1 d _).2 α))⟩⟩, fun O hO => by
      obtain ⟨u, g, w⟩ := matrixLinearDef_580 O fun t m => hO t (Finset.mem_insert_of_mem m)
      have e := ((o.matrixSumMatrixDef_20 s N K _).2.2.2.1 d (ge u g).matrix_linear_eq_zero_lem_420).2.2.2
      have v := (O.valuation_le_one_iff _).2 (hO _ (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 q0.ne'))] at v
      refine ⟨_, ⟨u, g, e⟩, ((hA K _).1 O).2 ?_⟩
      rw [e]
      exact full n a b K O _ a0 (le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) v) (ge u g) w⟩ fun y ⟨u, g, e⟩ => (congrArg (ComplexAnalyticNs74 n d a b) e).mpr (ge u g)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f u) (mul_pos s.succ_pos polynomial_rings_eq_lem_2166.pos)
  have abelianHeightsDef_526 : r ≠ 0 := fun z => (map_ne_zero f).2 u.ne_zero (by rw [← hr, z, zero_pow (mul_pos s.succ_pos polynomial_rings_eq_lem_2166.pos).ne'])
  obtain ⟨w, hw⟩ : IsUnit (r • g.val.map f) := by
    rw [Algebra.smul_def]
    exact (abelianHeightsDef_526.isUnit.map _).mul (g.isUnit.map f.mapMatrix)
  have k := (o.matrixSumMatrixDef_20 s N K F).2.2.2.2.2.1 Ω f
  refine ⟨w * h, ?_⟩
  rwa [Units.val_mul, ← (o.matrixSumMatrixDef_20 s N Ω _).2.1, hw, ((o.matrixSumMatrixDef_20 s N Ω _).2.2.2.1 d (k.2.2.2.2 d polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420)).2.1, hr, ← k.1, ← map_C f, ← map_mul, ← e, supp_coeff_eq_lem_2]
end ProjectiveVarieties.D.MatrixLinearNs992

theorem ProjectiveVarieties.D.artin_galois_eq_lem_10252 : ProjectiveVarieties.D.CoreArithmeticStruct316 → ProjectiveVarieties.D.MvpolyPolyMatrixStruct32 → ProjectiveVarieties.D.IsMvpolyPolyExistsPred130 → ProjectiveVarieties.D.IsMvpolyPolyMatrixIffPred12 → ProjectiveVarieties.D.IsMvpolyPolyCoeffExistsPred36 → ProjectiveVarieties.D.IsArtinGaloisExistsPred118 :=
  fun o loc abelian_heights_le_lem_94 act fib _ _ a0 mvpolyPolyDef_182 _ _ _ _ K _ _ T fg => ProjectiveVarieties.D.MatrixLinearNs992.matrix_linear_prop_of_matrix_lem o loc abelian_heights_le_lem_94 act fib a0 mvpolyPolyDef_182 (algebraMap K (AlgebraicClosure K)) T fg
