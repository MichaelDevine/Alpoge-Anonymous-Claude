import Proofs.MatrixLinear.MatrixLinearNs1556MatrixLinearNs1734
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs2068
open Matrix Complex Filter Topology PureShimura.L MatrixLinearNs636 MatrixLinearNs1556
variable {D : PolynomialRingsNs280} {N M : ℕ} {u v : CoreArithmeticNs1920 D.n ℤ} {γ β : matrixLinearDef_768 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem ncard_supp_eq_zero_of_lin_indep_lem (c2 : F.ArtinGaloisNs674) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) (e : arithmeticAction γ y = y) : γ = 1 := by
  have b : matrixLinearDef_666 (⊥ : MatrixLinearNs1520 D.n) = ⊥ := le_bot_iff.1 (submodule_iff_lem_198.2 fun x a => by
    rw [show x = 0 from a]; exact funext fun _ => Rat.cast_zero)
  have w : D.submoduleAbsDef ⊥ y = {y} := Set.ext fun x => ⟨fun a => sub_eq_zero.1 (b.le a.2), fun a => by
    rw [show x = y from a]; exact ⟨hy, by rw [sub_self]; exact zero_mem _⟩⟩
  have := (c2 D ⊥ y γ h ⟨⟨hy, fun x a z _ => by rw [show x = 0 from a, sum_eq_zero_lem_176, zero_mulVec]; rfl, fun x a => by
    rw [show matrix_linear_prop_of_prime_lem_26 x = 0 from b.le (submodule_iff_lem_144 a), mulVec_zero]; exact zero_mem _⟩, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((mulVec_injective (funext fun z => (this z (matrix_linear_iff_lem_1120.2 fun x a => by
    rw [show x = 0 from a, sum_eq_zero_lem_176, zero_mulVec])).trans (one_mulVec z).symm)).trans matrix_eq_lem_1670.symm))
def ArtinGaloisNs2926 (D : PolynomialRingsNs280) (a : IsPolynomialRingsEqPred490 D.n ℤ) : Prop := ∀ x ∈ D.X, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0
def ArtinGaloisNs2734 {R : Type} [CommRing R] (z : CoreArithmeticNs1920 D.n R) : Prop := PureShimura.N.MatrixLinearNs34 D z ∧ ∀ a, ArtinGaloisNs2926 D a → z *ᵥ (Int.castRingHom R ∘ a) = Int.castRingHom R ∘ a
section
variable {R : Type} [CommRing R] {z z' : CoreArithmeticNs1920 D.n R}
theorem ArtinGaloisNs2734.mul (a : ArtinGaloisNs2734 z) (b : ArtinGaloisNs2734 z') : ArtinGaloisNs2734 (z * z') := ⟨core_arithmetic_eq_lem_12912 a.1 b.1, fun x h => by rw [← mulVec_mulVec, b.2 x h, a.2 x h]⟩
theorem ArtinGaloisNs2734.core_arithmetic_eq_lem_90 (a : ArtinGaloisNs2734 z) : ArtinGaloisNs2734 z⁻¹ := ⟨det_eq_lem_222 a.1, fun x h => by
  conv_lhs => rw [← a.2 x h, mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
theorem det_eq_lem_322 (el : IsAbsExistsPred82) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ArtinGaloisNs2734 (matrixMatrixDef_106 R γ.1) :=
  ⟨matrix_det_eq_lem_208 _ ⟨(isUnit_iff_isUnit_det _).1 γ.isUnit, (((card_abs_eq_lem_4 D 3).1 γ).1 h).1.1⟩, fun a k => by
    have := ((el D).2.2.1 γ h).2 (submoduleDef_248 a) k
    rw [sum_eq_lem_322, show γ.1 *ᵥ a = a from funext fun i => Int.cast_injective (α := ℚ)
      ((congrFun (sum_eq_lem_322 (Int.castRingHom ℚ) γ.1 a) i).symm.trans (congrFun this i))]⟩
end
theorem zmod_iff_lem_66 : ArtinGaloisNs2734 (matrixMatrixDef_106 (ZMod N) u) ↔ IsUnit (matrixMatrixDef_106 (ZMod N) u) ∧ ∀ a, MatrixLinearNs774 N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧
    (ArtinGaloisNs2926 D a → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i) := by
  have k : ∀ a, matrixMatrixDef_106 (ZMod N) u *ᵥ (Int.castRingHom _ ∘ a) = Int.castRingHom _ ∘ a ↔ ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i := fun a => by
    rw [sum_eq_lem_322, funext_iff]
    exact forall_congr' fun i => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) _ N)
  refine ⟨fun h => ⟨det_eq_lem_154 h.1, fun a => ⟨matrix_zmod_iff_lem_18.2 (by rw [map_mul, map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, ← sum_eq_lem_322, h.1.2]), fun c => (k a).1 (h.2 a c)⟩⟩,
    fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 h.1, (MatrixLinearNs2740.matrix_iff_lem_24 _ u).2 fun j => matrix_zmod_iff_lem_18.1 (h.2 _).1⟩, fun a c => (k a).2 ((h.2 a).2 c)⟩⟩
theorem artin_galois_le_lem_2804 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : matrixMatrixDef_106 (ZMod N) γ.1 = 1) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N :=
  ((card_abs_eq_lem_4 D N).1 γ).2 ⟨(((card_abs_eq_lem_4 D 3).1 γ).1 h).1, matrix_zmod_iff_lem_18.2 (e.trans (map_one _).symm)⟩
theorem ideal_prime_eq_zero_lem (h : M ∣ N) (e : matrixMatrixDef_106 (ZMod N) u = matrixMatrixDef_106 (ZMod N) v) : matrixMatrixDef_106 (ZMod M) u = matrixMatrixDef_106 (ZMod M) v :=
  matrix_zmod_iff_lem_18.1 fun i j => (Int.natCast_dvd_natCast.2 h).trans (matrix_zmod_iff_lem_18.2 e i j)

theorem matrix_linear_iff_lem_946 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (D : PolynomialRingsNs280) : ∃ (N₁ : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → matrixLinearDef_768 D.n), 0 < N₁ ∧
    (∀ i, γ i ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) ∧ ∀ M u v, ArtinGaloisNs2734 (matrixMatrixDef_106 (ZMod (N₁ * M)) u) → ArtinGaloisNs2734 (matrixMatrixDef_106 (ZMod (N₁ * M)) v) → (∀ i, ∃ b : CoreArithmeticNs1920 D.n (ZMod (N₁ * M)),
      matrixMatrixDef_106 (ZMod (N₁ * M)) u * matrixMatrixDef_106 (ZMod (N₁ * M)) (γ i).1 = b * matrixMatrixDef_106 (ZMod (N₁ * M)) u ∧
        matrixMatrixDef_106 (ZMod (N₁ * M)) v * matrixMatrixDef_106 (ZMod (N₁ * M)) (γ i).1 = b * matrixMatrixDef_106 (ZMod (N₁ * M)) v) → MatrixLinearNs774 M u v := by
  obtain ⟨e, he, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨V, t, s, sp⟩ := IsMvpolyPolyCardExistsPred10 D 3 three_pos dvd_rfl
  obtain ⟨π, h, polynomial_rings_eq_lem_3886⟩ := idealSumDef core_arithmetic_le_lem_6338 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (polynomial_rings_eq_lem_3886 (Pi.single i 1)))
  choose γ h_mem_hyp_2934 h_step_hyp_49720 using fun i j => (g i j).2
  obtain ⟨⟨b, matrix_linear_eq_lem_4104⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim (fun p : Σ i, Fin (n i) => c p.1 p.2) fun p : Fin D.n × Fin D.n => π p.1 p.2)
  choose z hz using hb
  have linear_recurrence_eq_lem_476 : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun k => det_ne_zero_lem_14 (R := ℚ) D.mem (by
    rw [show matrix_linear_mem_lem_2370 D.L ℚ = matrixMatrixDef_106 ℚ (matrix_linear_mem_lem_2370 D.L ℤ) from rfl, ← RingHom.map_det, k, map_zero])
  have MatrixLinearNs996 := Int.natAbs_pos.2 (mul_ne_zero linear_recurrence_eq_lem_476 (nonZeroDivisors.ne_zero matrix_linear_eq_lem_4104))
  refine ⟨_, Σ i, Fin (n i), inferInstance, fun p => γ p.1 p.2, MatrixLinearNs996, fun p => h_mem_hyp_2934 _ _, fun M u v hu core_arithmetic_eq_lem_15176 H l i => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : IsPolynomialRingsEqPred490 D.n ℤ, Int.castRingHom ℚ ∘ a = b • π *ᵥ Pi.single i 1 :=
    ⟨fun k => z (.inr (k, i)), funext fun k => (hz _).trans (by simp)⟩
  have a1 : ad D.L ℤ a = ∑ j, z (.inl ⟨i, j⟩) • ((γ i j).1 - 1) := Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
    show matrixMatrixDef_106 ℚ _ = matrixMatrixDef_106 ℚ _
    rw [matrix_sum_eq_lem_132, ha, matrix_linear_eq_lem_13338, map_zsmul, ← matrix_linear_eq_lem_13338, ← hg, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, ← h_step_hyp_49720, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℚ (z _)]
      exact congrArg (· • _) (hz (.inl ⟨i, j⟩)).symm)
  have a2 : ArtinGaloisNs2926 D (b • Pi.single i 1 - a) := fun y hy => by
    have e0 : submoduleDef_248 (b • Pi.single i 1 - a) = (1 - π) *ᵥ (b • Pi.single i 1) := by
      rw [sub_mulVec, one_mulVec, mulVec_smul, ← ha, ← abs_eq_lem_1280 (Int.castRingHom ℚ)]
      exact funext fun k => by simp [submoduleDef_248]
    have := (he.2 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (b • Pi.single i 1 - a)))).2 y hy
    rwa [show e *ᵥ _ = 0 by rw [e0, ← matrix_eq_lem_1592, mulVec_mulVec, show submoduleMatrixMatrixDef_2 (1 - π) = submoduleMatrixMatrixDef_2 1 - submoduleMatrixMatrixDef_2 π from map_sub (mvpolyPolyMvpolyDef_106 ℝ) _ _, matrix_eq_lem_870, mul_sub,
      mul_one, h.tensor_liouville_eq_lem, sub_self, zero_mulVec], sub_zero] at this
  refine Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 MatrixLinearNs996.ne') ?_
  rw [← Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, abs_mul, abs_abs, ← abs_mul, abs_dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize ((matrix_linear_mem_lem_2370 D.L ℤ).det * b).natAbs * M = N at *
  have w := core_arithmetic_eq_lem_15176.core_arithmetic_eq_lem_90.mul hu
  have polynomial_rings_lt_lem_158 := mul_nonsing_inv_cancel_left _ (matrixMatrixDef_106 (ZMod N) u) core_arithmetic_eq_lem_15176.1.1
  have abelianHeightsDef_260 : ∀ j, (matrixMatrixDef_106 (ZMod N) v)⁻¹ * matrixMatrixDef_106 (ZMod N) u * matrixMatrixDef_106 (ZMod N) (γ i j).1 = matrixMatrixDef_106 (ZMod N) (γ i j).1 * ((matrixMatrixDef_106 (ZMod N) v)⁻¹ * matrixMatrixDef_106 (ZMod N) u) := fun j =>
    (det_eq_lem_154 core_arithmetic_eq_lem_15176.1).mul_left_cancel (by
      obtain ⟨c, c1, c2⟩ := H ⟨i, j⟩
      rw [← mul_assoc, polynomial_rings_lt_lem_158, ← mul_assoc, c1, c2, mul_assoc, polynomial_rings_lt_lem_158])
  generalize (matrixMatrixDef_106 (ZMod N) v)⁻¹ * matrixMatrixDef_106 (ZMod N) u = x at *
  have complexAnalyticDef_38 : ad D.L (ZMod N) ((x - 1) *ᵥ (Int.castRingHom _ ∘ a)) = 0 := by
    rw [sub_mulVec, one_mulVec, matrix_linear_eq_lem_7996, sub_eq_zero]
    refine (det_eq_lem_154 w.1).mul_right_cancel ?_
    rw [← w.1.2, ← matrix_sum_eq_lem_132, a1, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, abelianHeightsDef_260, mul_one, one_mul]
  have complexAnalyticDef_128 : (x - 1) *ᵥ (Int.castRingHom _ ∘ a) = b • (x - 1) *ᵥ Pi.single i 1 := by
    have := w.2 _ a2
    rw [show Int.castRingHom (ZMod N) ∘ (b • Pi.single i 1 - a) = b • Pi.single i 1 - Int.castRingHom _ ∘ a from by
      rw [← abs_eq_lem_1280 (Int.castRingHom (ZMod N))]; exact funext fun k => by simp, mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [← mulVec_smul, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this]
  have complexAnalyticDef_66 := congrArg (fun t => (matrixMatrixDef_106 (ZMod N) v *ᵥ (matrix_linear_mem_lem_2370 D.L (ZMod N)).adjugate *ᵥ t) l)
    (show matrix_linear_mem_lem_2370 D.L (ZMod N) *ᵥ (b • (x - 1) *ᵥ Pi.single i 1) = 0 from funext fun k => by
      rw [← single_one_dotProduct k (_ *ᵥ _), matrix_linear_eq_lem_12614, ← complexAnalyticDef_128, complexAnalyticDef_38, mul_zero, trace_zero]; rfl)
  simp only [mulVec_zero] at complexAnalyticDef_66
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_sub, polynomial_rings_lt_lem_158,
    mul_one, ← map_sub, mulVec_single_one, show matrix_linear_mem_lem_2370 D.L (ZMod N) = matrixMatrixDef_106 (ZMod N) (matrix_linear_mem_lem_2370 D.L ℤ) from rfl, ← RingHom.map_det] at complexAnalyticDef_66
  simpa [mul_assoc] using complexAnalyticDef_66

theorem deriv_val_exists_of_mvpoly_poly_lem (T : Set ℂ) (f : T.Finite) (h : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ z ∈ T, σ z = z := by
  haveI := f.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ z hz => ?_⟩
  have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
    have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact hτ
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
    | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
  exact f ⟨z, IntermediateField.subset_adjoin _ _ hz⟩

end PureShimura.MatrixLinearNs826.MatrixLinearNs2068
