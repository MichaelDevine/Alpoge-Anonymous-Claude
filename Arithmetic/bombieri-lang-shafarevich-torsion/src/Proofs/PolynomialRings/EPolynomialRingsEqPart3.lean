import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.ProjectiveVarietiesMono
import Proofs.ArtinGalois.AbsExistsPred14
import Proofs.ArtinGalois.ArtinGaloisNs1966Tower

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces (PolynomialRingsNs56 PolynomialRingsNs10)
open SmoothHypersurfaces.EffectiveForm (IsMvpolyPolyCardExistsPred10)
open SmoothHypersurfaces.MatrixLinearNs1876 (val_eq_lem_340 val_eq_lem_84)


theorem polynomial_rings_eq_lem_5302 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsFinrankCoeffLePred → IsFinrankCoeffExistsPred6 → IsMatrixCoeffExistsPred2 → IsDiscrFinrankCoeffExistsPred6 := by
  intro o polynomial_rings_exists_lem_684 ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₆, h_step_hyp_1334, core_arithmetic_eq_lem_23628⟩
  obtain ⟨h_step_hyp_20200, h_le_hyp_6352, h5⟩ := polynomial_rings_exists_lem_684.val_fld_1444
  have coreArithmeticDef_2492 := o.matrixSumMatrixDef_20
  have sh := o.val_fld_6696
  have convexMeasureDef_662 := o.val_fld_1050
  have matrixLinearDef_486 := polynomial_rings_exists_lem_684.val_fld_5762
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((polynomial_rings_exists_lem_684.val_fld_2690 f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((polynomial_rings_exists_lem_684.val_fld_2690 f g).2 a b).2.1
  refine ⟨fun σ => c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_step_hyp_20200 σ + (σ + σ + 4)) +
      ((8 + 2 * (σ * (σ * σ))) * c₆ σ + 1),
    A (A (A (P k₃ (A (P .id .id) (.const 1))) (P k₄ (A .id (.const 1)))) (A (A (A h_step_hyp_1334 h_step_hyp_1334) h_le_hyp_6352) (A (A .id .id) (.const 4))))
      (A (P (A (.const 8) (P (.const 2) (P .id (P .id .id)))) h_step_hyp_1334) (.const 1)), ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF M H hM H1 hG ⟨L, _, _, _, g, hL, hS⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hY := one_le_mul_of_one_le_of_one_le a1 a2
  have hX := one_le_mul_of_one_le_of_one_le hY H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hY
  have sqrtNormIntegralDef : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hY) H1
  beta_reduce
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X₀ at hX l1 sqrtNormIntegralDef ⊢
  generalize hC : c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_step_hyp_20200 σ + (σ + σ + 4)) = ArtinGaloisNs2926
  have mvpolyPolyDef_182 := fun {c : ℕ} (l : c ≤ ArtinGaloisNs2926) {x : ℝ} (p : 1 ≤ x) (q : x ≤ X₀) => (matrixLinearDef_486 c _ _ _ 0 x _ r1 p).2.2.1 l le_rfl q
  have mvpoly_poly_eq_lem_1152 := fun {c : ℕ} (l : c ≤ ArtinGaloisNs2926) => (matrixLinearDef_486 0 0 _ 0 c _ 0 r1 hX).2.1.trans (mvpolyPolyDef_182 l hX le_rfl)
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ IsMvpolyPolyCardExistsPred10 ArtinGaloisNs2926 (finrank ℚ K) X₀ := Nat.cast_ofNat.symm.trans_le (mvpoly_poly_eq_lem_1152 (c := 2) (by omega))
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have H2 : (1 : ℝ) ≤ IsMvpolyPolyCardExistsPred10 (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ := hX.trans (matrixLinearDef_486 _ 0 _ 0 0 _ 0 r1 hX).1
  have core_arithmetic_le_lem_1308 : c₆ σ * H ^ c₆ σ ≤ IsMvpolyPolyCardExistsPred10 (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ :=
    (mul_le_mul (matrixLinearDef_486 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1 ((pow_le_pow_left₀ (zero_le_one.trans H1) (l1.trans (matrixLinearDef_486 0 0 _ 0 0 _ 0 r1 hX).1) _).trans
      (matrixLinearDef_486 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.2.2.2.1) (pow_nonneg (zero_le_one.trans H1) _)
      ((Nat.cast_nonneg _).trans (matrixLinearDef_486 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1)).trans (matrixLinearDef_486 _ _ _ 0 0 _ 0 r1 hX).2.2.2.1
  have prop_fld_480 : ComplexAnalyticNs74 n d a b (map (algebraMap K L) F) := ((convexMeasureDef_662 s N n d a b K F).2 L _).2 hF
  have artinGaloisDef_1108 := fun w => (((convexMeasureDef_662 s N n d a b L _).1 prop_fld_480).1 w).1
  obtain ⟨t, ht, -, hT⟩ := (core_arithmetic_eq_lem_23628 σ s N n d a b L _ hσ ha (artinGaloisDef_1108 g) H H1).2 hS
  have hb' : (t : L) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  rw [← ((coreArithmeticDef_2492 s N L _).2.2.2.1 d prop_fld_480.matrix_linear_eq_zero_lem_420).2.1] at hT
  obtain ⟨h, artin_galois_eq_lem_8148⟩ : ∃ h : GL (Fin N) L, h.val = (t : L) • g.val := ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩, rfl⟩
  rw [← artin_galois_eq_lem_8148] at hT
  replace hT := fun α => ArtinGaloisNs448.mono (hT α) core_arithmetic_le_lem_1308
  obtain ⟨D, hD, h_le_hyp_12488, hW⟩ := h4 σ s N n d a b L _ hσ ha (artinGaloisDef_1108 h) _ H2 hT
  obtain ⟨L', _, _, _, h_eq_hyp_8870, hL'⟩ := SmoothHypersurfaces.ArtinGaloisNs390.linear_recurrence_le_lem _ L le_rfl
  let _ : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have := Fintype.ofFinite (L →ₐ[K] L')
  obtain ⟨d1, d2⟩ := ArtinGaloisNs1966.card (L' := L') (N := N) hL (by omega)
  let ι := IsScalarTower.toAlgHom K L L'
  have z : ∀ p : (L →ₐ[K] L') × Fin N × Fin N,
      PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 ArtinGaloisNs2926 (finrank ℚ K) X₀) (∑ k, ι ((h⁻¹).val p.2.1 k) * p.1 (h.val k p.2.2)) := by
    rintro ⟨τ, i, j⟩
    obtain ⟨E, _, _, _, _, ι', τ', e1, e2, hE⟩ := ArtinGaloisNs1966.IsCoreArithmeticEqPred2 ι τ
    have q := ((sh E _).2.2 L' _).1.2 (ArtinGaloisNs1966.sum_prop_of_coeff_lem coreArithmeticDef_2492 ι' τ' h F H2 hT (fun w => h3 σ s N n d a b E _ hσ ha
      (((convexMeasureDef_662 s N n d a b L _).2 E _).2 (artinGaloisDef_1108 h)) w _ H2) i j)
    simp only [map_sum, map_mul, e1, e2] at q
    have le := ((matrixLinearDef_486 (c₃ σ) (c₆ σ + (0 + c₆ σ) + 1) _ (finrank ℚ E) (σ * σ) _ 0 r1 hX).2.2.2.2.2.2.1 (by
      rw [← ArtinGaloisNs1966.tower K E, mul_comm]
      exact Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul d1 d1)))).1.trans (mvpolyPolyDef_182 (by omega) hX le_rfl)
    exact ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩, fun e => (q.2 e).trans le⟩
  obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322⟩ := ArtinGaloisNs448.den d2 (zero_le_one.trans x1) z
  have hF' : ComplexAnalyticNs74 n d a b (map (algebraMap K L') F) := ((convexMeasureDef_662 s N n d a b K F).2 L' _).2 hF
  let h' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (ι : L →+* L') h
  have matrix_linear_eq_lem_9940 : map (algebraMap L L') (matrixSumMatrixDef_20 h.val (map (algebraMap K L) F)) = matrixSumMatrixDef_20 h'.val (map (algebraMap K L') F) :=
    ArtinGaloisNs1966.witt_subspace_eq_lem_6 coreArithmeticDef_2492 ι h.val F
  obtain ⟨γ, hγ⟩ := h5 σ N (by omega) K L' h' u (M * D) _ u0 (Nat.mul_pos hM hD)
    (fun w i j => ⟨core_arithmetic_eq_lem_20322 ((w : L' →ₐ[K] L').comp ι, i, j), (z ((w : L' →ₐ[K] L').comp ι, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := val_eq_lem_84 O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := o.core_arithmetic_eq_lem_24628.1 L' O
    exact (o.val_fld_2512 s N n d a b L' O _ 1 h' ha hF.pos hF'.matrix_linear_eq_zero_lem_420 (((o.val_fld_288 s N n d a b K _ F hF.matrix_linear_eq_zero_lem_420).2.2
      (hG _ (val_eq_lem_340 O _ _ (by rw [map_natCast]; exact v1)))).2.2 L' O rfl)
      (by rw [Units.val_one, C_1, one_mul, ← matrix_linear_eq_lem_9940]; exact hW L' O v2)).2 rfl)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrixLinearDef_486 (c₄ σ) (c₆ σ + (0 + c₆ σ) + 1) _ _ _ _ 0 r1 hX).2.2.2.2.2.2.1 hL
  have abelianHeightsDef_260 := ArtinGaloisNs1966.abelian_heights_le_lem_14 core_arithmetic_le_lem_5742 (abs_nonneg (discr K : ℝ)) (mvpolyPolyDef_182 (c := h_step_hyp_20200 σ) (by omega) le_rfl hX)
    ((Nat.cast_le.2 hL').trans (polynomial_rings_eq_lem_4406.trans (mvpolyPolyDef_182 (by omega) hX le_rfl))) u1 (h_le_hyp_12488.trans (mvpoly_poly_eq_lem_1986.trans (mvpolyPolyDef_182 (by omega) hX le_rfl)))
    (sqrtNormIntegralDef.trans (matrixLinearDef_486 ArtinGaloisNs2926 0 _ 0 0 _ 0 r1 hX).1)
  have complexAnalyticDef_38 : IsMvpolyPolyCardExistsPred10 ArtinGaloisNs2926 (finrank ℚ K) X₀ ≤ IsMvpolyPolyCardExistsPred10 ArtinGaloisNs2926 (finrank ℚ K) X₀ ^ (8 + 2 * (σ * (σ * σ))) := le_self_pow₀ x1 (by omega)
  refine ⟨γ, fun α => ((sh K _).2.2 L' _).2.1 ?_⟩
  rw [← coeff_map, ((coreArithmeticDef_2492 s N K F).2.2.2.2.2.1 L' (algebraMap K L')).1, ← ArtinGaloisNs448.artin_galois_eq_of_matrix_lem_60 coreArithmeticDef_2492 h']
  refine ArtinGaloisNs448.mono ((core_arithmetic_eq_lem_23628 σ s N n d a b L' _ hσ ha (((convexMeasureDef_662 s N n d a b L' _).1 hF').1 h').1 _ (x1.trans complexAnalyticDef_38)).1 _ (fun β => ?_)
    (fun i j => ArtinGaloisNs448.mono (hγ i j) abelianHeightsDef_260) α) (le_trans ?_ (matrixLinearDef_486 ArtinGaloisNs2926 0 _ 0 _ _ 0 r1 hX).2.2.2.2.1)
  · rw [← matrix_linear_eq_lem_9940, coeff_map]
    exact ArtinGaloisNs448.mono (ArtinGaloisNs1966.up (hT β) _) ((mvpolyPolyDef_182 (by omega) hX le_rfl).trans complexAnalyticDef_38)
  · rw [← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (mvpoly_poly_eq_lem_1152 (by omega)) (pow_nonneg (zero_le_one.trans x1) _)

end ProjectiveVarieties.E
