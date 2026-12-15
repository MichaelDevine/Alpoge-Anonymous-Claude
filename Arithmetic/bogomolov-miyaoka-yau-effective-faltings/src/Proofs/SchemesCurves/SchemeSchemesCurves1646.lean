import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs820

theorem schemes_curves_prop_lem_1646 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (D : Derivation k L L) (y : L) (h : D y = 1) : Transcendental k y := by
  intro halg
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
    (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  rw [← hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

end SchemesCurvesNs820

theorem SchemesCurvesNs820 : IsSchemesCurvesEqPred306 := by
  intro cl sk h_step_hyp_29554
  intro E K₁ _ _ _ _ hff K _ _ _ _ _ _ _ _ X d hadj hx hd F _ _ n C σ m φ t hm ht hC h_sum_hyp_258
  intro Y q p i hY hi hp
  have : IsAlgClosed ArtinGaloisStruct462 := MatrixLinearNs232.val_fld_182 (k := ArtinGaloisStruct462) (F := K)
  obtain ⟨t', ht'⟩ := hC _ hY
  have hYX : Y.D = Y.D X.x • X.D := cl.val_fld_2134 ArtinGaloisStruct462 K X.D Y.D X.x X.hD
  have hdt : d t = 1 := by
    apply (algebraMap K₁ K).injective
    rw [← hd, ht, X.hD, map_one]
  have h1 : Y.D X.x * algebraMap K₁ K (d t') = 1 := by
    have := congrArg (fun D : Derivation ArtinGaloisStruct462 K K => D Y.x) hYX
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    rw [← hd, ht', ← this, Y.hD]
  have h_ne_zero_hyp_1850 : d t' ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  set ψ : K₁ := (d t')⁻¹ with hψ
  have h_step_hyp_25816 : algebraMap K₁ K ψ = Y.D X.x := by
    rw [hψ, map_inv₀]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hd' : ∀ a, Y.D (algebraMap K₁ K a) = algebraMap K₁ K ((ψ • d) a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, h_step_hyp_25816, ← hd]
    conv_lhs => rw [hYX]
    rfl
  have h_step_hyp_6890 : Y.x ∈ Set.range (algebraMap K₁ K) := ⟨t', ht'⟩
  have matrix_linear_mem_lem_1702 : Transcendental E t' := by
    have h := SchemesCurvesNs820.schemes_curves_prop_lem_1646 Y.D Y.x Y.hD
    rw [← ht'] at h
    exact (transcendental_algebraMap_iff (algebraMap K₁ K).injective).mp
      (Transcendental.of_tower_top E (L := ArtinGaloisStruct462) h)
  have hp' : Polynomial.aeval (IntermediateField.AdjoinSimple.gen ArtinGaloisStruct462 Y.x) p =
      Algebra.trace ArtinGaloisStruct462⟮Y.x⟯ K
        ((algebraMap K₁ K (φ * ψ ^ m) * Polynomial.aeval Y.x q ^ m) ^ i) := by
    rw [hp]
    congr 2
    rw [RingHom.map_mul, RingHom.map_pow, h_step_hyp_25816]
    ring
  have hT := h_step_hyp_29554 E K₁ hff K Y (ψ • d) hadj h_step_hyp_6890 hd' σ m i (φ * ψ ^ m) t' q p hm hi ht' hp'
  have hD : KaehlerDifferential.D E K₁ t = ψ • KaehlerDifferential.D E K₁ t' := by
    obtain ⟨-, ⟨s, hs⟩, hbij⟩ := sk.IsMvpolyPolyExistsPred114 E K₁ hff.1
    obtain ⟨a, ha⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t)
    obtain ⟨b, hb⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t')
    beta_reduce at ha hb
    have matrix_linear_eq_lem_13958 := congrArg d.liftKaehlerDifferential ha
    have artin_galois_le_lem_2990 := congrArg d.liftKaehlerDifferential hb
    simp only [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at matrix_linear_eq_lem_13958 artin_galois_le_lem_2990
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by intro h0; rw [h0, zero_mul] at artin_galois_le_lem_2990; exact h_ne_zero_hyp_1850 artin_galois_le_lem_2990.symm
    have h_step_hyp_52708 : a = (d s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (matrix_linear_eq_lem_13958.trans hdt)
    rw [← ha, ← hb, smul_smul]
    congr 1
    rw [h_step_hyp_52708, hψ, ← artin_galois_le_lem_2990, mul_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ polynomial_rings_eq_lem_496, mul_one]
  have h_le_hyp_88 := sk.val_fld_748 E K₁ hff (σ.comp (algebraMap E ArtinGaloisStruct462)) m t' t φ ψ (by omega) matrix_linear_mem_lem_1702 hD
  rw [h_le_hyp_88] at h_sum_hyp_258
  exact hT.trans h_sum_hyp_258

end Arithmetic2.Parshin.Scheme
