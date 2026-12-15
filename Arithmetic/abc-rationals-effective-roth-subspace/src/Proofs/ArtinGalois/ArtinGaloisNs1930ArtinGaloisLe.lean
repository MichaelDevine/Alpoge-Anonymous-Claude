import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430
import Proofs.ArtinGalois.ArtinGaloisNs84PolyDerivMem
import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEqPart11
import Proofs.ArtinGalois.ArtinGaloisNs84GeneratorArtinGaloisDvd

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private theorem artin_galois_le_lem_1342 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] [ArtinGaloisNs1868.V.CoreArithmeticNs2252 AlgebraicNumbers Ω] {t : Ω}
    (ht : Transcendental AlgebraicNumbers t) (v : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω) (core_arithmetic_eq_lem_15176 : 0 ≤ v.nat_deg_exists_lem t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω, 0 ≤ P.nat_deg_exists_lem t → 0 ≤ P.nat_deg_exists_lem T := by
  classical
  set E : ArtinGaloisNs1868.V.CoreArithmeticNs1746 AlgebraicNumbers Ω := (2 * ArtinGaloisNs1868.V.genus AlgebraicNumbers Ω + 1) • (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers t)⁻ with h_step_hyp_57566
  have h_step_hyp_4904 : ∀ P : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω, 0 ≤ P.nat_deg_exists_lem t → E P = 0 := fun P hP => by
    have h1 : (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers t)⁻ P = (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers t P)⁻ := rfl
    rw [h_step_hyp_57566, Finsupp.smul_apply, h1, ArtinGaloisNs1868.V.supp_eq_lem_4, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (ArtinGaloisNs1868.V.genus AlgebraicNumbers Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := ArtinGaloisNs1868.V.finrank_deg_eq_lem_2 (k := AlgebraicNumbers) ht
    have : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω := ArtinGaloisNs1868.V.separable_exists_lem_6 ht
    have h2 : 0 < finrank AlgebraicNumbers⟮t⟯ Ω := finrank_pos
    rw [h_step_hyp_57566, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := ExplicitBounds.ArtinGaloisNs84.artin_galois_eq_of_deg_lem_4 hE v v
  have h3 := (ArtinGaloisNs1868.V.matrix_linear_le_lem_1152 E v).2
  have hnle : ¬ ArtinGaloisNs1868.V.matrixDef_200 (E - ArtinGaloisNs1868.V.IsConvexMeasureExistsPred2 v) ≤ ArtinGaloisNs1868.V.matrixDef_200 (E - ArtinGaloisNs1868.V.IsConvexMeasureExistsPred2 v - ArtinGaloisNs1868.V.IsConvexMeasureExistsPred2 v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [ArtinGaloisNs1868.V.tensorLiouvilleDef_12] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [ArtinGaloisNs1868.V.matrix_linear_eq_lem_12646 hT hT', Finsupp.sub_apply, h_step_hyp_4904 v core_arithmetic_eq_lem_15176, Finsupp.single_eq_same]
    rfl
  · have h_ne_zero_hyp_1558 : T ∈ ArtinGaloisNs1868.V.matrixDef_200 E :=
      ArtinGaloisNs1868.V.artin_galois_le_lem_3462 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := ArtinGaloisNs1868.V.artin_galois_iff_lem_392.1 h_ne_zero_hyp_1558 P
    rw [h_step_hyp_4904 P hP, WithZero.exp_zero] at this
    exact (ArtinGaloisNs1868.V.CoreArithmeticNs226.val_eq_zero_lem_16 P T).2 this

theorem artin_galois_eq_lem_5300 : ArtinGaloisNs3092 := by
  intro K _ _ δ Λ M i Ω _ _ IsNormLePred22 y v b e hgen val_fld_1804 matrix_linear_eq_lem_6442
  classical
  have : ArtinGaloisNs1868.V.CoreArithmeticNs2252 AlgebraicNumbers Ω := ⟨⟨IsNormLePred22.t, IsNormLePred22.transcendental, IsNormLePred22.finite⟩⟩
  have : FiniteDimensional AlgebraicNumbers⟮IsNormLePred22.t⟯ Ω := IsNormLePred22.finite
  have ht : ExplicitBounds.ArtinGaloisNs84.IsDerivCoeffExistsPred2 AlgebraicNumbers IsNormLePred22.t := ⟨IsNormLePred22.transcendental, inferInstance⟩
  let w : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω := v
  set ψ : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : AlgebraicNumbers[X][X] →+* Ω := eval₂RingHom (aeval IsNormLePred22.t).toRingHom y with matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_step_hyp_40776 : (aeval IsNormLePred22.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) IsNormLePred22.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have zmodDef_48 : ∀ P, value_2 ((algebraMap AlgebraicNumbers Ω).comp i) IsNormLePred22.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, coe_eval₂RingHom, eval₂_map, h_step_hyp_40776]
    rfl
  set mvpoly_poly_eq_zero_of_prime_val_lem : AlgebraicNumbers[X][X] := M.g.map (mapRingHom ψ) with hgk
  set MatrixLinearNs2220 : AlgebraicNumbers[X][X] := M.B.map (mapRingHom ψ) with h_sum_hyp_130
  set h_step_hyp_24920 : AlgebraicNumbers[X] := M.Δ.map ψ with h_step_hyp_4512
  set h_step_hyp_23156 : Ω := aeval IsNormLePred22.t h_step_hyp_24920 with h_step_hyp_18922
  have hgm : mvpoly_poly_eq_zero_of_prime_val_lem.Monic := M.monic.map _
  have hN : mvpoly_poly_eq_zero_of_prime_val_lem.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev mvpoly_poly_eq_zero_of_prime_val_lem = 0 := by rw [← zmodDef_48]; exact hgen.1
  have h_eq_hyp_8762 : ∀ q : AlgebraicNumbers[X], ev (C q) = aeval IsNormLePred22.t q := fun q => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, coe_eval₂RingHom, eval₂_C]; rfl
  have h_step_hyp_23810 : value_2 ((algebraMap AlgebraicNumbers Ω).comp i) IsNormLePred22.t y (.C M.Δ) = h_step_hyp_23156 := by
    rw [zmodDef_48, Polynomial.map_C, h_eq_hyp_8762]; rfl
  have h_step_hyp_22856 : h_step_hyp_23156 = ev MatrixLinearNs2220 * ev (derivative mvpoly_poly_eq_zero_of_prime_val_lem) := by
    obtain ⟨Q, hQ⟩ := M.artin_galois_eq_lem_1140
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← h_sum_hyp_130, h_eq_hyp_8762, sub_eq_zero] at this
    rw [this]
    rfl
  have h_inj_hyp_124 : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have h_ne_zero_hyp_440 : h_step_hyp_24920 ≠ 0 := (Polynomial.map_ne_zero_iff h_inj_hyp_124).2 M.ne_zero
  have h_ne_zero_hyp_222 : h_step_hyp_23156 ≠ 0 := fun h => IsNormLePred22.transcendental ⟨h_step_hyp_24920, h_ne_zero_hyp_440, h⟩
  have h_step_hyp_7018 : IsIntegral (Algebra.adjoin AlgebraicNumbers {IsNormLePred22.t}) y := by
    let ρ : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {IsNormLePred22.t} :=
      (aeval (⟨IsNormLePred22.t, Algebra.self_mem_adjoin_singleton AlgebraicNumbers IsNormLePred22.t⟩ :
          Algebra.adjoin AlgebraicNumbers {IsNormLePred22.t})).toRingHom
    refine ⟨mvpoly_poly_eq_zero_of_prime_val_lem.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin AlgebraicNumbers {IsNormLePred22.t}) Ω).comp ρ = (aeval IsNormLePred22.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (ExplicitBounds.ArtinGaloisNs84.witt_subspace_iff_lem ht y).1 h_step_hyp_7018
  have hvt : w.1 IsNormLePred22.t ≤ 1 := by
    have h1 : w.1 (IsNormLePred22.t - algebraMap AlgebraicNumbers Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, val_fld_1804.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (ArtinGaloisNs1868.V.abs_le_lem_1042 w b)
  have hvy : w.1 y ≤ 1 := (ArtinGaloisNs1868.V.CoreArithmeticNs226.val_eq_zero_lem_16 w y).1 (hy w ((ArtinGaloisNs1868.V.CoreArithmeticNs226.val_eq_zero_lem_16 w _).2 hvt))
  obtain ⟨T, h_val_lt_hyp_40, h_val_eq_hyp⟩ := artin_galois_le_lem_1342 IsNormLePred22.transcendental w
      ((ArtinGaloisNs1868.V.CoreArithmeticNs226.val_eq_zero_lem_16 w _).2 hvt)
  let L := AlgebraicNumbers⟮IsNormLePred22.t⟯
  let val_fld_2806 : AlgebraicNumbers[X] →+* L := (aeval (AdjoinSimple.gen AlgebraicNumbers IsNormLePred22.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp val_fld_2806 = (aeval IsNormLePred22.t).toRingHom := RingHom.ext fun q => by
    simp [val_fld_2806, ← aeval_algebraMap_apply]
  set gt : L[X] := mvpoly_poly_eq_zero_of_prime_val_lem.map val_fld_2806 with hgt
  have h_poly_hyp_84 : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have h_step_hyp_18522 : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective AlgebraicNumbers
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have artin_galois_exists_of_submodule_matrix_lem : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map val_fld_2806)
      (minpoly.dvd L y h_poly_hyp_84) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, h_step_hyp_18522,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative mvpoly_poly_eq_zero_of_prime_val_lem) := by
    rw [artin_galois_exists_of_submodule_matrix_lem, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := ExplicitBounds.ArtinGaloisNs84.poly_deriv_mem_lem_4 ht hy hgen.2.1 T h_val_eq_hyp
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin AlgebraicNumbers {IsNormLePred22.t, y}, ∃ F : AlgebraicNumbers[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [h_eq_hyp_8762, aeval_X]⟩
      · exact ⟨X, by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [h_eq_hyp_8762, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨artinGaloisDef_144, hF0⟩ := hrep _ hE
  have hP : h_step_hyp_23156 * T = ev (MatrixLinearNs2220 * artinGaloisDef_144) := by rw [map_mul, hF0, h_step_hyp_22856]; ring
  have h_step_hyp_11932 : ∀ F : AlgebraicNumbers[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (ArtinGaloisNs1868.V.artin_galois_exists_lem_860 w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : AlgebraicNumbers[X][X], ev F ∈ Algebra.adjoin AlgebraicNumbers {IsNormLePred22.t, y} := fun F => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton AlgebraicNumbers IsNormLePred22.t)
    · exact Algebra.subset_adjoin (by simp)
  have h_step_hyp_30152 : w.nat_deg_exists_lem (IsNormLePred22.t - algebraMap AlgebraicNumbers Ω b) = e := by
    rw [ArtinGaloisNs1868.V.matrix_linear_eq_lem_5016 (n := -(e : ℤ)) val_fld_1804.2, neg_neg]
  have h_step_hyp_11818 : w.nat_deg_exists_lem T = 1 := by rw [ArtinGaloisNs1868.V.matrix_linear_eq_lem_5016 h_val_lt_hyp_40, neg_neg]
  have val_fld_2864 : T ≠ 0 := fun h => by simp [h, ArtinGaloisNs1868.V.CoreArithmeticNs226.nat_deg_exists_lem] at h_step_hyp_11818
  have h_step_hyp_30862 : h_step_hyp_24920.eval b = 0 := by
    by_contra polynomial_rings_eq_lem_496
    set CombinatoricsGraphNs140 := ExplicitBounds.ArtinGaloisNs84.matrixLinearDef_196 AlgebraicNumbers w.u with hDz
    have h_abs_le_hyp_96 : w.1 h_step_hyp_23156 = 1 := by
      have h_exists_hyp_268 := modByMonic_add_div h_step_hyp_24920 (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at h_exists_hyp_268
      have hsplit : h_step_hyp_23156 = algebraMap AlgebraicNumbers Ω (h_step_hyp_24920.eval b) +
          (IsNormLePred22.t - algebraMap AlgebraicNumbers Ω b) * aeval IsNormLePred22.t (h_step_hyp_24920 /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [h_step_hyp_18922, ← h_exists_hyp_268]
        simp
      have h1 : w.1 (algebraMap AlgebraicNumbers Ω (h_step_hyp_24920.eval b)) = 1 := w.2.2 _ polynomial_rings_eq_lem_496
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, val_fld_1804.2]
      refine (mul_le_of_le_one_right' (ArtinGaloisNs1868.V.artin_galois_exists_lem_860 w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_step_hyp_24056 : w.1 (CombinatoricsGraphNs140 IsNormLePred22.t) < 1 := by
      have h0 : IsNormLePred22.t - algebraMap AlgebraicNumbers Ω b ≠ 0 := fun h => by
        have := val_fld_1804.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := ExplicitBounds.ArtinGaloisNs84.artin_galois_le_lem_3214 w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, h_step_hyp_30152] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_step_hyp_14018 : ∀ q : AlgebraicNumbers[X], w.1 (CombinatoricsGraphNs140 (aeval IsNormLePred22.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (ArtinGaloisNs1868.V.artin_galois_exists_lem_860 w hvt _)).trans_lt h_step_hyp_24056
    have h_step_hyp_13630 : w.1 (CombinatoricsGraphNs140 y) < 1 := by
      have hd := ExplicitBounds.ArtinGaloisNs84.deriv_coeff_nat_deg_mem_lem_2 CombinatoricsGraphNs140 gt y
      rw [h_poly_hyp_84, map_zero, zero_sub, ← artin_galois_exists_of_submodule_matrix_lem, hgy, artin_galois_exists_of_submodule_matrix_lem] at hd
      have hsum : w.1 (ev (derivative mvpoly_poly_eq_zero_of_prime_val_lem) * CombinatoricsGraphNs140 y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval IsNormLePred22.t (mvpoly_poly_eq_zero_of_prime_val_lem.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (mvpoly_poly_eq_zero_of_prime_val_lem.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (h_step_hyp_14018 _)
      have : w.1 (h_step_hyp_23156 * CombinatoricsGraphNs140 y) < 1 := by
        rw [h_step_hyp_22856, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (h_step_hyp_11932 _)).trans_lt hsum
      rwa [map_mul, h_abs_le_hyp_96, one_mul] at this
    let S : Subalgebra AlgebraicNumbers Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (CombinatoricsGraphNs140 f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨ArtinGaloisNs1868.V.abs_le_lem_1042 w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have h_step_hyp_146 : Algebra.adjoin AlgebraicNumbers {IsNormLePred22.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, h_step_hyp_24056⟩
      · exact ⟨hvy, h_step_hyp_13630⟩)
    have h_step_hyp_36616 := h_step_hyp_146 (hmem (MatrixLinearNs2220 * artinGaloisDef_144))
    have h_le_hyp_11266 : h_step_hyp_23156 ∈ S := by rw [h_step_hyp_18922, ← h_eq_hyp_8762]; exact h_step_hyp_146 (hmem _)
    rw [← hP] at h_step_hyp_36616
    have h_step_hyp_27566 : w.1 (CombinatoricsGraphNs140 T) = 1 := by
      obtain ⟨h1, h2⟩ := ExplicitBounds.ArtinGaloisNs84.artin_galois_ne_zero_lem_544 w val_fld_2864
          (by rw [h_step_hyp_11818, Int.cast_one]; exact one_ne_zero)
      rw [ArtinGaloisNs1868.V.CoreArithmeticNs226.sum_eq_zero_lem_206 w h1, h2, h_step_hyp_11818, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * CombinatoricsGraphNs140 h_step_hyp_23156) < w.1 (h_step_hyp_23156 * CombinatoricsGraphNs140 T) := by
      rw [map_mul, map_mul, h_abs_le_hyp_96, h_step_hyp_27566, one_mul]
      have val_fld_5822 : w.1 T ≤ 1 := by rw [h_val_lt_hyp_40, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' val_fld_5822).trans_lt h_le_hyp_11266.2
    have := h_step_hyp_36616.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      h_abs_le_hyp_96, h_step_hyp_27566, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [value_2, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact h_step_hyp_30862
  set W : AlgebraicNumbers[X] := h_step_hyp_24920 * (X - Polynomial.C b) with hW
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := mul_ne_zero h_ne_zero_hyp_440 (X_sub_C_ne_zero b)
  have h_tot_deg_le_hyp : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul h_ne_zero_hyp_440 (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : h_step_hyp_24920.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have h_prod_eq_hyp_8 : aeval IsNormLePred22.t W = h_step_hyp_23156 * (IsNormLePred22.t - algebraMap AlgebraicNumbers Ω b) := by simp [hW, h_step_hyp_18922]
  set R := (MatrixLinearNs2220 * artinGaloisDef_144) %ₘ mvpoly_poly_eq_zero_of_prime_val_lem with hR
  have h_step_hyp_34052 : mvpoly_poly_eq_zero_of_prime_val_lem ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have h_deg_hyp_20 : R.natDegree < mvpoly_poly_eq_zero_of_prime_val_lem.natDegree := natDegree_modByMonic_lt _ hgm h_step_hyp_34052
  have h_eq_hyp_6288 : ev (MatrixLinearNs2220 * artinGaloisDef_144) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (MatrixLinearNs2220 * artinGaloisDef_144) mvpoly_poly_eq_zero_of_prime_val_lem]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range mvpoly_poly_eq_zero_of_prime_val_lem.natDegree, aeval IsNormLePred22.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range mvpoly_poly_eq_zero_of_prime_val_lem.natDegree, aeval IsNormLePred22.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval IsNormLePred22.t W * h := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, coe_eval₂RingHom, eval₂_eq_sum_range' _ h_deg_hyp_20, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have h_deriv_eq_hyp_24 : s / h_step_hyp_23156 = T + -((IsNormLePred22.t - algebraMap AlgebraicNumbers Ω b) * h) := by
    have h1 : h_step_hyp_23156 * T = s + h_step_hyp_23156 * (IsNormLePred22.t - algebraMap AlgebraicNumbers Ω b) * h := by rw [hP, h_eq_hyp_6288, hsplit, h_prod_eq_hyp_8]
    rw [div_eq_iff h_ne_zero_hyp_222]
    linear_combination (-1 : Ω) * h1
  have h_step_hyp_46954 : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (ArtinGaloisNs1868.V.artin_galois_exists_lem_860 w hvt _) (pow_le_one' hvy _)
  have artin_galois_eq_lem_4258 : w.1 (s / h_step_hyp_23156) = exp (-1) := by
    rw [h_deriv_eq_hyp_24, w.1.map_add_eq_of_lt_left, h_val_lt_hyp_40]
    rw [Valuation.map_neg, map_mul, show w.1 (IsNormLePred22.t - _) = v.1 _ from rfl, val_fld_1804.2, h_val_lt_hyp_40]
    refine (mul_le_of_le_one_right' h_step_hyp_46954).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have h_mem_hyp_3808 : s ∈ Submodule.span AlgebraicNumbers
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => IsNormLePred22.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have h_lt_hyp_1978 : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have IsPolyCoeffNatDegLePred6 : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ h_prod_ne_zero_hyp_6)).trans_le h_tot_deg_le_hyp
    rw [aeval_eq_sum_range' IsPolyCoeffNatDegLePred6, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, h_lt_hyp_1978⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicNumbers).1 h_mem_hyp_3808
  refine ⟨c, ?_⟩
  rw [hc, h_step_hyp_23810]
  exact artin_galois_eq_lem_4258

end ExplicitBounds.ArtinGaloisNs1930
