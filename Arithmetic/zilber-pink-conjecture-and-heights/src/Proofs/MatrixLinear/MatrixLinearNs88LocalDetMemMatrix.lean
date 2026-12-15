module
public import Proofs.MatrixLinear.MatrixLinearNs88MatrixLinearEq
public import Proofs.SchemesCurves.CoreArithmeticNs3048MvpolyPolyDeriv
public import Proofs.SchemesCurves.CoreArithmeticNs3048SchemesCurvesIdeal
public import Proofs.SchemesCurves.CoreArithmeticNs3048MvpolyPoly378
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Proofs.PolynomialRings.CoreArithmeticNs3048Matrix40
public import Proofs.SchemesCurves.CoreArithmeticNs3048SchemesCurvesEq

@[expose] public section

noncomputable section

namespace Arithmetic2.MatrixLinearNs88

open MvPolynomial

section Local

variable {K : Type} [Field K] [CharZero K]

private theorem det_mem_of_matrix_lem_20 {κ : Type} [Fintype κ] [DecidableEq κ] (D : Subalgebra ℚ K)
    (M : Matrix κ κ K) (h : ∀ a b, M a b ∈ D) : M.det ∈ D := by
  let M' : Matrix κ κ D := Matrix.of fun a b => ⟨M a b, h a b⟩
  have hM : M = (D.val : D →+* K).mapMatrix M' := by
    ext a b
    rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

private theorem sum_eq_lem_530 {κ : Type} (s : Finset κ) (D : κ → Derivation ℚ K K) (a : K) :
    (∑ k ∈ s, D k) a = ∑ k ∈ s, D k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

omit [CharZero K] in
private theorem det_sum_eq_of_matrix_lem_46 {κ : Type} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ K) (k : κ) (w : κ → K) :
    ∑ j, N.adjugate j k * w j = (N.updateRow k w).det := by
  rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private theorem mvpoly_poly_eq_of_inj_card_lem {A κ : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    [Fintype κ] [DecidableEq κ] (φ : A →ₐ[ℚ] K) (hφ : Function.Injective φ) {v : A} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (x : κ → A) (d : κ → Derivation ℚ K K)
    (hdx : ∀ a j, d a (φ (x j)) = if a = j then 1 else 0)
    (hd : ∀ a h, ∃ b, φ v * d a (φ h) = φ b)
    (matrix_linear_mem_lem_1702 : Algebra.trdeg ℚ A ≤ Fintype.card κ) :
    (aeval fun j => algebraMap A (Localization.Away v) (x j) :
      MvPolynomial κ ℚ →ₐ[ℚ] Localization.Away v).toRingHom.Etale := by
  classical
  have : IsDomain A := hφ.isDomain φ.toRingHom
  have h_step_hyp_6570 : φ v ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176 (hφ (by rw [h0, map_zero]))
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ A).FG)
  let s : Set K := insert (φ v)⁻¹ (φ '' (t : Set A))
  let D := Algebra.adjoin ℚ s
  have h_le_hyp_11274 : (φ v)⁻¹ ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_ne_zero_hyp_396 : ∀ a, φ a ∈ D := by
    intro a
    have ha : a ∈ Algebra.adjoin ℚ (t : Set A) := by rw [ht]; trivial
    have mvpoly_poly_coeff_eq_lem_106 : φ a ∈ (Algebra.adjoin ℚ (t : Set A)).map φ := ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at mvpoly_poly_coeff_eq_lem_106
    exact Algebra.adjoin_mono (Set.subset_insert _ _) mvpoly_poly_coeff_eq_lem_106
  have h_le_hyp_12744 : ∀ a h, d a (φ h) ∈ D := by
    intro a h
    obtain ⟨b, hb⟩ := hd a h
    have : d a (φ h) = (φ v)⁻¹ * φ b := by rw [← hb]; field_simp
    rw [this]
    exact D.mul_mem h_le_hyp_11274 (h_ne_zero_hyp_396 b)
  let ψ : A →ₐ[ℚ] D := φ.codRestrict D h_ne_zero_hyp_396
  have hψ : ∀ a, (ψ a : K) = φ a := fun a => rfl
  have h_step_hyp_34334 : IsUnit (ψ v) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(φ v)⁻¹, h_le_hyp_11274⟩, Subtype.ext (by simp [hψ, h_step_hyp_6570])⟩
  have hunit : ∀ m : Submonoid.powers v, IsUnit (ψ m) := by
    rintro ⟨m, n, rfl⟩
    simpa [map_pow] using h_step_hyp_34334.pow n
  let L : Localization.Away v →ₐ[ℚ] D :=
    IsLocalization.liftAlgHom (M := Submonoid.powers v) (f := ψ) hunit
  have h_inj_hyp_120 : Function.Injective (algebraMap A (Localization.Away v)) :=
    IsLocalization.injective (Localization.Away v) (powers_le_nonZeroDivisors_of_noZeroDivisors core_arithmetic_eq_lem_15176)
  have h_inj_hyp_6 : Function.Injective L := by
    have := (IsLocalization.lift_injective_iff (M := Submonoid.powers v)
      (S := Localization.Away v) (g := ψ.toRingHom) hunit).mpr fun a b =>
        ⟨fun h => congrArg ψ (h_inj_hyp_120 h), fun h => congrArg _ (hφ (congrArg Subtype.val h))⟩
    exact this
  have h_surj_hyp_50 : Function.Surjective L := by
    rintro ⟨z, hz⟩
    obtain ⟨a, n, ha⟩ : ∃ a n, z * φ v ^ n = φ a := by
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with rfl | ⟨b, -, rfl⟩
        · exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ h_step_hyp_6570, map_one]⟩
        · exact ⟨b, 0, by simp⟩
      | algebraMap q => exact ⟨algebraMap ℚ A q, 0, by simp⟩
      | add z w _ _ hz hw =>
        obtain ⟨a, n, ha⟩ := hz
        obtain ⟨b, m, hb⟩ := hw
        exact ⟨a * v ^ m + b * v ^ n, n + m, by
          rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]; ring⟩
      | mul z w _ _ hz hw =>
        obtain ⟨a, n, ha⟩ := hz
        obtain ⟨b, m, hb⟩ := hw
        exact ⟨a * b, n + m, by rw [map_mul, ← ha, ← hb]; ring⟩
    refine ⟨IsLocalization.mk' (Localization.Away v) a (⟨v ^ n, n, rfl⟩ : Submonoid.powers v), ?_⟩
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_mk'_spec]
    apply Subtype.ext
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_mul, hψ, map_pow,
      SubmonoidClass.coe_pow]
    rw [← ha]
    ring
  let e : Localization.Away v ≃ₐ[ℚ] D := AlgEquiv.ofBijective L ⟨h_inj_hyp_6, h_surj_hyp_50⟩
  have : IsDomain (Localization.Away v) := h_inj_hyp_6.isDomain (L : Localization.Away v →+* D)
  let x' : κ → D := fun j => ⟨φ (x j), h_ne_zero_hyp_396 _⟩
  have hM : (Matrix.of fun a j => d a (x' j : K)) = 1 := by
    ext a j
    simp [x', hdx, Matrix.one_apply]
  have hfin : s.Finite := (t.finite_toSet.image _).insert _
  have h_step_hyp_35400 := CoreArithmeticNs3048.mvpoly_poly_prop_of_matrix_det_lem s hfin x' d 1 D.one_mem
    (by rw [hM, Matrix.det_one, one_mul]) (by
      intro z hz i
      rw [hM]
      apply det_mem_of_matrix_lem_20
      intro a b
      rw [Matrix.updateCol_apply]
      split_ifs
      · rcases hz with rfl | ⟨b', -, rfl⟩
        · rw [Derivation.leibniz_inv, smul_eq_mul]
          exact D.mul_mem (D.neg_mem (D.pow_mem h_le_hyp_11274 2)) (h_le_hyp_12744 a v)
        · exact h_le_hyp_12744 a b'
      · rw [Matrix.one_apply]
        split_ifs
        · exact D.one_mem
        · exact D.zero_mem) (by
      have : FaithfulSMul ℚ A :=
        (faithfulSMul_iff_algebraMap_injective ℚ A).mpr (algebraMap ℚ A).injective
      have : FaithfulSMul A (Localization.Away v) :=
        (faithfulSMul_iff_algebraMap_injective A _).mpr h_inj_hyp_120
      have := IsLocalization.isAlgebraic (Localization.Away v) (Submonoid.powers v)
      have h2 := trdeg_add_eq (A := Localization.Away v) ℚ A
      have h3 : Algebra.trdeg A (Localization.Away v) = 0 := trdeg_eq_zero
      rw [h3, add_zero] at h2
      rw [← e.trdeg_eq, ← h2]
      exact matrix_linear_mem_lem_1702)
  have hcomp : (aeval fun j => algebraMap A (Localization.Away v) (x j) :
      MvPolynomial κ ℚ →ₐ[ℚ] Localization.Away v) = (e.symm : D →ₐ[ℚ] _).comp (aeval x') := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [aeval_X, AlgHom.comp_apply]
    show _ = e.symm (x' j)
    rw [eq_comm, AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    change φ (x j) = ((IsLocalization.lift (M := Submonoid.powers v) (g := ψ.toRingHom) hunit
      (algebraMap A (Localization.Away v) (x j)) : D) : K)
    rw [IsLocalization.lift_eq]
    rfl
  rw [hcomp]
  exact RingHom.Etale.stableUnderComposition _ _ h_step_hyp_35400 (RingHom.Etale.of_bijective e.symm.bijective)

end Local

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem SchemesCurvesNs168.schemes_curves_prop_of_ideal_lem_278 [Algebra ℚ B] [CharZero K] [Algebra.FiniteType ℚ B] [FaithfulSMul B K]
    [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : SchemesCurvesNs168 B ν g y) (c : ι) {σ Φ : Type} [Fintype σ]
    [DecidableEq σ] (f : Φ → σ → B) (W : Φ → B) (hW : Ideal.span (Set.range W) = ⊤)
    (E : Φ → σ → Derivation ℚ K K)
    (h_step_hyp_48128 : ∀ l i j, E l i (algebraMap B K (f l j)) = if i = j then algebraMap B K (W l) else 0)
    (h_eq_hyp_3718 : ∀ l i b, E l i (algebraMap B K b) ∈ (algebraMap B K).range)
    (h_closed_hyp_24 : ∀ l i a, E l i (y a / y c) ∈ artin_galois_eq_lem_7100 B y c)
    (h_step_hyp_23630 : Algebra.trdeg ℚ B ≤ Fintype.card σ) (htc : Algebra.trdeg B (artin_galois_eq_lem_7100 B y c) ≤ g) :
    Algebra.Smooth B (artin_galois_eq_lem_7100 B y c) ∧ P.IsDerivSumEqZeroPred c := by
  classical
  have hBK : Function.Injective (algebraMap B K) := FaithfulSMul.algebraMap_injective B K
  have : IsDomain B := hBK.isDomain _
  have : Algebra.FiniteType ℚ (artin_galois_eq_lem_7100 B y c) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hBC : Function.Injective (algebraMap B (artin_galois_eq_lem_7100 B y c)) := fun a b h =>
    hBK (by simpa using congrArg Subtype.val h)
  have h_step_hyp_22614 : ∀ l i {h : K}, h ∈ artin_galois_eq_lem_7100 B y c → E l i h ∈ artin_galois_eq_lem_7100 B y c := by
    intro l i h hh
    change h ∈ Algebra.adjoin B _ at hh
    induction hh using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact h_closed_hyp_24 l i a
    | algebraMap b =>
      obtain ⟨b', hb'⟩ := h_eq_hyp_3718 l i b
      rw [← hb']
      exact Subalgebra.algebraMap_mem _ b'
    | add z w _ _ hz hw =>
      rw [map_add]
      exact add_mem hz hw
    | mul z w hz' hw' hz hw =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hz' hw) (mul_mem hw' hz)
  have hR : ∀ l : {l // W l ≠ 0}, (aeval fun i => algebraMap B (Localization.Away (W l.1)) (f l.1 i) :
      MvPolynomial σ ℚ →ₐ[ℚ] Localization.Away (W l.1)).toRingHom.Etale := by
    rintro ⟨l, hl⟩
    have h_eq_hyp_8676 : algebraMap B K (W l) ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ hBK]
    refine mvpoly_poly_eq_of_inj_card_lem (IsScalarTower.toAlgHom ℚ B K) hBK hl (f l)
      (fun i => (algebraMap B K (W l))⁻¹ • E l i) ?_ ?_ h_step_hyp_23630
    · intro i j
      simp only [Derivation.smul_apply, IsScalarTower.coe_toAlgHom', h_step_hyp_48128, smul_eq_mul]
      split_ifs <;> simp [h_eq_hyp_8676]
    · intro i h
      obtain ⟨b, hb⟩ := h_eq_hyp_3718 l i h
      refine ⟨b, ?_⟩
      simp only [Derivation.smul_apply, IsScalarTower.coe_toAlgHom', smul_eq_mul]
      rw [hb]
      field_simp
  have h_ideal_hyp_112 : Ideal.span (Set.range fun l : {l // W l ≠ 0} => W l.1) = ⊤ := by
    rw [eq_top_iff, ← hW, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : W l = 0
    · rw [hl]
      exact (Ideal.span _).zero_mem
    · exact Ideal.subset_span ⟨⟨l, hl⟩, rfl⟩
  have core_arithmetic_eq_lem_1284 : (1 : B) ∈ (Ideal.span (Set.range fun l : {l // W l ≠ 0} => W l.1)).radical := by
    rw [h_ideal_hyp_112]
    exact Ideal.le_radical Submodule.mem_top
  have h_step_hyp_48720 : Algebra.trdeg ℚ (artin_galois_eq_lem_7100 B y c) ≤ Fintype.card (σ ⊕ Fin g) := by
    have : FaithfulSMul ℚ B :=
      (faithfulSMul_iff_algebraMap_injective ℚ B).mpr (algebraMap ℚ B).injective
    have : FaithfulSMul B (artin_galois_eq_lem_7100 B y c) := (faithfulSMul_iff_algebraMap_injective B _).mpr hBC
    rw [← trdeg_add_eq (A := artin_galois_eq_lem_7100 B y c) ℚ B, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact add_le_add h_step_hyp_23630 htc
  have key : ∀ I : Fin g → ι, P.matrixDetDerivDef c I ≠ 0 →
      (aeval fun k => algebraMap (artin_galois_eq_lem_7100 B y c)
        (Localization.Away (⟨P.matrixDetDerivDef c I, P.ideal_ne_zero_lem_30 hy c I⟩ : artin_galois_eq_lem_7100 B y c))
        ⟨y (I k) / y c, submodule_abs_mem_lem_46 y (I k) c⟩ :
        MvPolynomial (Fin g) B →ₐ[B] _).toRingHom.Etale := by
    intro I matrix_eq_zero_lem_168
    let J := P.matrixDetDerivDef c I
    let u : artin_galois_eq_lem_7100 B y c := ⟨J, P.ideal_ne_zero_lem_30 hy c I⟩
    let matrixLinearDef_1328 : Fin g → artin_galois_eq_lem_7100 B y c := fun k => ⟨y (I k) / y c, submodule_abs_mem_lem_46 y (I k) c⟩
    let N : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => P.deriv j (y (I i) / y c)
    have h_le_hyp_5780 : J = P.volume * N.det := rfl
    let Δ : Fin g → K → K := fun k h => P.volume * (N.updateRow k fun j => P.deriv j h).det
    have hΔ : ∀ k {h : K}, h ∈ artin_galois_eq_lem_7100 B y c → Δ k h ∈ artin_galois_eq_lem_7100 B y c := by
      intro k h hh
      have := P.matrix_det_deriv_mem_lem hy (f := Function.update (fun i => y (I i) / y c) k h)
        (fun i => by
          rcases eq_or_ne i k with rfl | hik
          · simpa using hh
          · simpa [Function.update_of_ne hik] using submodule_abs_mem_lem_46 y (I i) c)
      convert this using 3
      ext i j
      rcases eq_or_ne i k with rfl | hik
      · simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hik, Function.update_of_ne hik, N]
    let δ : Fin g → Derivation ℚ K K := fun k =>
      J⁻¹ • ∑ j, (P.volume * N.adjugate j k) • (P.deriv j).restrictScalars ℚ
    have hδ : ∀ k h, δ k h = J⁻¹ * Δ k h := by
      intro k h
      simp only [δ, Δ]
      simp
      left
      rw [← det_sum_eq_of_matrix_lem_46, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h_step_hyp_56482 : ∀ k b, δ k (algebraMap B K b) = 0 := by
      intro k b
      simp [δ]
    have h_step_hyp_14206 : ∀ k k', δ k (y (I k') / y c) = if k = k' then 1 else 0 := by
      intro k k'
      rw [hδ]
      have artin_galois_le_lem_3434 : (fun j => P.deriv j (y (I k') / y c)) = N k' := rfl
      simp only [Δ, artin_galois_le_lem_3434]
      split_ifs with h_le_hyp_916
      · subst h_le_hyp_916
        rw [Matrix.updateRow_eq_self, ← h_le_hyp_5780]
        exact inv_mul_cancel₀ matrix_eq_zero_lem_168
      · rw [Matrix.det_zero_of_row_eq h_le_hyp_916 (by
          rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm h_le_hyp_916)])]
        simp
    have hC : ∀ l : {l // W l ≠ 0}, (aeval fun i => algebraMap (artin_galois_eq_lem_7100 B y c)
        (Localization.Away (algebraMap B (artin_galois_eq_lem_7100 B y c) (W l.1) * u))
        (Sum.elim (fun i => algebraMap B (artin_galois_eq_lem_7100 B y c) (f l.1 i)) matrixLinearDef_1328 i) :
        MvPolynomial (σ ⊕ Fin g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
      rintro ⟨l, hl⟩
      have h_eq_hyp_8676 : algebraMap B K (W l) ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ hBK]
      let E' : σ → Derivation ℚ K K := fun i =>
        (algebraMap B K (W l))⁻¹ • (E l i - ∑ k, E l i (y (I k) / y c) • δ k)
      have hφ : ∀ z : artin_galois_eq_lem_7100 B y c, IsScalarTower.toAlgHom ℚ (artin_galois_eq_lem_7100 B y c) K z = z := fun z => rfl
      have core_arithmetic_eq_lem_15176 : algebraMap B (artin_galois_eq_lem_7100 B y c) (W l) * u ≠ 0 := by
        intro h0
        have := congrArg Subtype.val h0
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_zero] at this
        exact mul_ne_zero h_eq_hyp_8676 matrix_eq_zero_lem_168 this
      refine mvpoly_poly_eq_of_inj_card_lem (IsScalarTower.toAlgHom ℚ (artin_galois_eq_lem_7100 B y c) K) Subtype.val_injective core_arithmetic_eq_lem_15176
        (Sum.elim (fun i => algebraMap B (artin_galois_eq_lem_7100 B y c) (f l i)) matrixLinearDef_1328) (Sum.elim E' δ) ?_ ?_ h_step_hyp_48720
      · intro a j
        rcases a with i | k <;> rcases j with j | k'
        · simp only [Sum.elim_inl, hφ, Subalgebra.coe_algebraMap, E', Derivation.smul_apply,
            Derivation.sub_apply, h_step_hyp_48128, sum_eq_lem_530, Derivation.smul_apply,
            h_step_hyp_56482, smul_eq_mul, mul_zero, Finset.sum_const_zero, sub_zero, Sum.inl.injEq]
          split_ifs <;> simp [h_eq_hyp_8676]
        · simp only [Sum.elim_inl, Sum.elim_inr, hφ, E', matrixLinearDef_1328, Derivation.smul_apply,
            Derivation.sub_apply, sum_eq_lem_530, Derivation.smul_apply,
            h_step_hyp_14206, smul_eq_mul, mul_ite, mul_one, mul_zero, reduceCtorEq, ite_false]
          simp [Finset.sum_ite_eq']
        · simp [hφ, h_step_hyp_56482]
        · simp [hφ, matrixLinearDef_1328, h_step_hyp_14206]
      · intro a h
        rcases a with i | k
        · refine ⟨u * ⟨E l i h, h_step_hyp_22614 l i h.2⟩ - ∑ k, ⟨E l i (y (I k) / y c),
            h_step_hyp_22614 l i (submodule_abs_mem_lem_46 y (I k) c)⟩ * ⟨Δ k h, hΔ k h.2⟩, ?_⟩
          have hs : ∑ k, E l i (y (I k) / y c) * (J⁻¹ * Δ k h) =
              J⁻¹ * ∑ k, E l i (y (I k) / y c) * Δ k h := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          simp only [Sum.elim_inl, hφ, E', Derivation.smul_apply, Derivation.sub_apply,
            sum_eq_lem_530, Derivation.smul_apply, smul_eq_mul, hδ,
            Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
            AddSubmonoidClass.coe_finsetSum, hs, u]
          generalize ∑ k, E l i (y (I k) / y c) * Δ k h = S
          field_simp
          rw [mul_sub, mul_div_cancel₀ _ matrix_eq_zero_lem_168]
        · refine ⟨algebraMap B (artin_galois_eq_lem_7100 B y c) (W l) * ⟨Δ k h, hΔ k h.2⟩, ?_⟩
          simp only [Sum.elim_inr, hφ, hδ, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, u]
          field_simp
          exact mul_div_cancel_left₀ _ matrix_eq_zero_lem_168
    have hfr := CoreArithmeticNs3048.schemes_curves_prop_of_mvpoly_poly_lem_36 (A := ℚ) (1 : B)
      (fun l : {l // W l ≠ 0} => W l.1) core_arithmetic_eq_lem_1284 (fun l => f l.1) u matrixLinearDef_1328 hR hC
    rw [map_one, one_mul] at hfr
    exact hfr
  let U : {I : Fin g → ι // P.matrixDetDerivDef c I ≠ 0} → artin_galois_eq_lem_7100 B y c := fun I =>
    ⟨P.matrixDetDerivDef c I.1, P.ideal_ne_zero_lem_30 hy c I.1⟩
  have hU : Ideal.span (Set.range U) = ⊤ := by
    rw [eq_top_iff, ← P.ideal_eq_lem_202 hy c, Ideal.span_le]
    rintro _ ⟨I, rfl⟩
    by_cases hI : P.matrixDetDerivDef c I = 0
    · have h0 : (⟨P.matrixDetDerivDef c I, P.ideal_ne_zero_lem_30 hy c I⟩ : artin_galois_eq_lem_7100 B y c) = 0 := Subtype.ext hI
      simp only [h0]
      exact (Ideal.span _).zero_mem
    · exact Ideal.subset_span ⟨⟨I, hI⟩, rfl⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ I, Algebra.Smooth B (Localization.Away (U I)) := fun I =>
    CoreArithmeticNs3048.schemes_curves_prop_of_mvpoly_poly_lem_82 _ (key I.1 I.2)
  have hsmooth : Algebra.Smooth B (artin_galois_eq_lem_7100 B y c) := by
    have h_eq_hyp_7920 := CoreArithmeticNs3048.schemes_curves_prop_of_ideal_lem_82 (A := B) U 1
      (by rw [hU]; exact Ideal.le_radical Submodule.mem_top) polynomial_rings_eq_of_mvpoly_poly_lem_560
    have e : artin_galois_eq_lem_7100 B y c ≃ₐ[artin_galois_eq_lem_7100 B y c] Localization.Away (1 : artin_galois_eq_lem_7100 B y c) :=
      IsLocalization.atUnits (artin_galois_eq_lem_7100 B y c) (Submonoid.powers 1) (by simp)
    exact Algebra.Smooth.of_equiv (e.restrictScalars B).symm
  refine ⟨hsmooth, ?_⟩
  intro m a b hab
  obtain ⟨⟨I, hI⟩⟩ : Nonempty {I : Fin g → ι // P.matrixDetDerivDef c I ≠ 0} := by
    by_contra coeff_ne_zero_of_val_lem
    rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
    rw [Set.range_eq_empty U, Ideal.span_empty] at hU
    exact bot_ne_top hU
  have hN : (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det ≠ 0 := right_ne_zero_of_mul hI
  refine CoreArithmeticNs3048.schemes_curves_eq_zero_of_mvpoly_poly_lem_20 (H := K) Subtype.val_injective
    (fun k => (⟨y (I k) / y c, submodule_abs_mem_lem_46 y (I k) c⟩ : artin_galois_eq_lem_7100 B y c))
    ⟨P.matrixDetDerivDef c I, P.ideal_ne_zero_lem_30 hy c I⟩ (fun h => hI (congrArg Subtype.val h)) (key I hI)
    (fun j => (P.deriv j).compAlgebraMap (artin_galois_eq_lem_7100 B y c)) ?_ _ ?_
  · have hT : (Matrix.of fun a j => (P.deriv a).compAlgebraMap (artin_galois_eq_lem_7100 B y c)
        (⟨y (I j) / y c, submodule_abs_mem_lem_46 y (I j) c⟩ : artin_galois_eq_lem_7100 B y c)) =
        (Matrix.of fun i j => P.deriv j (y (I i) / y c)).transpose := by
      ext
      rfl
    rw [hT, Matrix.det_transpose]
    exact hN
  · intro j
    simpa [map_sum, Algebra.smul_def] using hab j

end Arithmetic2.MatrixLinearNs88
