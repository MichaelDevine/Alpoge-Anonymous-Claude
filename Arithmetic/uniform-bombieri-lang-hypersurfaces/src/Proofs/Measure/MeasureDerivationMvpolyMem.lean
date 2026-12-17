module
public import Proofs.Measure.MeasureDerivationMvpolyEq
public import Proofs.Derivation.DerivationKaehlerMvpolyEq
public import Proofs.MvPolynomial.MvpolyIdealLocalization7
public import Proofs.Kaehler.KaehlerMvpolyIdeal2
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Proofs.Derivation.DerivationMvpolyMatrix33
public import Proofs.Derivation.DerivationKaehlerMvpolyEqZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs256

open MvPolynomial

section Local

variable {K : Type} [Field K] [CharZero K]

private theorem det_mem_of_matrix_lem_4 {κ : Type} [Fintype κ] [DecidableEq κ] (D : Subalgebra ℚ K)
    (M : Matrix κ κ K) (h : ∀ a b, M a b ∈ D) : M.det ∈ D := by
  let M' : Matrix κ κ D := Matrix.of fun a b => ⟨M a b, h a b⟩
  have hM : M = (D.val : D →+* K).mapMatrix M' := by
    ext a b
    rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

private theorem sum_eq_of_derivation_lem_6 {κ : Type} (s : Finset κ) (D : κ → Derivation ℚ K K) (a : K) :
    (∑ k ∈ s, D k) a = ∑ k ∈ s, D k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

omit [CharZero K] in
private theorem matrix_det_eq_lem_86 {κ : Type} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ K) (k : κ) (w : κ → K) :
    ∑ j, N.adjugate j k * w j = (N.updateRow k w).det := by
  rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private theorem mvpoly_localization_of_derivation_lem {A κ : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    [Fintype κ] [DecidableEq κ] (φ : A →ₐ[ℚ] K) (hφ : Function.Injective φ) {v : A} (aux_sym_6589 : v ≠ 0)
    (x : κ → A) (d : κ → Derivation ℚ K K)
    (hdx : ∀ a j, d a (φ (x j)) = if a = j then 1 else 0)
    (hd : ∀ a h, ∃ b, φ v * d a (φ h) = φ b)
    (aux_sym_6778 : Algebra.trdeg ℚ A ≤ Fintype.card κ) :
    (aeval fun j => algebraMap A (Localization.Away v) (x j) :
      MvPolynomial κ ℚ →ₐ[ℚ] Localization.Away v).toRingHom.Etale := by
  classical
  have : IsDomain A := hφ.isDomain φ.toRingHom
  have h_step_5731 : φ v ≠ 0 := fun h0 => aux_sym_6589 (hφ (by rw [h0, map_zero]))
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ A).FG)
  let s : Set K := insert (φ v)⁻¹ (φ '' (t : Set A))
  let D := Algebra.adjoin ℚ s
  have h_step_40357 : (φ v)⁻¹ ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_step_11639 : ∀ a, φ a ∈ D := by
    intro a
    have ha : a ∈ Algebra.adjoin ℚ (t : Set A) := by rw [ht]; trivial
    have aux_sym_5060 : φ a ∈ (Algebra.adjoin ℚ (t : Set A)).map φ := ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at aux_sym_5060
    exact Algebra.adjoin_mono (Set.subset_insert _ _) aux_sym_5060
  have h_step_45764 : ∀ a h, d a (φ h) ∈ D := by
    intro a h
    obtain ⟨b, hb⟩ := hd a h
    have : d a (φ h) = (φ v)⁻¹ * φ b := by rw [← hb]; field_simp
    rw [this]
    exact D.mul_mem h_step_40357 (h_step_11639 b)
  let ψ : A →ₐ[ℚ] D := φ.codRestrict D h_step_11639
  have hψ : ∀ a, (ψ a : K) = φ a := fun a => rfl
  have h_step_30256 : IsUnit (ψ v) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(φ v)⁻¹, h_step_40357⟩, Subtype.ext (by simp [hψ, h_step_5731])⟩
  have hunit : ∀ m : Submonoid.powers v, IsUnit (ψ m) := by
    rintro ⟨m, n, rfl⟩
    simpa [map_pow] using h_step_30256.pow n
  let L : Localization.Away v →ₐ[ℚ] D :=
    IsLocalization.liftAlgHom (M := Submonoid.powers v) (f := ψ) hunit
  have h_step_19631 : Function.Injective (algebraMap A (Localization.Away v)) :=
    IsLocalization.injective (Localization.Away v) (powers_le_nonZeroDivisors_of_noZeroDivisors aux_sym_6589)
  have h_step_2308 : Function.Injective L := by
    have := (IsLocalization.lift_injective_iff (M := Submonoid.powers v)
      (S := Localization.Away v) (g := ψ.toRingHom) hunit).mpr fun a b =>
        ⟨fun h => congrArg ψ (h_step_19631 h), fun h => congrArg _ (hφ (congrArg Subtype.val h))⟩
    exact this
  have h_step_36390 : Function.Surjective L := by
    rintro ⟨z, hz⟩
    obtain ⟨a, n, ha⟩ : ∃ a n, z * φ v ^ n = φ a := by
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with rfl | ⟨b, -, rfl⟩
        · exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ h_step_5731, map_one]⟩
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
  let e : Localization.Away v ≃ₐ[ℚ] D := AlgEquiv.ofBijective L ⟨h_step_2308, h_step_36390⟩
  have : IsDomain (Localization.Away v) := h_step_2308.isDomain (L : Localization.Away v →+* D)
  let x' : κ → D := fun j => ⟨φ (x j), h_step_11639 _⟩
  have hM : (Matrix.of fun a j => d a (x' j : K)) = 1 := by
    ext a j
    simp [x', hdx, Matrix.one_apply]
  have hfin : s.Finite := (t.finite_toSet.image _).insert _
  have h_step_31211 := AuxNs5190.mvpoly_alg_hom_of_derivation_lem_3 s hfin x' d 1 D.one_mem
    (by rw [hM, Matrix.det_one, one_mul]) (by
      intro z hz i
      rw [hM]
      apply det_mem_of_matrix_lem_4
      intro a b
      rw [Matrix.updateCol_apply]
      split_ifs
      · rcases hz with rfl | ⟨b', -, rfl⟩
        · rw [Derivation.leibniz_inv, smul_eq_mul]
          exact D.mul_mem (D.neg_mem (D.pow_mem h_step_40357 2)) (h_step_45764 a v)
        · exact h_step_45764 a b'
      · rw [Matrix.one_apply]
        split_ifs
        · exact D.one_mem
        · exact D.zero_mem) (by
      have : FaithfulSMul ℚ A :=
        (faithfulSMul_iff_algebraMap_injective ℚ A).mpr (algebraMap ℚ A).injective
      have : FaithfulSMul A (Localization.Away v) :=
        (faithfulSMul_iff_algebraMap_injective A _).mpr h_step_19631
      have := IsLocalization.isAlgebraic (Localization.Away v) (Submonoid.powers v)
      have h2 := trdeg_add_eq (A := Localization.Away v) ℚ A
      have h3 : Algebra.trdeg A (Localization.Away v) = 0 := trdeg_eq_zero
      rw [h3, add_zero] at h2
      rw [← e.trdeg_eq, ← h2]
      exact aux_sym_6778)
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
  exact RingHom.Etale.stableUnderComposition _ _ h_step_31211 (RingHom.Etale.of_bijective e.symm.bijective)

end Local

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem AuxNs1344.aux_lem_24680 [Algebra ℚ B] [CharZero K] [Algebra.FiniteType ℚ B] [FaithfulSMul B K]
    [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : AuxNs1344 B ν g y) (c : ι) {σ Φ : Type} [Fintype σ]
    [DecidableEq σ] (f : Φ → σ → B) (W : Φ → B) (hW : Ideal.span (Set.range W) = ⊤)
    (E : Φ → σ → Derivation ℚ K K)
    (h_step_42583 : ∀ l i j, E l i (algebraMap B K (f l j)) = if i = j then algebraMap B K (W l) else 0)
    (h_step_21099 : ∀ l i b, E l i (algebraMap B K b) ∈ (algebraMap B K).range)
    (h_step_7328 : ∀ l i a, E l i (y a / y c) ∈ aux_sym_7565 B y c)
    (h_step_20935 : Algebra.trdeg ℚ B ≤ Fintype.card σ) (htc : Algebra.trdeg B (aux_sym_7565 B y c) ≤ g) :
    Algebra.Smooth B (aux_sym_7565 B y c) ∧ P.kaehlerDerivSumDef c := by
  classical
  have hBK : Function.Injective (algebraMap B K) := FaithfulSMul.algebraMap_injective B K
  have : IsDomain B := hBK.isDomain _
  have : Algebra.FiniteType ℚ (aux_sym_7565 B y c) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hBC : Function.Injective (algebraMap B (aux_sym_7565 B y c)) := fun a b h =>
    hBK (by simpa using congrArg Subtype.val h)
  have h_step_20001 : ∀ l i {h : K}, h ∈ aux_sym_7565 B y c → E l i h ∈ aux_sym_7565 B y c := by
    intro l i h hh
    change h ∈ Algebra.adjoin B _ at hh
    induction hh using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact h_step_7328 l i a
    | algebraMap b =>
      obtain ⟨b', hb'⟩ := h_step_21099 l i b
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
    have h_step_49586 : algebraMap B K (W l) ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ hBK]
    refine mvpoly_localization_of_derivation_lem (IsScalarTower.toAlgHom ℚ B K) hBK hl (f l)
      (fun i => (algebraMap B K (W l))⁻¹ • E l i) ?_ ?_ h_step_20935
    · intro i j
      simp only [Derivation.smul_apply, IsScalarTower.coe_toAlgHom', h_step_42583, smul_eq_mul]
      split_ifs <;> simp [h_step_49586]
    · intro i h
      obtain ⟨b, hb⟩ := h_step_21099 l i h
      refine ⟨b, ?_⟩
      simp only [Derivation.smul_apply, IsScalarTower.coe_toAlgHom', smul_eq_mul]
      rw [hb]
      field_simp
  have h_step_41191 : Ideal.span (Set.range fun l : {l // W l ≠ 0} => W l.1) = ⊤ := by
    rw [eq_top_iff, ← hW, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : W l = 0
    · rw [hl]
      exact (Ideal.span _).zero_mem
    · exact Ideal.subset_span ⟨⟨l, hl⟩, rfl⟩
  have aux_sym_799 : (1 : B) ∈ (Ideal.span (Set.range fun l : {l // W l ≠ 0} => W l.1)).radical := by
    rw [h_step_41191]
    exact Ideal.le_radical Submodule.mem_top
  have h_step_43123 : Algebra.trdeg ℚ (aux_sym_7565 B y c) ≤ Fintype.card (σ ⊕ Fin g) := by
    have : FaithfulSMul ℚ B :=
      (faithfulSMul_iff_algebraMap_injective ℚ B).mpr (algebraMap ℚ B).injective
    have : FaithfulSMul B (aux_sym_7565 B y c) := (faithfulSMul_iff_algebraMap_injective B _).mpr hBC
    rw [← trdeg_add_eq (A := aux_sym_7565 B y c) ℚ B, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact add_le_add h_step_20935 htc
  have key : ∀ I : Fin g → ι, P.aux_sym_343 c I ≠ 0 →
      (aeval fun k => algebraMap (aux_sym_7565 B y c)
        (Localization.Away (⟨P.aux_sym_343 c I, P.aux_mem_lem_2481 hy c I⟩ : aux_sym_7565 B y c))
        ⟨y (I k) / y c, aux_mem_lem_2352 y (I k) c⟩ :
        MvPolynomial (Fin g) B →ₐ[B] _).toRingHom.Etale := by
    intro I aux_sym_5952
    let J := P.aux_sym_343 c I
    let u : aux_sym_7565 B y c := ⟨J, P.aux_mem_lem_2481 hy c I⟩
    let aux_sym_9032 : Fin g → aux_sym_7565 B y c := fun k => ⟨y (I k) / y c, aux_mem_lem_2352 y (I k) c⟩
    let N : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => P.deriv j (y (I i) / y c)
    have h_step_20789 : J = P.volume * N.det := rfl
    let Δ : Fin g → K → K := fun k h => P.volume * (N.updateRow k fun j => P.deriv j h).det
    have hΔ : ∀ k {h : K}, h ∈ aux_sym_7565 B y c → Δ k h ∈ aux_sym_7565 B y c := by
      intro k h hh
      have := P.measure_matrix_mem_lem hy (f := Function.update (fun i => y (I i) / y c) k h)
        (fun i => by
          rcases eq_or_ne i k with rfl | hik
          · simpa using hh
          · simpa [Function.update_of_ne hik] using aux_mem_lem_2352 y (I i) c)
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
      rw [← matrix_det_eq_lem_86, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h_step_49986 : ∀ k b, δ k (algebraMap B K b) = 0 := by
      intro k b
      simp [δ]
    have h_step_12524 : ∀ k k', δ k (y (I k') / y c) = if k = k' then 1 else 0 := by
      intro k k'
      rw [hδ]
      have aux_sym_10077 : (fun j => P.deriv j (y (I k') / y c)) = N k' := rfl
      simp only [Δ, aux_sym_10077]
      split_ifs with h_step_3248
      · subst h_step_3248
        rw [Matrix.updateRow_eq_self, ← h_step_20789]
        exact inv_mul_cancel₀ aux_sym_5952
      · rw [Matrix.det_zero_of_row_eq h_step_3248 (by
          rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm h_step_3248)])]
        simp
    have hC : ∀ l : {l // W l ≠ 0}, (aeval fun i => algebraMap (aux_sym_7565 B y c)
        (Localization.Away (algebraMap B (aux_sym_7565 B y c) (W l.1) * u))
        (Sum.elim (fun i => algebraMap B (aux_sym_7565 B y c) (f l.1 i)) aux_sym_9032 i) :
        MvPolynomial (σ ⊕ Fin g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
      rintro ⟨l, hl⟩
      have h_step_49586 : algebraMap B K (W l) ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ hBK]
      let E' : σ → Derivation ℚ K K := fun i =>
        (algebraMap B K (W l))⁻¹ • (E l i - ∑ k, E l i (y (I k) / y c) • δ k)
      have hφ : ∀ z : aux_sym_7565 B y c, IsScalarTower.toAlgHom ℚ (aux_sym_7565 B y c) K z = z := fun z => rfl
      have aux_sym_6589 : algebraMap B (aux_sym_7565 B y c) (W l) * u ≠ 0 := by
        intro h0
        have := congrArg Subtype.val h0
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_zero] at this
        exact mul_ne_zero h_step_49586 aux_sym_5952 this
      refine mvpoly_localization_of_derivation_lem (IsScalarTower.toAlgHom ℚ (aux_sym_7565 B y c) K) Subtype.val_injective aux_sym_6589
        (Sum.elim (fun i => algebraMap B (aux_sym_7565 B y c) (f l i)) aux_sym_9032) (Sum.elim E' δ) ?_ ?_ h_step_43123
      · intro a j
        rcases a with i | k <;> rcases j with j | k'
        · simp only [Sum.elim_inl, hφ, Subalgebra.coe_algebraMap, E', Derivation.smul_apply,
            Derivation.sub_apply, h_step_42583, sum_eq_of_derivation_lem_6, Derivation.smul_apply,
            h_step_49986, smul_eq_mul, mul_zero, Finset.sum_const_zero, sub_zero, Sum.inl.injEq]
          split_ifs <;> simp [h_step_49586]
        · simp only [Sum.elim_inl, Sum.elim_inr, hφ, E', aux_sym_9032, Derivation.smul_apply,
            Derivation.sub_apply, sum_eq_of_derivation_lem_6, Derivation.smul_apply,
            h_step_12524, smul_eq_mul, mul_ite, mul_one, mul_zero, reduceCtorEq, ite_false]
          simp [Finset.sum_ite_eq']
        · simp [hφ, h_step_49986]
        · simp [hφ, aux_sym_9032, h_step_12524]
      · intro a h
        rcases a with i | k
        · refine ⟨u * ⟨E l i h, h_step_20001 l i h.2⟩ - ∑ k, ⟨E l i (y (I k) / y c),
            h_step_20001 l i (aux_mem_lem_2352 y (I k) c)⟩ * ⟨Δ k h, hΔ k h.2⟩, ?_⟩
          have hs : ∑ k, E l i (y (I k) / y c) * (J⁻¹ * Δ k h) =
              J⁻¹ * ∑ k, E l i (y (I k) / y c) * Δ k h := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          simp only [Sum.elim_inl, hφ, E', Derivation.smul_apply, Derivation.sub_apply,
            sum_eq_of_derivation_lem_6, Derivation.smul_apply, smul_eq_mul, hδ,
            Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
            AddSubmonoidClass.coe_finsetSum, hs, u]
          generalize ∑ k, E l i (y (I k) / y c) * Δ k h = S
          field_simp
          rw [mul_sub, mul_div_cancel₀ _ aux_sym_5952]
        · refine ⟨algebraMap B (aux_sym_7565 B y c) (W l) * ⟨Δ k h, hΔ k h.2⟩, ?_⟩
          simp only [Sum.elim_inr, hφ, hδ, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, u]
          field_simp
          exact mul_div_cancel_left₀ _ aux_sym_5952
    have hfr := AuxNs5190.mvpoly_localization_of_ideal_lem (A := ℚ) (1 : B)
      (fun l : {l // W l ≠ 0} => W l.1) aux_sym_799 (fun l => f l.1) u aux_sym_9032 hR hC
    rw [map_one, one_mul] at hfr
    exact hfr
  let U : {I : Fin g → ι // P.aux_sym_343 c I ≠ 0} → aux_sym_7565 B y c := fun I =>
    ⟨P.aux_sym_343 c I.1, P.aux_mem_lem_2481 hy c I.1⟩
  have hU : Ideal.span (Set.range U) = ⊤ := by
    rw [eq_top_iff, ← P.ideal_eq_lem_29 hy c, Ideal.span_le]
    rintro _ ⟨I, rfl⟩
    by_cases hI : P.aux_sym_343 c I = 0
    · have h0 : (⟨P.aux_sym_343 c I, P.aux_mem_lem_2481 hy c I⟩ : aux_sym_7565 B y c) = 0 := Subtype.ext hI
      simp only [h0]
      exact (Ideal.span _).zero_mem
    · exact Ideal.subset_span ⟨⟨I, hI⟩, rfl⟩
  have aux_sym_4595 : ∀ I, Algebra.Smooth B (Localization.Away (U I)) := fun I =>
    AuxNs5190.aux_sym_7436 _ (key I.1 I.2)
  have hsmooth : Algebra.Smooth B (aux_sym_7565 B y c) := by
    have h_step_45552 := AuxNs5190.localization_of_ideal_lem_5 (A := B) U 1
      (by rw [hU]; exact Ideal.le_radical Submodule.mem_top) aux_sym_4595
    have e : aux_sym_7565 B y c ≃ₐ[aux_sym_7565 B y c] Localization.Away (1 : aux_sym_7565 B y c) :=
      IsLocalization.atUnits (aux_sym_7565 B y c) (Submonoid.powers 1) (by simp)
    exact Algebra.Smooth.of_equiv (e.restrictScalars B).symm
  refine ⟨hsmooth, ?_⟩
  intro m a b hab
  obtain ⟨⟨I, hI⟩⟩ : Nonempty {I : Fin g → ι // P.aux_sym_343 c I ≠ 0} := by
    by_contra aux_sym_8036
    rw [not_nonempty_iff] at aux_sym_8036
    rw [Set.range_eq_empty U, Ideal.span_empty] at hU
    exact bot_ne_top hU
  have hN : (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det ≠ 0 := right_ne_zero_of_mul hI
  refine AuxNs5190.eq_zero_of_derivation_mvpoly_lem_5 (H := K) Subtype.val_injective
    (fun k => (⟨y (I k) / y c, aux_mem_lem_2352 y (I k) c⟩ : aux_sym_7565 B y c))
    ⟨P.aux_sym_343 c I, P.aux_mem_lem_2481 hy c I⟩ (fun h => hI (congrArg Subtype.val h)) (key I hI)
    (fun j => (P.deriv j).compAlgebraMap (aux_sym_7565 B y c)) ?_ _ ?_
  · have hT : (Matrix.of fun a j => (P.deriv a).compAlgebraMap (aux_sym_7565 B y c)
        (⟨y (I j) / y c, aux_mem_lem_2352 y (I j) c⟩ : aux_sym_7565 B y c)) =
        (Matrix.of fun i j => P.deriv j (y (I i) / y c)).transpose := by
      ext
      rfl
    rw [hT, Matrix.det_transpose]
    exact hN
  · intro j
    simpa [map_sum, Algebra.smul_def] using hab j

end aux_sym_5167.AuxNs256
