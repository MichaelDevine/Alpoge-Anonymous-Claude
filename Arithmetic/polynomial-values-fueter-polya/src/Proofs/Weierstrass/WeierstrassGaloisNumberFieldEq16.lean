module
public import Proofs.NumberField.NumberFieldMvpolyMatrix95
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix17
public import Proofs.NumberField.NumberFieldValuationMvpoly16
public import Proofs.NumberField.NumberFieldMatrixDetNeZero6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private lemma aux_lem_9771 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

private lemma alg_hom_ne_zero_of_number_field_comap_lem {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : L, w'.valuation M (algebraMap L M y) = w.valuation L y ^ n := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot,
    fun y => (HeightOneSpectrum.valuation_liesOver M w w' y).symm⟩

private lemma lt_of_valuation_lem_114 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma aux_lt_lem_702 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b : M}
    (ha : v a ≤ 1) (hab : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  have hb : v b ≤ 1 := by
    rw [show b = a - (a - b) by ring]
    exact (v.map_sub a (a - b)).trans (max_le ha hab.le)
  rw [← (Commute.all a b).geom_sum₂_mul, map_mul, mul_comm]
  refine mul_lt_one_of_lt_of_le hab ?_
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

private lemma matrix_ne_zero_of_det_zmod_lem {p : ℕ} [Fact p.Prime] {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) : B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact aux_sym_6589 ((smul_eq_zero.1 this).resolve_left hB)

private lemma of_matrix_lem_230 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : aux_sym_9908 X τ τ) :
    aux_sym_9908 (-X) τ τ := by
  refine ⟨by simpa [Matrix.det_neg] using h.1, ?_⟩
  simp only [Matrix.neg_apply, Int.cast_neg]
  linear_combination -h.2

private lemma matrix_lem_77 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : aux_sym_9908 X τ τ) :
    aux_sym_9908 X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma aux_eq_lem_10057 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {x : F} (hx : x ≠ 0) (h : aux_sym_7900 v x = 0) : v.valuation F x = 1 := by
  have aux_sym_8036 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold aux_sym_7900 at h
  rw [← WithZero.exp_log aux_sym_8036, neg_eq_zero.1 h, WithZero.exp_zero]

private lemma eq_of_valuation_lem_34 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ)))
    {a b : M} (ha : v a = 1) (hab : v (a - b) < 1) : v b = 1 := by
  rw [show b = a - (a - b) by ring, Valuation.map_sub_eq_of_lt_left v (by rw [ha]; exact hab), ha]

open Classical in
private theorem matrix_det_eq_of_weierstrass_lem (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : algHomDef_140 l w σ) (h_step_35598 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_3737 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_step_35598.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_step_45515 : aux_sym_9908 A τ₀ τ₀)
    (X : (Fin 2 → ZMod p) → M)
    (h_step_45894 : ∀ v, v ≠ 0 → ιM (X v) = aux_sym_3180 0 p * zmodComplexDef_17 0 p v τ₀)
    (hXY : ∀ v, v ≠ 0 → w'.valuation M (algebraMap L M (weierstrassAlgHomDef_6 0 p W (e v)) - X v) < 1)
    (hint : ∀ v, v ≠ 0 → w'.valuation M (X v) ≤ 1)
    (hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w'.valuation M (X a - X b) = 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ aux_sym_9908 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_step_35598 := by
  classical
  set Y : (Fin 2 → ZMod p) → L := fun v => weierstrassAlgHomDef_6 0 p W (e v) with hY
  set v' := w'.valuation M
  obtain ⟨n, hn, aux_sym_1515⟩ := alg_hom_ne_zero_of_number_field_comap_lem hw'
  have h_step_15363 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have h_step_43967 : ∀ v, σ (Y v) = Y (h_step_35598.mulVec v) := by
    intro v
    simp only [hY, ← h_step_3737 v, weierstrassAlgHomDef_6, aux_lem_9771, map_mul, map_div₀, map_add, map_natCast,
      map_ofNat, AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]
  have aux_sym_8036 : ∀ v, v ≠ 0 → h_step_35598.mulVec v ≠ 0 := by
    intro v aux_sym_6589 h
    have h1 := h_step_3737 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[K] L))
      (by rw [h1, map_zero])
    exact aux_sym_6589 (he (by rw [h2, map_zero]))
  have h_step_34589 : ∀ v, v ≠ 0 → v' (X (h_step_35598.mulVec v) - X v ^ l) < 1 := by
    intro v aux_sym_6589
    have h_step_55134 : v' (algebraMap L M (Y v)) ≤ 1 := by
      rw [show algebraMap L M (Y v) = (algebraMap L M (Y v) - X v) + X v by ring]
      exact (v'.map_add _ _).trans (max_le (hXY v aux_sym_6589).le (hint v aux_sym_6589))
    have hL : w.valuation L (Y (h_step_35598.mulVec v) - Y v ^ l) < 1 := by
      rw [← h_step_43967 v]
      refine hσ _ ?_
      have h0 := h_step_55134
      rw [aux_sym_1515, pow_le_one_iff hn] at h0
      exact h0
    have hM : v' (algebraMap L M (Y (h_step_35598.mulVec v)) - algebraMap L M (Y v) ^ l) < 1 := by
      rw [← map_pow, ← map_sub, aux_sym_1515, pow_lt_one_iff hn]
      exact hL
    have h1 : v' (X (h_step_35598.mulVec v) - algebraMap L M (Y (h_step_35598.mulVec v))) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hXY _ (aux_sym_8036 v aux_sym_6589)
    exact lt_of_valuation_lem_114 v' (lt_of_valuation_lem_114 v' h1 hM)
      (aux_lt_lem_702 v' h_step_55134 (hXY v aux_sym_6589) l)
  have h_step_45612 : ∀ a b, a ≠ 0 → b ≠ 0 → v' (X a - X b) < 1 → a = b ∨ a = -b := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    exact absurd (hsep a b ha hb hcon.1 hcon.2) hab.ne
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have h_step_27787 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have h_step_51131 : B.det = l := by
    rw [hB, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det, hA]
    simp
  have h_step_3820 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v aux_sym_6589 =>
    matrix_ne_zero_of_det_zmod_lem (h_step_51131 ▸ h_step_27787) aux_sym_6589
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have h_step_38083 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      (-Z).map ((↑) : ℤ → ZMod p) = -Z.map ((↑) : ℤ → ZMod p) := fun Z =>
    (Int.castRingHom (ZMod p)).mapMatrix.map_neg Z
  rcases aux_sym_8741 hT ιM p l hl h_step_20083 aux_sym_2101 w' h_step_15363 τ₀ A hA h_step_45515 0 X h_step_45894 with h1 | h2
  ·
    have aux_sym_2202 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        h_step_35598.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hc : v' (X (h_step_35598.mulVec a) - X (B.mulVec a)) < 1 := by
        have h3 := h1 a ha
        rw [Valuation.map_sub_swap] at h3
        exact lt_of_valuation_lem_114 v' (h_step_34589 a ha) h3
      rcases h_step_45612 _ _ (aux_sym_8036 a ha) (h_step_3820 a ha) hc with h | h
      · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ h_step_35598 B hp hμ aux_sym_2202
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A, hA, h_step_45515, by rw [hMU, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hMU
      refine ⟨-A, by simp [Matrix.det_neg, hA], of_matrix_lem_230 h_step_45515, ?_⟩
      rw [h_step_38083, hMU, neg_one_mul]
  ·
    have aux_sym_2202 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (h_step_35598 * B).mulVec a = U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero h_step_27787 ha
      have hc : v' (X (h_step_35598.mulVec (B.mulVec a)) - X ((l : ZMod p) • a)) < 1 :=
        lt_of_valuation_lem_114 v' (h_step_34589 _ (h_step_3820 a ha)) (h2 a ha)
      rw [← Matrix.mulVec_mulVec]
      rcases h_step_45612 _ _ (aux_sym_8036 _ (h_step_3820 a ha)) hla hc with h | h
      · exact ⟨1, by simp, by rw [h, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
      · exact ⟨-1, by simp, by
          rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ (h_step_35598 * B) _ hp hμ aux_sym_2202
    have h_step_36715 : h_step_35598 = U * B.adjugate := by
      have h3 : (l : ZMod p) • h_step_35598 = (l : ZMod p) • (U * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hMU
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, h_step_51131, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ h_step_27787 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, show ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
        Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z from fun _ => rfl,
        RingHom.map_adjugate]
      rfl
    have h_step_7980 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A.adjugate, h_step_7980, matrix_lem_77 h_step_45515, by rw [hadj, h_step_36715, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at h_step_36715
      refine ⟨-A.adjugate, by simp [Matrix.det_neg, h_step_7980], of_matrix_lem_230 (matrix_lem_77 h_step_45515), ?_⟩
      rw [h_step_38083, hadj, h_step_36715, neg_one_mul]

open Classical in
theorem matrix_det_eq_of_weierstrass_lem_2 (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, weierstrassComplexDef_10 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_54900 : ιM.comp (algebraMap L M) = ι) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (hj : aux_sym_4971 W ≠ 0 ∧ aux_sym_4971 W ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 W) = 0 ∧ aux_sym_7900 q (aux_sym_4971 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : algHomDef_140 l w σ) (h_step_35598 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_3737 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_step_35598.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_step_45515 : aux_sym_9908 A τ₀ τ₀) (j₀ : M)
    (aux_sym_1391 : ιM j₀ = aux_sym_10519 τ₀) (h_step_18966 : w'.valuation M (algebraMap L M (algebraMap K L (aux_sym_4971 W)) - j₀) < 1)
    (h_step_8903 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀ ∧
      w'.valuation M (algebraMap L M (weierstrassAlgHomDef_6 k p W (e v)) - x) < 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ aux_sym_9908 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_step_35598 := by
  have h_step_6784 : 7 ≤ p := by omega
  set X : (Fin 2 → ZMod p) → M := fun v =>
    if h : v = 0 then 0 else Classical.choose (h_step_8903 0 v h) with hX
  have h_step_45894 : ∀ v, v ≠ 0 → ιM (X v) = aux_sym_3180 0 p * zmodComplexDef_17 0 p v τ₀ := fun v aux_sym_6589 => by
    simp only [hX, aux_sym_6589, dite_false]
    exact (Classical.choose_spec (h_step_8903 0 v aux_sym_6589)).1
  have hXY : ∀ v, v ≠ 0 →
      w'.valuation M (algebraMap L M (weierstrassAlgHomDef_6 0 p W (e v)) - X v) < 1 := fun v aux_sym_6589 => by
    simp only [hX, aux_sym_6589, dite_false]
    exact (Classical.choose_spec (h_step_8903 0 v aux_sym_6589)).2
  obtain ⟨n₁, hn₁, hval₁⟩ := alg_hom_ne_zero_of_number_field_comap_lem hw
  obtain ⟨n₂, hn₂, hval₂⟩ := alg_hom_ne_zero_of_number_field_comap_lem hw'
  have hunit : ∀ x : K, x ≠ 0 → aux_sym_7900 q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := fun x hx h => by
    rw [hval₂, hval₁, aux_eq_lem_10057 hx h, one_pow, one_pow]
  have h_step_14551 : w'.valuation M j₀ = 1 :=
    eq_of_valuation_lem_34 _ (hunit _ hj.1 hj.2.2.1) h_step_18966
  have h_step_40915 : w'.valuation M (j₀ - 1728) = 1 := by
    refine eq_of_valuation_lem_34 _ (hunit _ (sub_ne_zero.2 hj.2.1) hj.2.2.2) ?_
    simpa [map_sub, map_ofNat, sub_sub_sub_cancel_right] using h_step_18966
  have h_step_15363 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 aux_sym_2101)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have aux_sym_10106 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals first | omega | norm_num at hl
  have h_step_14477 : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
    intro aux_sym_10106
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 M) h
    push_cast at h' aux_sym_10106
    have h1 : (1 : 𝓞 M) ∈ w'.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ h_step_15363) (Ideal.mul_mem_right _ _ aux_sym_10106)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact matrix_det_eq_of_weierstrass_lem hT p h_step_6784 W e he.1 l hl h_step_20083 aux_sym_2101 ιM q hq w hw w' hw' σ hσ h_step_35598 h_step_3737
    τ₀ A hA h_step_45515 X h_step_45894 hXY
    (fun v aux_sym_6589 => le_of_number_field_matrix_lem_2 hT ιM p w' hl τ₀ A hA h_step_45515 0 v aux_sym_6589 (X v) (h_step_45894 v aux_sym_6589))
    (fun a b ha hb hab hab' =>
      eq_of_number_field_ring_hom_lem_4 hT ιM p h_step_6784 w' h_step_14477 τ₀ j₀ aux_sym_1391 h_step_14551 h_step_40915 X h_step_45894 a b ha hb hab hab')

end AuxNs3019
