import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs5172

variable {K : Type} [Field K] [CharZero K]

def intermediateFieldRingHomDef : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem mvpoly_aeval_eq_lem_124 {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (intermediateFieldRingHomDef (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem mvpoly_eq_of_intermediate_field_lem {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (intermediateFieldRingHomDef (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem mem_of_intermediate_field_lem_19 {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem intermediate_field_mem_lem_9 {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aux_sym_8037 {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply mem_of_intermediate_field_lem_19
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem of_subalgebra_lem_53 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def aux_sym_362 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_lem_25584 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (aux_sym_362 A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem aux_lem_18188 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (aux_sym_362 A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (aux_sym_362 A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem intermediate_field_lem_63 {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := mvpoly_eq_of_intermediate_field_lem p
    rw [mvpoly_aeval_eq_lem_124] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => aux_lem_18188 _ _ (fun y hy => intermediate_field_mem_lem_9 hy)
      (halg.isAlgebraic x)⟩

theorem intermediate_field_lem_4 {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem aux_sym_9398 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem det_lem_55 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A aux_sym_5701 h_step_14542 hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), aux_sym_5701 k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact h_step_14542 k hk
  set c := ∏ k ∈ Finset.range (N + 1), aux_sym_5701 k with h_step_47321
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have aux_sym_5102 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have h_step_16576 : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, aux_sym_5701 j) := by
        have hc : c = aux_sym_5701 k * ∏ j ∈ (Finset.range (N + 1)).erase k, aux_sym_5701 j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (aux_sym_8037 T _) (pow_mem (aux_sym_8037 T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, h_step_30683⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_step_16576
  refine ⟨Q, h_step_30683, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact aux_sym_5102

end AuxNs5172

theorem AuxNs5172 : AuxNs5838 := by
  intro h_step_42762 hPL G h_step_47652 g d X aux_sym_10797
  obtain ⟨H, h_step_8519, h_step_53716, h_step_5967⟩ := h_step_47652 g d X aux_sym_10797
  refine ⟨H, h_step_8519, h_step_53716, fun m f hf => ?_⟩
  by_contra hρ
  have h_step_39657 := _root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.intermediate_field_lem_63 X.basis
  obtain ⟨q, v, R, B, e, hq, h_step_25268, h_step_508, hR, hB, -, h_step_28211, hunit⟩ :=
    h_step_42762 X.K ⊥ (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.intermediate_field_lem_4 X.y X.top) X.n X.τ h_step_39657 _
      (fun h => hρ (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.aux_lem_25584 _ _
        (fun x hx =>
          _root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.mem_of_intermediate_field_lem_19 hx) h))
  obtain ⟨q', rfl⟩ := _root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.mvpoly_eq_of_intermediate_field_lem q
  have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin X.n)
    (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.intermediateFieldRingHomDef (K := X.K)))).1 hq
  set O := v.valuationSubring with h_step_47297
  have hE := v.isEquiv_valuation_valuationSubring
  have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
  have h_step_37551 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_step_28211 x ((hB x).2 (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.of_subalgebra_lem_53 R hx))
  have h_step_13584 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K), aeval X.τ c ∈ R :=
    fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  have h_step_36831 : ∀ c : MvPolynomial (Fin X.n) ℚ, v (aeval X.τ c) ≤ 1 := fun c => by
    rw [← _root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.mvpoly_aeval_eq_lem_124]
    exact h_step_37551 _ (h_step_13584 _)
  have h_step_4232 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ MvPolynomial.mapEquiv (Fin X.n)
        (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.intermediateFieldRingHomDef (K := X.K)) q' ∣ c →
      v (aeval X.τ c) = 1 := by
    intro c hc
    have aux_sym_8036 : aeval X.τ c ≠ 0 := by
      intro h0
      apply hc
      rw [algebraicIndependent_iff.1 h_step_39657.1 c h0]
      exact dvd_zero _
    have hinv : (aeval X.τ c)⁻¹ ∈ R := (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ aux_sym_8036]⟩
    exact _root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.aux_sym_9398 v
      (h_step_37551 _ (h_step_13584 c)) (h_step_37551 _ hinv) aux_sym_8036
  have h_step_15320 : ∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q' ∣ c → v (aeval X.τ c) = 1 := by
    intro c hc
    rw [← _root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.mvpoly_aeval_eq_lem_124]
    exact h_step_4232 _ (by rwa [map_dvd_iff])
  have hcont : AuxNs711 O X.τ := by
    refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
    · have h : (r : X.K) = aeval X.τ (MvPolynomial.C r) := by
        rw [aeval_C]
        exact (eq_ratCast (algebraMap ℚ X.K) r).symm
      rw [h]
      exact h_step_36831 _
    · have h : X.τ j = aeval X.τ (MvPolynomial.X j : MvPolynomial (Fin X.n) ℚ) :=
        (aeval_X _ _).symm
      rw [h]
      exact h_step_36831 _
  have h_step_41200 : O.valuation (aeval X.τ q') < 1 := by
    rw [_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.mvpoly_aeval_eq_lem_124] at h_step_508
    exact hE.lt_one_iff_lt_one.1 h_step_508
  obtain ⟨aux_sym_2075, aux_sym_5417⟩ := (hPL d X O).1 q' hq' hcont h_step_41200
    (fun c hc => hE.eq_one_iff_eq_one.1 (h_step_15320 c hc))
  obtain ⟨u, hu, h_step_36575⟩ := hf O aux_sym_2075
  have hfv : v f ≤ v (auxDef_13294 X.D u) ^ m := by
    rw [← map_pow]
    refine hE.le_iff_le.2 ?_
    rw [map_pow]
    exact h_step_36575
  have h_step_5900 : aeval X.τ H = aeval X.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
    (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
  refine absurd h_step_25268 (not_lt.2 ?_)
  by_cases h_step_370 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) H
  · obtain ⟨r, hr⟩ := h_step_370
    have h_step_16007 : v (aeval X.τ H) ≤ v (aeval X.τ q') := by
      rw [h_step_5900, hr, map_mul, map_mul]
      exact mul_le_of_le_one_right' (h_step_36831 r)
    have hL : v (aeval X.τ q' * auxDef_13294 X.D u) ≤ 1 := (hmem _).1 (aux_sym_5417 u)
    calc v (aeval X.τ H ^ m * f) = v (aeval X.τ H) ^ m * v f := by rw [map_mul, map_pow]
      _ ≤ v (aeval X.τ q') ^ m * v (auxDef_13294 X.D u) ^ m :=
          mul_le_mul' (pow_le_pow_left' h_step_16007 m) hfv
      _ = v (aeval X.τ q' * auxDef_13294 X.D u) ^ m := by rw [map_mul,   mul_pow]
      _ ≤ 1 := pow_le_one' hL m
  · have h_step_6656 : v (aeval X.τ H) = 1 := by
      rw [h_step_5900]
      exact h_step_15320 _ h_step_370
    obtain ⟨h_step_52168, aux_sym_2511⟩ := h_step_5967 O hcont (hE.eq_one_iff_eq_one.1 h_step_6656)
    have h_step_5034 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
      rw [hmem, map_div₀, hy, div_one]
      exact (hmem _).1 hx
    have h_step_2030 : ∀ z ∈ B, v z = 1 → ∀ j, X.D j z / z ∈ O := by
      intro z hz aux_sym_10234 j
      obtain ⟨c, hc, hint⟩ :=
        _root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.clear X.τ _ hq R hR z ((hB z).1 hz)
      have hc1 := h_step_4232 c hc
      have h_step_42472 : v (aeval X.τ c * z) = 1 := by rw [map_mul, hc1, aux_sym_10234, one_mul]
      have h1 : X.D j (aeval X.τ c * z) ∈ O := aux_sym_2511 _ hint j
      have h2 : X.D j (aeval X.τ c) ∈ O :=
        aux_sym_2511 _ (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.of_subalgebra_lem_53 _
          (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.aux_sym_8037 X.τ c)) j
      have h_step_4310 : aeval X.τ c ≠ 0 := fun h => by simp [h] at hc1
      have h_step_14590 : z ≠ 0 := fun h => by simp [h] at aux_sym_10234
      have aux_sym_8526 : X.D j z / z =
          X.D j (aeval X.τ c * z) / (aeval X.τ c * z) - X.D j (aeval X.τ c) / aeval X.τ c := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [aux_sym_8526]
      exact sub_mem (h_step_5034 _ _ h1 h_step_42472) (h_step_5034 _ _ h2 hc1)
    have hentry : ∀ j i, X.D j (u i) / u i ∈ O := by
      intro j i
      have hu1 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu h_step_52168 i)
      obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) hu1
      have h_step_8747 : b ≠ 0 := fun h => by simp [h] at hvb
      have hva : v a = 1 := by rw [← hab, map_mul, hu1, hvb, one_mul]
      have hane : a ≠ 0 := fun h => by simp [h] at hva
      have hy : u i = a / b := (eq_div_iff h_step_8747).2 hab
      have aux_sym_8526 : X.D j (u i) / u i = X.D j a / a - X.D j b / b := by
        rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [aux_sym_8526]
      exact sub_mem (h_step_2030 a ha hva j) (h_step_2030 b hb hvb j)
    have h_step_55136 : v (auxDef_13294 X.D u) ≤ 1 :=
      (hmem _).1 (_root_.aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs5172.det_lem_55 O _
        fun j i => hentry j i)
    calc v (aeval X.τ H ^ m * f) = v f := by rw [map_mul, map_pow, h_step_6656, one_pow, one_mul]
      _ ≤ v (auxDef_13294 X.D u) ^ m := hfv
      _ ≤ 1 := pow_le_one' h_step_55136 m

end aux_sym_5167.aux_sym_7962.AuxNs2938
