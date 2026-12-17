import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs4424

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


theorem intermediate_field_lem_53 (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hS]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem aeval_eq_of_mvpoly_ring_hom_lem_16 {L R σ : Type} [Field L] [CommRing R] [Algebra R K] [Algebra R L]
    [Subsingleton (R →+* L)] (ι : K →+* L) (τ : σ → K) (H : MvPolynomial σ R) :
    ι (aeval τ H) = aeval (ι ∘ τ) H := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem of_ring_hom_lem_230 {L : Type} [Field L] [CharZero L] {n : ℕ} (ι : K →+* L)
    (τ : Fin n → K) (x : K) (hx : IsIntegral (ring (ι ∘ τ)) (ι x)) :
    IsIntegral (ring τ) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : ring τ →+* L := ι.comp (algebraMap (ring τ) K)
  have hlift : p.map (algebraMap (ring (ι ∘ τ)) L) ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    have hc : ((p.coeff k : L)) ∈ (ring τ).map ι.toRatAlgHom := by
      have h1 : (p.coeff k : L) ∈ Algebra.adjoin ℚ (Set.range (ι ∘ τ)) := (p.coeff k).2
      have h2 : Set.range (ι ∘ τ) = ι.toRatAlgHom '' Set.range τ := by
        rw [Set.range_comp]; rfl
      rwa [h2, Algebra.adjoin_image] at h1
    obtain ⟨y, hy, hyx⟩ := hc
    exact ⟨⟨y, hy⟩, by simpa [f] using hyx⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hp.map _)
  refine ⟨q, hqm, ι.injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  change Polynomial.eval₂ f (ι x) q = 0
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hpx

theorem aeval_mem_of_mvpoly_lem_46 {σ : Type} (O : ValuationSubring K) (τ : σ → K) (hτ : ∀ i, τ i ∈ O)
    (H : MvPolynomial σ ℤ) : aeval τ H ∈ O := by
  rw [aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => by simpa using intCast_mem O (H.coeff i)) hτ

theorem aux_iff_lem_1960 (O : ValuationSubring K) (x : K) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    exact aux_sym_9398 O.valuation ((O.valuation_le_one_iff _).2 h1) ((O.valuation_le_one_iff _).2 h2) hx

theorem transfer {L : Type} [Field L] [CharZero L] (ι : K →+* L) (O : ValuationSubring K)
    (O' : ValuationSubring L) (h : ∀ x, ι x ∈ O' ↔ x ∈ O) (x : K) :
    (O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1) ∧ (O'.valuation (ι x) = 1 ↔ O.valuation x = 1) ∧
    (O'.valuation (ι x) < 1 ↔ O.valuation x < 1) := by
  have h1 : O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1 := by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, h]
  have h2 : O'.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    rw [aux_iff_lem_1960, aux_iff_lem_1960, ← map_inv₀, h, h, map_ne_zero]
  refine ⟨h1, h2, ?_⟩
  simp only [lt_iff_le_and_ne, ne_eq, h1, h2]

theorem aux_eq_lem_14335 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

theorem aux_sym_10705 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (aux_lem_31905 _ Empty g g' P P).1 h hb, h0⟩

theorem aux_sym_5411 {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g') (hz : AuxNs4866 g z) :
    AuxNs4866 g' z := by
  obtain ⟨h1, h2, k, hk, w, hw, hg⟩ := hz
  exact ⟨h1, h2.trans h, k, hk.trans h, w, fun l => aux_sym_10705 h (hw l), hg⟩

theorem aeval_le_lem_5 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end AuxNs4424

theorem AuxNs4424 : auxDef_11401 := by
  intro h_step_42762 hML hDL G G' h_step_51950 h_step_4500 h_step_27164 h_step_8071 s n P hP
  obtain ⟨hBs, aux_sym_8175, hms, hCs⟩ := hP
  have hG : aux_sym_8606 G := h_step_51950.1
  obtain ⟨C0, aux_sym_9176⟩ := P.nonempty
  have h_step_54575 : C0 ∈ P.log := P.sub aux_sym_9176
  obtain ⟨aux_sym_8618, h_step_6702, h_step_43603, h_step_19112⟩ := (h_step_27164 s n C0.Y (hCs C0 h_step_54575).1).1
  have hns : n ≤ G s := hBs.2.1.trans (hG.aux_sym_117 s).le
  obtain ⟨Hc, h_step_30118, h_step_29896, -, h_step_15638⟩ := h_step_8071 (G s) n hns
  have h_step_32240 : AuxNs32.AuxNs2804 G := h_step_4500.1
  have aux_sym_7163 : ∀ C ∈ P.log, (∀ i, aux_sym_9536 (G s) C.Y.τ (C.t i)) ∧
      aux_sym_9536 (G s) C.Y.τ (C.a)⁻¹ := by
    intro C hC
    obtain ⟨h_step_28320, htF, haS⟩ := hCs C hC
    let E : AuxNs1828 := AuxNs1828.mk (K := C.Y.K) (τ := Fin n) C.Y.τ h_step_28320.1
    exact ⟨fun i => _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_sym_10705
      (hG.aux_sym_117 s).le (htF.2 i), (h_step_32240 E s C.a C.a haS haS).2.2.2.1⟩
  have h_step_47618 : ∀ C ∈ P.log, ∀ O : ValuationSubring C.Y.K, (∀ l, C.Y.τ l ∈ O) →
      ∀ x, aux_sym_9536 (G s) C.Y.τ x → O.valuation (aeval C.Y.τ Hc * x) ≤ 1 := by
    intro C _ O hO x hx
    have := h_step_15638 C.Y O x hx 1 le_rfl (fun l => (O.valuation_le_one_iff _).2 (hO l))
    rwa [one_pow] at this
  have h_step_48469 : C0.a ≠ 0 := P.ne C0 h_step_54575
  have h_step_20136 : ∀ C : AuxStruct121 P.B, ∀ {R : Type} [CommRing R] [Algebra R P.B.K] [Algebra R C.Y.K]
      [Subsingleton (R →+* C.Y.K)] (c : MvPolynomial (Fin n) R),
      C.ι (aeval P.B.τ c) = aeval C.Y.τ c := by
    intro C R _ _ _ _ c
    rw [_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aeval_eq_of_mvpoly_ring_hom_lem_16, C.map]
  have hint : ∀ f, P.AuxNs6072 1 f →
      IsIntegral (ring P.B.τ) (aeval P.B.τ (Hc * aux_sym_8618) ^ (P.m + 1) * f) := by
    intro f hf
    simp only [AuxNs425.AuxNs6072, mul_one, pow_one] at hf
    by_contra hρ
    have h_step_39170 : ¬ IsIntegral (ring C0.Y.τ) (C0.ι (aeval P.B.τ (Hc * aux_sym_8618) ^ (P.m + 1) * f)) := by
      intro h
      apply hρ
      refine _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.of_ring_hom_lem_230 C0.ι P.B.τ _ ?_
      rwa [C0.map]
    have h_step_39657 := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.intermediate_field_lem_63
      C0.Y.basis
    obtain ⟨q, v, R, B, e, hq, h_step_25268, h_step_508, hR, hB, -, h_step_28211, hunit⟩ :=
      h_step_42762 C0.Y.K ⊥ (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.intermediate_field_lem_53 C0.Y.fg) n
        C0.Y.τ h_step_39657 _ (fun h => h_step_39170 (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_lem_25584
          _ _ (fun x hx =>
            _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.mem_of_intermediate_field_lem_19 hx) h))
    obtain ⟨q', rfl⟩ := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.mvpoly_eq_of_intermediate_field_lem q
    have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin n)
      (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.intermediateFieldRingHomDef (K := C0.Y.K)))).1 hq
    set O := v.valuationSubring with h_step_47297
    have hE := v.isEquiv_valuation_valuationSubring
    have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
    have h_step_37551 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
      h_step_28211 x ((hB x).2 (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.of_subalgebra_lem_53 R hx))
    have h_step_13584 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        aeval C0.Y.τ c ∈ R :=
      fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
    have h_step_36831 : ∀ c : MvPolynomial (Fin n) ℚ, v (aeval C0.Y.τ c) ≤ 1 := fun c => by
      rw [← _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.mvpoly_aeval_eq_lem_124]
      exact h_step_37551 _ (h_step_13584 _)
    have h_step_4232 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        ¬ MvPolynomial.mapEquiv (Fin n)
          (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.intermediateFieldRingHomDef (K := C0.Y.K)) q' ∣ c →
        v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      have aux_sym_8036 : aeval C0.Y.τ c ≠ 0 := by
        intro h0
        apply hc
        rw [algebraicIndependent_iff.1 h_step_39657.1 c h0]
        exact dvd_zero _
      have hinv : (aeval C0.Y.τ c)⁻¹ ∈ R :=
        (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ aux_sym_8036]⟩
      exact _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_sym_9398 v
        (h_step_37551 _ (h_step_13584 c)) (h_step_37551 _ hinv) aux_sym_8036
    have h_step_15320 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      rw [← _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.mvpoly_aeval_eq_lem_124]
      exact h_step_4232 _ (by rwa [map_dvd_iff])
    have hcont : AuxNs711 O C0.Y.τ := by
      refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
      · have h : (r : C0.Y.K) = aeval C0.Y.τ (MvPolynomial.C r) := by
          rw [aeval_C]
          exact (eq_ratCast (algebraMap ℚ C0.Y.K) r).symm
        rw [h]
        exact h_step_36831 _
      · have h : C0.Y.τ j = aeval C0.Y.τ (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) :=
          (aeval_X _ _).symm
        rw [h]
        exact h_step_36831 _
    have h_step_41200 : O.valuation (aeval C0.Y.τ q') < 1 := by
      rw [_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.mvpoly_aeval_eq_lem_124] at h_step_508
      exact hE.lt_one_iff_lt_one.1 h_step_508
    have h_step_21058 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → O.valuation (aeval C0.Y.τ c) = 1 :=
      fun c hc => hE.eq_one_iff_eq_one.1 (h_step_15320 c hc)
    have h_step_49239 : C0.ι (aeval P.B.τ (Hc * aux_sym_8618) ^ (P.m + 1) * f) ∉ O := by
      rw [hmem]
      exact not_le.2 h_step_25268
    apply h_step_49239
    have h_step_5900 : ∀ Y : aux_sym_6047 n, ∀ H : MvPolynomial (Fin n) ℤ,
        aeval Y.τ H = aeval Y.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
      fun Y H => (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
    have h_step_22516 : ∀ H : MvPolynomial (Fin n) ℤ, O.valuation (aeval C0.Y.τ H) ≤ 1 := fun H =>
      (O.valuation_le_one_iff _).2
        (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aeval_mem_of_mvpoly_lem_46 O _ hcont.2 H)
    by_cases h_step_370 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) (Hc * aux_sym_8618)
    ·
      set aux_sym_9333 := O.comap C0.ι with h_step_6769
      have hm0 : ∀ x, C0.ι x ∈ O ↔ x ∈ aux_sym_9333 := fun x => ValuationSubring.mem_comap.symm
      have h_step_17208 : ∀ r : ℚ, (r : P.B.K) ∈ aux_sym_9333 := fun r => by
        rw [← hm0, map_ratCast]; exact hcont.1 r
      obtain ⟨C, hC, aux_sym_1772, h_step_24104, hcomap⟩ := P.cover aux_sym_9333 h_step_17208
      have aux_sym_3668 : ∀ x, C.ι x ∈ aux_sym_1772 ↔ x ∈ aux_sym_9333 := fun x => by
        rw [← hcomap, ValuationSubring.mem_comap]
      have aux_sym_1558 := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.transfer C0.ι aux_sym_9333 O hm0
      have aux_sym_7983 := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.transfer C.ι aux_sym_9333 aux_sym_1772 aux_sym_3668
      have h_step_3693 : AuxNs711 aux_sym_1772 C.Y.τ := by
        refine ⟨h_step_24104.1, fun j => ?_⟩
        rw [← congrFun C.map j, Function.comp_apply, aux_sym_3668, ← hm0]
        rw [← Function.comp_apply (f := C0.ι), C0.map]
        exact hcont.2 j
      have h_step_13853 : aux_sym_1772.valuation (aeval C.Y.τ q') < 1 := by
        rw [← h_step_20136 C q']
        refine (aux_sym_7983 _).2.2.2 ((aux_sym_1558 _).2.2.1 ?_)
        rw [h_step_20136 C0 q']
        exact h_step_41200
      have h_step_4956 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c →
          aux_sym_1772.valuation (aeval C.Y.τ c) = 1 := by
        intro c hc
        rw [← h_step_20136 C c]
        refine (aux_sym_7983 _).2.1.2 ((aux_sym_1558 _).2.1.1 ?_)
        rw [h_step_20136 C0 c]
        exact h_step_21058 c hc
      obtain ⟨h_step_29320, h_step_11388⟩ := (hDL n C.Y aux_sym_1772).1 q' hq' h_step_3693 h_step_13853 h_step_4956
      obtain ⟨u, hu⟩ := hf.1 C hC aux_sym_1772 h_step_29320 h_step_24104
      have aux_sym_514 := h_step_47618 C hC aux_sym_1772 h_step_3693.2 _ (aux_sym_7163 C hC).2
      have h_step_49664 : aux_sym_1772.valuation (aeval C.Y.τ q') * aux_sym_1772.valuation (auxDef_13294 C.Y.D u) ≤ 1 := by
        rw [← map_mul]; exact (aux_sym_1772.valuation_le_one_iff _).2 (h_step_11388 u)
      obtain ⟨r, hr⟩ := h_step_370
      have hr1 : aux_sym_1772.valuation (aeval C.Y.τ r) ≤ 1 := by
        rw [aux_sym_1772.valuation_le_one_iff, aeval_def]
        exact MvPolynomial.eval₂_mem (fun i _ => by simpa using h_step_3693.1 (r.coeff i)) h_step_3693.2
      have hu2 : aux_sym_1772.valuation (aeval C.Y.τ aux_sym_8618) ≤ 1 := (aux_sym_1772.valuation_le_one_iff _).2
        (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aeval_mem_of_mvpoly_lem_46 aux_sym_1772 _ h_step_3693.2 aux_sym_8618)
      have h_step_16007 : aux_sym_1772.valuation (aeval C.Y.τ (Hc * aux_sym_8618)) ≤ aux_sym_1772.valuation (aeval C.Y.τ q') := by
        rw [h_step_5900 C.Y, hr, map_mul, map_mul]
        exact mul_le_of_le_one_right' hr1
      have h_step_43722 : C.a ≠ 0 := P.ne C hC
      have hmid : aux_sym_1772.valuation (aeval C.Y.τ (Hc * aux_sym_8618)) * aux_sym_1772.valuation (C.ι f) ≤
          aux_sym_1772.valuation (aeval C.Y.τ Hc * (C.a)⁻¹) * aux_sym_1772.valuation (C.a * C.ι f) := by
        rw [← map_mul, ← map_mul]
        have he : aeval C.Y.τ Hc * (C.a)⁻¹ * (C.a * C.ι f) = aeval C.Y.τ Hc * C.ι f := by
          field_simp
        rw [he, map_mul, map_mul, map_mul]
        exact mul_le_mul' (mul_le_of_le_one_right' hu2) le_rfl
      rw [hm0, ← aux_sym_3668, ← aux_sym_1772.valuation_le_one_iff, map_mul C.ι, map_pow C.ι, h_step_20136 C (Hc * aux_sym_8618),
        map_mul aux_sym_1772.valuation, map_pow aux_sym_1772.valuation]
      calc aux_sym_1772.valuation (aeval C.Y.τ (Hc * aux_sym_8618)) ^ (P.m + 1) * aux_sym_1772.valuation (C.ι f)
          = aux_sym_1772.valuation (aeval C.Y.τ (Hc * aux_sym_8618)) ^ P.m *
            (aux_sym_1772.valuation (aeval C.Y.τ (Hc * aux_sym_8618)) * aux_sym_1772.valuation (C.ι f)) := by
            rw [pow_succ, mul_assoc]
        _ ≤ aux_sym_1772.valuation (aeval C.Y.τ q') ^ P.m *
            (1 * aux_sym_1772.valuation (auxDef_13294 C.Y.D u) ^ P.m) :=
            mul_le_mul' (pow_le_pow_left' h_step_16007 _) (hmid.trans (mul_le_mul' aux_sym_514 hu))
        _ = (aux_sym_1772.valuation (aeval C.Y.τ q') * aux_sym_1772.valuation (auxDef_13294 C.Y.D u)) ^ P.m := by
            rw [one_mul, mul_pow]
        _ ≤ 1 := pow_le_one' h_step_49664 _
    ·
      have h_step_6656 : O.valuation (aeval C0.Y.τ (Hc * aux_sym_8618)) = 1 := by
        rw [h_step_5900]; exact h_step_21058 _ h_step_370
      rw [map_mul, map_mul] at h_step_6656
      have h_step_25792 : O.valuation (aeval C0.Y.τ Hc) = 1 :=
        _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_eq_lem_14335 (h_step_22516 Hc) (h_step_22516 aux_sym_8618) h_step_6656
      have h_step_28497 : O.valuation (aeval C0.Y.τ aux_sym_8618) = 1 :=
        _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_eq_lem_14335 (h_step_22516 aux_sym_8618) (h_step_22516 Hc)
          (by rw [mul_comm]; exact h_step_6656)
      obtain ⟨aux_sym_2075, -⟩ := (hDL n C0.Y O).1 q' hq' hcont h_step_41200 h_step_21058
      have aux_sym_9449 : ∀ i, C0.t i ∈ O := by
        intro i
        have := h_step_47618 C0 h_step_54575 O hcont.2 _ ((aux_sym_7163 C0 h_step_54575).1 i)
        rwa [map_mul, h_step_25792, one_mul, O.valuation_le_one_iff] at this
      have h_step_25762 : O.valuation (C0.a)⁻¹ ≤ 1 := by
        have := h_step_47618 C0 h_step_54575 O hcont.2 _ (aux_sym_7163 C0 h_step_54575).2
        rwa [map_mul, h_step_25792, one_mul] at this
      obtain ⟨u, hu1, h_step_36575⟩ := hf.2 C0 aux_sym_9176 O aux_sym_2075 ⟨hcont.1, aux_sym_9449⟩
      have aux_sym_2511 := h_step_19112 O hcont h_step_28497
      have h_step_5034 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
        rw [hmem, map_div₀, hy, div_one]
        exact (hmem _).1 hx
      have h_step_2030 : ∀ z ∈ B, v z = 1 → ∀ j, C0.Y.D j z / z ∈ O := by
        intro z hz aux_sym_10234 j
        obtain ⟨c, hc, hint⟩ := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.clear C0.Y.τ _ hq
          R hR z ((hB z).1 hz)
        have hc1 := h_step_4232 c hc
        have h_step_42472 : v (aeval C0.Y.τ c * z) = 1 := by rw [map_mul, hc1, aux_sym_10234, one_mul]
        have h1 : C0.Y.D j (aeval C0.Y.τ c * z) ∈ O := aux_sym_2511 _ hint j
        have h2 : C0.Y.D j (aeval C0.Y.τ c) ∈ O :=
          aux_sym_2511 _ (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.of_subalgebra_lem_53 _
            (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_sym_8037 C0.Y.τ c)) j
        have h_step_4310 : aeval C0.Y.τ c ≠ 0 := fun h => by simp [h] at hc1
        have h_step_14590 : z ≠ 0 := fun h => by simp [h] at aux_sym_10234
        have aux_sym_8526 : C0.Y.D j z / z = C0.Y.D j (aeval C0.Y.τ c * z) / (aeval C0.Y.τ c * z) -
            C0.Y.D j (aeval C0.Y.τ c) / aeval C0.Y.τ c := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          field_simp
          ring
        rw [aux_sym_8526]
        exact sub_mem (h_step_5034 _ _ h1 h_step_42472) (h_step_5034 _ _ h2 hc1)
      have hentry : ∀ j i, C0.Y.D j (u i) / u i ∈ O := by
        intro j i
        have h_step_46587 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu1 i)
        obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) h_step_46587
        have h_step_8747 : b ≠ 0 := fun h => by simp [h] at hvb
        have hva : v a = 1 := by rw [← hab, map_mul, h_step_46587, hvb, one_mul]
        have hy : u i = a / b := (eq_div_iff h_step_8747).2 hab
        have aux_sym_8526 : C0.Y.D j (u i) / u i = C0.Y.D j a / a - C0.Y.D j b / b := by
          have hane : a ≠ 0 := fun h => by simp [h] at hva
          rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          field_simp
        rw [aux_sym_8526]
        exact sub_mem (h_step_2030 a ha hva j) (h_step_2030 b hb hvb j)
      have h_step_55136 : O.valuation (auxDef_13294 C0.Y.D u) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (_root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.det_lem_55 O _
          fun j i => hentry j i)
      rw [← O.valuation_le_one_iff, map_mul C0.ι, map_pow C0.ι, h_step_20136 C0 (Hc * aux_sym_8618),
        map_mul O.valuation, map_pow O.valuation, map_mul (aeval C0.Y.τ), map_mul O.valuation,
        h_step_25792, h_step_28497, one_mul, one_pow, one_mul]
      have he : C0.ι f = (C0.a)⁻¹ * (C0.a * C0.ι f) := by field_simp
      rw [he, map_mul]
      calc O.valuation (C0.a)⁻¹ * O.valuation (C0.a * C0.ι f)
          ≤ 1 * O.valuation (auxDef_13294 C0.Y.D u) ^ P.m := mul_le_mul' h_step_25762 h_step_36575
        _ ≤ 1 := by rw [one_mul]; exact pow_le_one' h_step_55136 _
  have h_step_26672 : ∀ C : AuxStruct121 P.B, ∀ k, C.Y.τ k = C.ι (P.B.τ k) := fun C k => (congrFun C.map k).symm
  set E := P.m * (Hc * aux_sym_8618).totalDegree + aux_sym_8618.totalDegree + G (G s) with h_step_41183
  have hdc : Hc.totalDegree ≤ G^[2] s := h_step_29896.1
  have hdu : aux_sym_8618.totalDegree ≤ G^[1] s := h_step_43603.1
  have h_step_39596 : (Hc * aux_sym_8618).totalDegree ≤ G^[3] s :=
    (totalDegree_mul _ _).trans (hG.aux_sym_266 hdc (hG.up hdu (by norm_num)))
  have aux_sym_1236 : P.m ≤ G^[3] s := hms.trans (hG.aux_sym_582 3 s)
  have aux_sym_3652 : E ≤ G^[6] s :=
    hG.aux_sym_266 (hG.aux_sym_266 (hG.aux_sym_351 aux_sym_1236 h_step_39596) (hG.up hdu (by norm_num)))
      (hG.up (show G (G s) ≤ G^[2] s from le_rfl) (by norm_num))
  set s' := G^[6] s with hs'
  have hinf : ∀ f, P.AuxNs6072 1 f → ∀ l O, auxDef_12910 P.B.τ l O →
      aeval P.B.τ (Hc * aux_sym_8618) ^ (P.m + 1) * f / P.B.τ l ^ s' ∈ O := by
    intro f hf l O hO
    simp only [AuxNs425.AuxNs6072, mul_one, pow_one] at hf
    have hQ : ∀ r : ℚ, (r : P.B.K) ∈ O := (hO 0).1.1
    obtain ⟨C, hC, aux_sym_1772, h_step_24104, hcomap⟩ := P.cover O hQ
    have aux_sym_3668 : ∀ x, C.ι x ∈ aux_sym_1772 ↔ x ∈ O := fun x => by
      rw [← hcomap, ValuationSubring.mem_comap]
    have tr := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.transfer C.ι O aux_sym_1772 aux_sym_3668
    have hz2 : C.ι ∘ Function.update P.B.τ l (P.B.τ l)⁻¹ =
        Function.update C.Y.τ l (C.Y.τ l)⁻¹ := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [h_step_26672 C]
      · simp [Function.update_of_ne hk, h_step_26672 C]
    have hAI : auxDef_12910 C.Y.τ l aux_sym_1772 := by
      show ∀ h, mvpolyAevalDef_50 h aux_sym_1772 (Function.update C.Y.τ l (C.Y.τ l)⁻¹) l
      rw [← hz2]
      intro h
      obtain ⟨⟨-, aux_sym_514⟩, hlt, h_step_51652⟩ := hO h
      refine ⟨⟨h_step_24104.1, fun j => (aux_sym_3668 _).2 (aux_sym_514 j)⟩, (tr _).2.2.2 hlt, fun c hcb hcd => ?_⟩
      rw [← _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aeval_eq_of_mvpoly_ring_hom_lem_16]
      exact (tr _).2.1.2 (h_step_51652 c hcb hcd)
    obtain ⟨h_step_29320, h_step_11388⟩ := (hDL n C.Y aux_sym_1772).2.1 l hAI
    obtain ⟨u, hu⟩ := hf.1 C hC aux_sym_1772 h_step_29320 h_step_24104
    have aux_sym_9303 : aux_sym_1772.valuation (auxDef_13294 C.Y.D u) ≤ 1 := (aux_sym_1772.valuation_le_one_iff _).2 (h_step_11388 u)
    obtain ⟨⟨-, h_step_18726⟩, h_step_14694, -⟩ := hAI 0
    have h_step_21148 : ∀ k, k ≠ l → C.Y.τ k ∈ aux_sym_1772 := fun k hk => by
      simpa [Function.update_of_ne hk] using h_step_18726 k
    have h_step_31128 : C.Y.τ l ≠ 0 := C.Y.basis.1.ne_zero l
    have hlt' : aux_sym_1772.valuation (C.Y.τ l)⁻¹ < 1 := by simpa using h_step_14694
    set T := aux_sym_1772.valuation (C.Y.τ l) with hT
    have aux_sym_9572 : 1 ≤ T := le_of_lt ((Valuation.one_lt_val_iff _ h_step_31128).2 hlt')
    have aux_sym_7917 : ∀ k, aux_sym_1772.valuation (C.Y.τ k) ≤ T := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · exact ((aux_sym_1772.valuation_le_one_iff _).2 (h_step_21148 k hk)).trans aux_sym_9572
    have aux_sym_514 := h_step_15638 C.Y aux_sym_1772 _ (aux_sym_7163 C hC).2 T aux_sym_9572 aux_sym_7917
    have hH := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aeval_le_lem_5 aux_sym_1772 C.Y.τ l h_step_21148 aux_sym_9572
      (Hc * aux_sym_8618)
    have h_step_11704 := _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aeval_le_lem_5 aux_sym_1772 C.Y.τ l h_step_21148 aux_sym_9572
      aux_sym_8618
    have h_step_43722 : C.a ≠ 0 := P.ne C hC
    have aux_sym_8526 : C.ι (aeval P.B.τ (Hc * aux_sym_8618) ^ (P.m + 1) * f) =
        aeval C.Y.τ (Hc * aux_sym_8618) ^ P.m * aeval C.Y.τ aux_sym_8618 * (aeval C.Y.τ Hc * (C.a)⁻¹) *
          (C.a * C.ι f) := by
      rw [map_mul C.ι, map_pow C.ι, h_step_20136 C (Hc * aux_sym_8618), map_mul (aeval C.Y.τ)]
      field_simp
      ring
    have aux_sym_1515 : aux_sym_1772.valuation (C.ι (aeval P.B.τ (Hc * aux_sym_8618) ^ (P.m + 1) * f)) ≤ T ^ E := by
      rw [aux_sym_8526, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ (T ^ (Hc * aux_sym_8618).totalDegree) ^ P.m * T ^ aux_sym_8618.totalDegree * T ^ G (G s) * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hH _) h_step_11704) aux_sym_514)
              (hu.trans (pow_le_one' aux_sym_9303 _))
        _ = T ^ E := by
            rw [mul_one, ← pow_mul, ← pow_add, ← pow_add, h_step_41183, Nat.mul_comm P.m]
    rw [← aux_sym_3668, map_div₀, map_pow, ← h_step_26672 C l, ← aux_sym_1772.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < T ^ s' := lt_of_lt_of_le zero_lt_one (one_le_pow₀ aux_sym_9572)
    exact (div_le_one₀ hpos).2 (aux_sym_1515.trans (pow_le_pow_right₀ aux_sym_9572 aux_sym_3652))
  have h_step_12305 : AuxNs4866 s' P.B.τ :=
    _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_sym_5411 (hG.aux_sym_582 6 s) hBs
  obtain ⟨N, e, he, h_step_26873⟩ := (h_step_27164 s' n P.B h_step_12305).2.1
  have h_step_31999 : G s' = G^[7] s := (Function.iterate_succ_apply' G 6 s).symm
  have hc0 : aeval P.B.τ (Hc * aux_sym_8618) ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply mul_ne_zero h_step_30118 h_step_6702
    have := (injective_iff_map_eq_zero _).1 P.B.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have h_step_53716 : aux_sym_388 (G (G s) + G s) (Hc * aux_sym_8618) :=
    (aux_lem_31905 (Fin n) Empty _ _ Hc aux_sym_8618).2.2.2.2.2.2.1 h_step_29896 h_step_43603
  have hHp := (aux_lem_31905 (Fin n) Empty (G (G s) + G s) 0 (Hc * aux_sym_8618) (Hc * aux_sym_8618)).2.2.2.2.2.2.2.1
    h_step_53716 (P.m + 1)
  have aux_sym_2965 : (P.m + 1) * (G (G s) + G s) ≤ G s' := by
    rw [h_step_31999]
    have h1 : P.m + 1 ≤ G^[1] s := by
      have := hG.aux_sym_117 s; simp only [Function.iterate_one]; omega
    refine hG.up (i := 4) (hG.aux_sym_351 (hG.up (i := 1) h1 (by norm_num))
      (hG.aux_sym_266 (show G (G s) ≤ G^[2] s from le_rfl)
        (hG.up (i := 1) (show G s ≤ G^[1] s from le_rfl) (by norm_num)))) (by norm_num)
  have aux_sym_6184 : aux_sym_388 (G s') ((Hc * aux_sym_8618) ^ (P.m + 1)) :=
    (aux_lem_31905 (Fin n) Empty _ _ ((Hc * aux_sym_8618) ^ (P.m + 1)) ((Hc * aux_sym_8618) ^ (P.m + 1))).1 aux_sym_2965 hHp
  obtain ⟨aux_sym_7635, -⟩ := P.one
  let aux_sym_5432 : AuxNs1828 := AuxNs1828.mk (K := P.B.K) (τ := Fin n) P.B.τ hBs.1
  have h_step_52148 : ∀ k, aux_sym_9536 (G s') P.B.τ (P.B.τ k) := fun k =>
    _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_sym_10705
      (hG.1 (hG.aux_sym_582 6 s))
      ((h_step_32240 aux_sym_5432 s (P.y aux_sym_7635) (P.y aux_sym_7635) (aux_sym_8175.2 aux_sym_7635) (aux_sym_8175.2 aux_sym_7635)).2.2.2.2.1 k)
  have h_step_50180 : AuxNs32.aux_sym_309 G := h_step_4500.2.1
  set c := aeval P.B.τ (Hc * aux_sym_8618) ^ (P.m + 1) with h_step_47321
  have hc' : c ≠ 0 := pow_ne_zero _ hc0
  refine ⟨N, fun i => e i * c⁻¹, ⟨he.1.trans ?_, fun i => ?_⟩, ?_⟩
  · rw [h_step_31999]; exact h_step_51950.le (i := 7) le_rfl (by norm_num)
  · let w : Option (Fin n) → P.B.K := fun o => o.elim (e i) P.B.τ
    have hw : ∀ o, aux_sym_9536 (G s') aux_sym_5432.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_step_52148 k
    have hq : AuxNs6360 (G s') w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some ((Hc * aux_sym_8618) ^ (P.m + 1)), ?_,
        (aux_lem_31905 (Fin n) (Option (Fin n)) (G s') 0 ((Hc * aux_sym_8618) ^ (P.m + 1))
          ((Hc * aux_sym_8618) ^ (P.m + 1))).2.2.2.2.2.2.2.2.2.1 aux_sym_6184 some, ?_, ?_⟩
      · have h1 := (aux_lem_31905 (Option (Fin n)) Empty 0 0 0 0).2.2.1 none
        exact (aux_lem_31905 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.aux_sym_117 s'; omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_step_47321] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) ((Hc * aux_sym_8618) ^ (P.m + 1)) = c := by
          simp [w, Function.comp_def, h_step_47321]
        rw [this]; simp [w]; field_simp
    have := (h_step_50180 aux_sym_5432 (G s') (Option (Fin n))).1 w (e i * c⁻¹) hw hq
    refine _root_.aux_sym_5167.aux_sym_7962.Cone.AuxNs4424.aux_sym_10705 ?_ this
    rw [h_step_31999]
    exact h_step_51950.le (i := 8) (show G (G^[7] s) ≤ G^[8] s from
      (Function.iterate_succ_apply' G 7 s).symm.le) (by norm_num)
  · intro f hf
    have hx := h_step_26873 (c * f) (hint f hf) (hinf f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end aux_sym_5167.aux_sym_7962.Cone
