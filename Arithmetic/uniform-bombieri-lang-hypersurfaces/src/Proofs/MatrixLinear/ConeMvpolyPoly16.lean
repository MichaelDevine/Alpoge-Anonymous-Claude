import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace MatrixLinearNs1778

variable {K : Type} [Field K] [CharZero K]

def mvpolyPolyDef_16 : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem mvpoly_poly_prop_lem_344 {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (mvpolyPolyDef_16 (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem mvpoly_poly_prop_lem_44 {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (mvpolyPolyDef_16 (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem matrix_linear_mem_lem_2212 {S : Set K} {x : K}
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

theorem matrix_linear_mem_lem_2772 {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply matrix_linear_mem_lem_2212
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem polynomial_rings_prop_lem_1866 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def IsTensorLiouvilleEqPred10 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem matrix_linear_prop_lem_1936 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (IsTensorLiouvilleEqPred10 A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem core_arithmetic_prop_lem_2166 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (IsTensorLiouvilleEqPred10 A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (IsTensorLiouvilleEqPred10 A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem polynomial_rings_prop_lem_1808 {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := mvpoly_poly_prop_lem_44 p
    rw [mvpoly_poly_prop_lem_344] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => core_arithmetic_prop_lem_2166 _ _ (fun y hy => matrix_linear_mem_lem_2772 hy)
      (halg.isAlgebraic x)⟩

theorem matrix_linear_prop_lem_34 {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem val_mem_lem_76 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem det_card_mem_of_submodule_matrix_lem {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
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
  choose A AbelianHeightsNs314 h_step_hyp_16512 hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), AbelianHeightsNs314 k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact h_step_hyp_16512 k hk
  set c := ∏ k ∈ Finset.range (N + 1), AbelianHeightsNs314 k with h_step_hyp_53444
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have h_step_hyp_18768 : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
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
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, AbelianHeightsNs314 j) := by
        have hc : c = AbelianHeightsNs314 k * ∏ j ∈ (Finset.range (N + 1)).erase k, AbelianHeightsNs314 j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 T _) (pow_mem (artin_galois_mem_of_mvpoly_poly_lem_90 T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, h_eq_hyp_5318⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_step_hyp_18768
  refine ⟨Q, h_eq_hyp_5318, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact witt_subspace_prop_of_mvpoly_poly_lem_138


theorem combinatorics_graph_prop_lem_1172 (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hS]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem matrix_linear_eq_of_mvpoly_poly_lem_220 {L R σ : Type} [Field L] [CommRing R] [Algebra R K] [Algebra R L]
    [Subsingleton (R →+* L)] (ι : K →+* L) (τ : σ → K) (H : MvPolynomial σ R) :
    ι (aeval τ H) = aeval (ι ∘ τ) H := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem matrix_linear_prop_lem_2570 {L : Type} [Field L] [CharZero L] {n : ℕ} (ι : K →+* L)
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

theorem mvpoly_poly_mem_lem_236 {σ : Type} (O : ValuationSubring K) (τ : σ → K) (hτ : ∀ i, τ i ∈ O)
    (H : MvPolynomial σ ℤ) : aeval τ H ∈ O := by
  rw [aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => by simpa using intCast_mem O (H.coeff i)) hτ

theorem val_iff_lem_448 (O : ValuationSubring K) (x : K) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    exact val_mem_lem_76 O.valuation ((O.valuation_le_one_iff _).2 h1) ((O.valuation_le_one_iff _).2 h2) hx

theorem transfer {L : Type} [Field L] [CharZero L] (ι : K →+* L) (O : ValuationSubring K)
    (O' : ValuationSubring L) (h : ∀ x, ι x ∈ O' ↔ x ∈ O) (x : K) :
    (O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1) ∧ (O'.valuation (ι x) = 1 ↔ O.valuation x = 1) ∧
    (O'.valuation (ι x) < 1 ↔ O.valuation x < 1) := by
  have h1 : O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1 := by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, h]
  have h2 : O'.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    rw [val_iff_lem_448, val_iff_lem_448, ← map_inv₀, h, h, map_ne_zero]
  refine ⟨h1, h2, ?_⟩
  simp only [lt_iff_le_and_ne, ne_eq, h1, h2]

theorem matrix_linear_eq_lem_12128 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

theorem artin_galois_prop_lem_3028 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (combinatorics_graph_eq_lem_6106 _ Empty g g' P P).1 h hb, h0⟩

theorem matrix_linear_prop_lem_1156 {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g') (hz : CoreArithmeticNs2844 g z) :
    CoreArithmeticNs2844 g' z := by
  obtain ⟨h1, h2, k, hk, w, hw, hg⟩ := hz
  exact ⟨h1, h2.trans h, k, hk.trans h, w, fun l => artin_galois_prop_lem_3028 h (hw l), hg⟩

theorem tot_deg_val_le_of_mvpoly_poly_lem {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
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

end MatrixLinearNs1778

theorem MatrixLinearNs1778 : IsPolynomialRingsEqPred1342 := by
  intro h_eq_hyp_7458 hML hDL G G' h_step_hyp_58680 h_eq_hyp_746 h_step_hyp_30772 h_step_hyp_9172 s n P hP
  obtain ⟨hBs, polynomial_rings_eq_lem_5492, hms, hCs⟩ := hP
  have hG : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  obtain ⟨C0, val_fld_5594⟩ := P.nonempty
  have h_mem_hyp_4236 : C0 ∈ P.log := P.sub val_fld_5594
  obtain ⟨MatrixLinearNs2250, h_lt_hyp_266, h_step_hyp_49280, h_step_hyp_21600⟩ := (h_step_hyp_30772 s n C0.Y (hCs C0 h_mem_hyp_4236).1).1
  have hns : n ≤ G s := hBs.2.1.trans (hG.core_arithmetic_le_lem_36 s).le
  obtain ⟨Hc, h_le_hyp_8412, h_le_hyp_8350, -, h_step_hyp_17736⟩ := h_step_hyp_9172 (G s) n hns
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := h_eq_hyp_746.1
  have core_arithmetic_prop_lem_2528 : ∀ C ∈ P.log, (∀ i, AlgOfSize (G s) C.Y.τ (C.t i)) ∧
      AlgOfSize (G s) C.Y.τ (C.a)⁻¹ := by
    intro C hC
    obtain ⟨h_step_hyp_32108, htF, haS⟩ := hCs C hC
    let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk (K := C.Y.K) (τ := Fin n) C.Y.τ h_step_hyp_32108.1
    exact ⟨fun i => _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.artin_galois_prop_lem_3028
      (hG.core_arithmetic_le_lem_36 s).le (htF.2 i), (h_mem_hyp_2498 E s C.a C.a haS haS).2.2.2.1⟩
  have h_closed_hyp_114 : ∀ C ∈ P.log, ∀ O : ValuationSubring C.Y.K, (∀ l, C.Y.τ l ∈ O) →
      ∀ x, AlgOfSize (G s) C.Y.τ x → O.valuation (aeval C.Y.τ Hc * x) ≤ 1 := by
    intro C _ O hO x hx
    have := h_step_hyp_17736 C.Y O x hx 1 le_rfl (fun l => (O.valuation_le_one_iff _).2 (hO l))
    rwa [one_pow] at this
  have h_ne_zero_hyp_1808 : C0.a ≠ 0 := P.ne C0 h_mem_hyp_4236
  have h_witt_eq_hyp_4 : ∀ C : ComplexAnalyticNs64 P.B, ∀ {R : Type} [CommRing R] [Algebra R P.B.K] [Algebra R C.Y.K]
      [Subsingleton (R →+* C.Y.K)] (c : MvPolynomial (Fin n) R),
      C.ι (aeval P.B.τ c) = aeval C.Y.τ c := by
    intro C R _ _ _ _ c
    rw [_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_eq_of_mvpoly_poly_lem_220, C.map]
  have hint : ∀ f, P.CoreArithmeticNs3540 1 f →
      IsIntegral (ring P.B.τ) (aeval P.B.τ (Hc * MatrixLinearNs2250) ^ (P.m + 1) * f) := by
    intro f hf
    simp only [PolynomialRingsNs108.CoreArithmeticNs3540, mul_one, pow_one] at hf
    by_contra hρ
    have h_le_hyp_10960 : ¬ IsIntegral (ring C0.Y.τ) (C0.ι (aeval P.B.τ (Hc * MatrixLinearNs2250) ^ (P.m + 1) * f)) := by
      intro h
      apply hρ
      refine _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_prop_lem_2570 C0.ι P.B.τ _ ?_
      rwa [C0.map]
    have h_step_hyp_44922 := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.polynomial_rings_prop_lem_1808
      C0.Y.basis
    obtain ⟨q, v, R, B, e, hq, h_val_lt_hyp_10, h_le_hyp_120, hR, hB, -, h_step_hyp_31994, hunit⟩ :=
      h_eq_hyp_7458 C0.Y.K ⊥ (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.combinatorics_graph_prop_lem_1172 C0.Y.fg) n
        C0.Y.τ h_step_hyp_44922 _ (fun h => h_le_hyp_10960 (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_prop_lem_1936
          _ _ (fun x hx =>
            _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_mem_lem_2212 hx) h))
    obtain ⟨q', rfl⟩ := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpoly_poly_prop_lem_44 q
    have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin n)
      (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpolyPolyDef_16 (K := C0.Y.K)))).1 hq
    set O := v.valuationSubring with h_step_hyp_53412
    have hE := v.isEquiv_valuation_valuationSubring
    have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
    have h_supp_mem_hyp_58 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
      h_step_hyp_31994 x ((hB x).2 (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.polynomial_rings_prop_lem_1866 R hx))
    have h_step_hyp_15378 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        aeval C0.Y.τ c ∈ R :=
      fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
    have h_step_hyp_41750 : ∀ c : MvPolynomial (Fin n) ℚ, v (aeval C0.Y.τ c) ≤ 1 := fun c => by
      rw [← _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpoly_poly_prop_lem_344]
      exact h_supp_mem_hyp_58 _ (h_step_hyp_15378 _)
    have h_step_hyp_4822 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        ¬ MvPolynomial.mapEquiv (Fin n)
          (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpolyPolyDef_16 (K := C0.Y.K)) q' ∣ c →
        v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      have coeff_ne_zero_of_val_lem : aeval C0.Y.τ c ≠ 0 := by
        intro h0
        apply hc
        rw [algebraicIndependent_iff.1 h_step_hyp_44922.1 c h0]
        exact dvd_zero _
      have hinv : (aeval C0.Y.τ c)⁻¹ ∈ R :=
        (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ coeff_ne_zero_of_val_lem]⟩
      exact _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.val_mem_lem_76 v
        (h_supp_mem_hyp_58 _ (h_step_hyp_15378 c)) (h_supp_mem_hyp_58 _ hinv) coeff_ne_zero_of_val_lem
    have h_step_hyp_17356 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      rw [← _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpoly_poly_prop_lem_344]
      exact h_step_hyp_4822 _ (by rwa [map_dvd_iff])
    have hcont : SchemesCurvesSchemeNs O C0.Y.τ := by
      refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
      · have h : (r : C0.Y.K) = aeval C0.Y.τ (MvPolynomial.C r) := by
          rw [aeval_C]
          exact (eq_ratCast (algebraMap ℚ C0.Y.K) r).symm
        rw [h]
        exact h_step_hyp_41750 _
      · have h : C0.Y.τ j = aeval C0.Y.τ (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) :=
          (aeval_X _ _).symm
        rw [h]
        exact h_step_hyp_41750 _
    have h_val_hyp_248 : O.valuation (aeval C0.Y.τ q') < 1 := by
      rw [_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpoly_poly_prop_lem_344] at h_le_hyp_120
      exact hE.lt_one_iff_lt_one.1 h_le_hyp_120
    have h_step_hyp_23774 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → O.valuation (aeval C0.Y.τ c) = 1 :=
      fun c hc => hE.eq_one_iff_eq_one.1 (h_step_hyp_17356 c hc)
    have h_step_hyp_55614 : C0.ι (aeval P.B.τ (Hc * MatrixLinearNs2250) ^ (P.m + 1) * f) ∉ O := by
      rw [hmem]
      exact not_le.2 h_val_lt_hyp_10
    apply h_step_hyp_55614
    have h_ideal_hyp_20 : ∀ Y : CoreArithmeticNs2252 n, ∀ H : MvPolynomial (Fin n) ℤ,
        aeval Y.τ H = aeval Y.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
      fun Y H => (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
    have h_val_hyp_138 : ∀ H : MvPolynomial (Fin n) ℤ, O.valuation (aeval C0.Y.τ H) ≤ 1 := fun H =>
      (O.valuation_le_one_iff _).2
        (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpoly_poly_mem_lem_236 O _ hcont.2 H)
    by_cases h_ne_zero_hyp_4 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) (Hc * MatrixLinearNs2250)
    ·
      set MatrixLinearNs2470 := O.comap C0.ι with h_mem_hyp_552
      have hm0 : ∀ x, C0.ι x ∈ O ↔ x ∈ MatrixLinearNs2470 := fun x => ValuationSubring.mem_comap.symm
      have h_ne_zero_hyp_604 : ∀ r : ℚ, (r : P.B.K) ∈ MatrixLinearNs2470 := fun r => by
        rw [← hm0, map_ratCast]; exact hcont.1 r
      obtain ⟨C, hC, ConvexMeasureNs388, h_step_hyp_27258, hcomap⟩ := P.cover MatrixLinearNs2470 h_ne_zero_hyp_604
      have matrix_linear_eq_zero_lem_508 : ∀ x, C.ι x ∈ ConvexMeasureNs388 ↔ x ∈ MatrixLinearNs2470 := fun x => by
        rw [← hcomap, ValuationSubring.mem_comap]
      have polynomial_rings_mem_of_separable_val_lem := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.transfer C0.ι MatrixLinearNs2470 O hm0
      have mvpoly_poly_eq_lem_1896 := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.transfer C.ι MatrixLinearNs2470 ConvexMeasureNs388 matrix_linear_eq_zero_lem_508
      have h_step_hyp_4194 : SchemesCurvesSchemeNs ConvexMeasureNs388 C.Y.τ := by
        refine ⟨h_step_hyp_27258.1, fun j => ?_⟩
        rw [← congrFun C.map j, Function.comp_apply, matrix_linear_eq_zero_lem_508, ← hm0]
        rw [← Function.comp_apply (f := C0.ι), C0.map]
        exact hcont.2 j
      have h_val_hyp_80 : ConvexMeasureNs388.valuation (aeval C.Y.τ q') < 1 := by
        rw [← h_witt_eq_hyp_4 C q']
        refine (mvpoly_poly_eq_lem_1896 _).2.2.2 ((polynomial_rings_mem_of_separable_val_lem _).2.2.1 ?_)
        rw [h_witt_eq_hyp_4 C0 q']
        exact h_val_hyp_248
      have h_step_hyp_5660 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c →
          ConvexMeasureNs388.valuation (aeval C.Y.τ c) = 1 := by
        intro c hc
        rw [← h_witt_eq_hyp_4 C c]
        refine (mvpoly_poly_eq_lem_1896 _).2.1.2 ((polynomial_rings_mem_of_separable_val_lem _).2.1.1 ?_)
        rw [h_witt_eq_hyp_4 C0 c]
        exact h_step_hyp_23774 c hc
      obtain ⟨h_step_hyp_33278, h_log_eq_hyp_6⟩ := (hDL n C.Y ConvexMeasureNs388).1 q' hq' h_step_hyp_4194 h_val_hyp_80 h_step_hyp_5660
      obtain ⟨u, hu⟩ := hf.1 C hC ConvexMeasureNs388 h_step_hyp_33278 h_step_hyp_27258
      have norm_le_lem_26 := h_closed_hyp_114 C hC ConvexMeasureNs388 h_step_hyp_4194.2 _ (core_arithmetic_prop_lem_2528 C hC).2
      have h_val_hyp_306 : ConvexMeasureNs388.valuation (aeval C.Y.τ q') * ConvexMeasureNs388.valuation (matrixLinearDef_1496 C.Y.D u) ≤ 1 := by
        rw [← map_mul]; exact (ConvexMeasureNs388.valuation_le_one_iff _).2 (h_log_eq_hyp_6 u)
      obtain ⟨r, hr⟩ := h_ne_zero_hyp_4
      have hr1 : ConvexMeasureNs388.valuation (aeval C.Y.τ r) ≤ 1 := by
        rw [ConvexMeasureNs388.valuation_le_one_iff, aeval_def]
        exact MvPolynomial.eval₂_mem (fun i _ => by simpa using h_step_hyp_4194.1 (r.coeff i)) h_step_hyp_4194.2
      have hu2 : ConvexMeasureNs388.valuation (aeval C.Y.τ MatrixLinearNs2250) ≤ 1 := (ConvexMeasureNs388.valuation_le_one_iff _).2
        (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.mvpoly_poly_mem_lem_236 ConvexMeasureNs388 _ h_step_hyp_4194.2 MatrixLinearNs2250)
      have h_le_hyp_4384 : ConvexMeasureNs388.valuation (aeval C.Y.τ (Hc * MatrixLinearNs2250)) ≤ ConvexMeasureNs388.valuation (aeval C.Y.τ q') := by
        rw [h_ideal_hyp_20 C.Y, hr, map_mul, map_mul]
        exact mul_le_of_le_one_right' hr1
      have h_mem_hyp_3354 : C.a ≠ 0 := P.ne C hC
      have hmid : ConvexMeasureNs388.valuation (aeval C.Y.τ (Hc * MatrixLinearNs2250)) * ConvexMeasureNs388.valuation (C.ι f) ≤
          ConvexMeasureNs388.valuation (aeval C.Y.τ Hc * (C.a)⁻¹) * ConvexMeasureNs388.valuation (C.a * C.ι f) := by
        rw [← map_mul, ← map_mul]
        have he : aeval C.Y.τ Hc * (C.a)⁻¹ * (C.a * C.ι f) = aeval C.Y.τ Hc * C.ι f := by
          field_simp
        rw [he, map_mul, map_mul, map_mul]
        exact mul_le_mul' (mul_le_of_le_one_right' hu2) le_rfl
      rw [hm0, ← matrix_linear_eq_zero_lem_508, ← ConvexMeasureNs388.valuation_le_one_iff, map_mul C.ι, map_pow C.ι, h_witt_eq_hyp_4 C (Hc * MatrixLinearNs2250),
        map_mul ConvexMeasureNs388.valuation, map_pow ConvexMeasureNs388.valuation]
      calc ConvexMeasureNs388.valuation (aeval C.Y.τ (Hc * MatrixLinearNs2250)) ^ (P.m + 1) * ConvexMeasureNs388.valuation (C.ι f)
          = ConvexMeasureNs388.valuation (aeval C.Y.τ (Hc * MatrixLinearNs2250)) ^ P.m *
            (ConvexMeasureNs388.valuation (aeval C.Y.τ (Hc * MatrixLinearNs2250)) * ConvexMeasureNs388.valuation (C.ι f)) := by
            rw [pow_succ, mul_assoc]
        _ ≤ ConvexMeasureNs388.valuation (aeval C.Y.τ q') ^ P.m *
            (1 * ConvexMeasureNs388.valuation (matrixLinearDef_1496 C.Y.D u) ^ P.m) :=
            mul_le_mul' (pow_le_pow_left' h_le_hyp_4384 _) (hmid.trans (mul_le_mul' norm_le_lem_26 hu))
        _ = (ConvexMeasureNs388.valuation (aeval C.Y.τ q') * ConvexMeasureNs388.valuation (matrixLinearDef_1496 C.Y.D u)) ^ P.m := by
            rw [one_mul, mul_pow]
        _ ≤ 1 := pow_le_one' h_val_hyp_306 _
    ·
      have h_le_hyp_1782 : O.valuation (aeval C0.Y.τ (Hc * MatrixLinearNs2250)) = 1 := by
        rw [h_ideal_hyp_20]; exact h_step_hyp_23774 _ h_ne_zero_hyp_4
      rw [map_mul, map_mul] at h_le_hyp_1782
      have h_val_hyp_162 : O.valuation (aeval C0.Y.τ Hc) = 1 :=
        _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_eq_lem_12128 (h_val_hyp_138 Hc) (h_val_hyp_138 MatrixLinearNs2250) h_le_hyp_1782
      have h_val_hyp_174 : O.valuation (aeval C0.Y.τ MatrixLinearNs2250) = 1 :=
        _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_eq_lem_12128 (h_val_hyp_138 MatrixLinearNs2250) (h_val_hyp_138 Hc)
          (by rw [mul_comm]; exact h_le_hyp_1782)
      obtain ⟨log_height_le_lem_26, -⟩ := (hDL n C0.Y O).1 q' hq' hcont h_val_hyp_248 h_step_hyp_23774
      have matrix_linear_exists_lem_1318 : ∀ i, C0.t i ∈ O := by
        intro i
        have := h_closed_hyp_114 C0 h_mem_hyp_4236 O hcont.2 _ ((core_arithmetic_prop_lem_2528 C0 h_mem_hyp_4236).1 i)
        rwa [map_mul, h_val_hyp_162, one_mul, O.valuation_le_one_iff] at this
      have h_val_hyp_160 : O.valuation (C0.a)⁻¹ ≤ 1 := by
        have := h_closed_hyp_114 C0 h_mem_hyp_4236 O hcont.2 _ (core_arithmetic_prop_lem_2528 C0 h_mem_hyp_4236).2
        rwa [map_mul, h_val_hyp_162, one_mul] at this
      obtain ⟨u, hu1, h_step_hyp_41426⟩ := hf.2 C0 val_fld_5594 O log_height_le_lem_26 ⟨hcont.1, matrix_linear_exists_lem_1318⟩
      have diff_deriv_eq_lem_12 := h_step_hyp_21600 O hcont h_val_hyp_174
      have h_mem_hyp_428 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
        rw [hmem, map_div₀, hy, div_one]
        exact (hmem _).1 hx
      have h_eq_hyp_322 : ∀ z ∈ B, v z = 1 → ∀ j, C0.Y.D j z / z ∈ O := by
        intro z hz matrix_linear_eq_lem_13028 j
        obtain ⟨c, hc, hint⟩ := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.clear C0.Y.τ _ hq
          R hR z ((hB z).1 hz)
        have hc1 := h_step_hyp_4822 c hc
        have h_step_hyp_48008 : v (aeval C0.Y.τ c * z) = 1 := by rw [map_mul, hc1, matrix_linear_eq_lem_13028, one_mul]
        have h1 : C0.Y.D j (aeval C0.Y.τ c * z) ∈ O := diff_deriv_eq_lem_12 _ hint j
        have h2 : C0.Y.D j (aeval C0.Y.τ c) ∈ O :=
          diff_deriv_eq_lem_12 _ (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.polynomial_rings_prop_lem_1866 _
            (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.artin_galois_mem_of_mvpoly_poly_lem_90 C0.Y.τ c)) j
        have h_ne_zero_hyp_144 : aeval C0.Y.τ c ≠ 0 := fun h => by simp [h] at hc1
        have h_step_hyp_16570 : z ≠ 0 := fun h => by simp [h] at matrix_linear_eq_lem_13028
        have coreArithmeticDef_2274 : C0.Y.D j z / z = C0.Y.D j (aeval C0.Y.τ c * z) / (aeval C0.Y.τ c * z) -
            C0.Y.D j (aeval C0.Y.τ c) / aeval C0.Y.τ c := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          field_simp
          ring
        rw [coreArithmeticDef_2274]
        exact sub_mem (h_mem_hyp_428 _ _ h1 h_step_hyp_48008) (h_mem_hyp_428 _ _ h2 hc1)
      have hentry : ∀ j i, C0.Y.D j (u i) / u i ∈ O := by
        intro j i
        have h_lt_hyp_1928 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu1 i)
        obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) h_lt_hyp_1928
        have h_step_hyp_9938 : b ≠ 0 := fun h => by simp [h] at hvb
        have hva : v a = 1 := by rw [← hab, map_mul, h_lt_hyp_1928, hvb, one_mul]
        have hy : u i = a / b := (eq_div_iff h_step_hyp_9938).2 hab
        have coreArithmeticDef_2274 : C0.Y.D j (u i) / u i = C0.Y.D j a / a - C0.Y.D j b / b := by
          have hane : a ≠ 0 := fun h => by simp [h] at hva
          rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          field_simp
        rw [coreArithmeticDef_2274]
        exact sub_mem (h_eq_hyp_322 a ha hva j) (h_eq_hyp_322 b hb hvb j)
      have h_step_hyp_62280 : O.valuation (matrixLinearDef_1496 C0.Y.D u) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (_root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.det_card_mem_of_submodule_matrix_lem O _
          fun j i => hentry j i)
      rw [← O.valuation_le_one_iff, map_mul C0.ι, map_pow C0.ι, h_witt_eq_hyp_4 C0 (Hc * MatrixLinearNs2250),
        map_mul O.valuation, map_pow O.valuation, map_mul (aeval C0.Y.τ), map_mul O.valuation,
        h_val_hyp_162, h_val_hyp_174, one_mul, one_pow, one_mul]
      have he : C0.ι f = (C0.a)⁻¹ * (C0.a * C0.ι f) := by field_simp
      rw [he, map_mul]
      calc O.valuation (C0.a)⁻¹ * O.valuation (C0.a * C0.ι f)
          ≤ 1 * O.valuation (matrixLinearDef_1496 C0.Y.D u) ^ P.m := mul_le_mul' h_val_hyp_160 h_step_hyp_41426
        _ ≤ 1 := by rw [one_mul]; exact pow_le_one' h_step_hyp_62280 _
  have h_step_hyp_30222 : ∀ C : ComplexAnalyticNs64 P.B, ∀ k, C.Y.τ k = C.ι (P.B.τ k) := fun C k => (congrFun C.map k).symm
  set E := P.m * (Hc * MatrixLinearNs2250).totalDegree + MatrixLinearNs2250.totalDegree + G (G s) with h_step_hyp_46612
  have hdc : Hc.totalDegree ≤ G^[2] s := h_le_hyp_8350.1
  have hdu : MatrixLinearNs2250.totalDegree ≤ G^[1] s := h_step_hyp_49280.1
  have h_le_hyp_11054 : (Hc * MatrixLinearNs2250).totalDegree ≤ G^[3] s :=
    (totalDegree_mul _ _).trans (hG.log_le_lem_14 hdc (hG.up hdu (by norm_num)))
  have prop_fld_212 : P.m ≤ G^[3] s := hms.trans (hG.core_arithmetic_le_lem_262 3 s)
  have val_fld_2138 : E ≤ G^[6] s :=
    hG.log_le_lem_14 (hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 prop_fld_212 h_le_hyp_11054) (hG.up hdu (by norm_num)))
      (hG.up (show G (G s) ≤ G^[2] s from le_rfl) (by norm_num))
  set s' := G^[6] s with hs'
  have hinf : ∀ f, P.CoreArithmeticNs3540 1 f → ∀ l O, IsSubmoduleEqPred28 P.B.τ l O →
      aeval P.B.τ (Hc * MatrixLinearNs2250) ^ (P.m + 1) * f / P.B.τ l ^ s' ∈ O := by
    intro f hf l O hO
    simp only [PolynomialRingsNs108.CoreArithmeticNs3540, mul_one, pow_one] at hf
    have hQ : ∀ r : ℚ, (r : P.B.K) ∈ O := (hO 0).1.1
    obtain ⟨C, hC, ConvexMeasureNs388, h_step_hyp_27258, hcomap⟩ := P.cover O hQ
    have matrix_linear_eq_zero_lem_508 : ∀ x, C.ι x ∈ ConvexMeasureNs388 ↔ x ∈ O := fun x => by
      rw [← hcomap, ValuationSubring.mem_comap]
    have tr := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.transfer C.ι O ConvexMeasureNs388 matrix_linear_eq_zero_lem_508
    have hz2 : C.ι ∘ Function.update P.B.τ l (P.B.τ l)⁻¹ =
        Function.update C.Y.τ l (C.Y.τ l)⁻¹ := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [h_step_hyp_30222 C]
      · simp [Function.update_of_ne hk, h_step_hyp_30222 C]
    have hAI : IsSubmoduleEqPred28 C.Y.τ l ConvexMeasureNs388 := by
      show ∀ h, IsMvpolyPolyValLtPred h ConvexMeasureNs388 (Function.update C.Y.τ l (C.Y.τ l)⁻¹) l
      rw [← hz2]
      intro h
      obtain ⟨⟨-, norm_le_lem_26⟩, hlt, h_nat_deg_hyp_74⟩ := hO h
      refine ⟨⟨h_step_hyp_27258.1, fun j => (matrix_linear_eq_zero_lem_508 _).2 (norm_le_lem_26 j)⟩, (tr _).2.2.2 hlt, fun c hcb hcd => ?_⟩
      rw [← _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_eq_of_mvpoly_poly_lem_220]
      exact (tr _).2.1.2 (h_nat_deg_hyp_74 c hcb hcd)
    obtain ⟨h_step_hyp_33278, h_log_eq_hyp_6⟩ := (hDL n C.Y ConvexMeasureNs388).2.1 l hAI
    obtain ⟨u, hu⟩ := hf.1 C hC ConvexMeasureNs388 h_step_hyp_33278 h_step_hyp_27258
    have val_fld_5668 : ConvexMeasureNs388.valuation (matrixLinearDef_1496 C.Y.D u) ≤ 1 := (ConvexMeasureNs388.valuation_le_one_iff _).2 (h_log_eq_hyp_6 u)
    obtain ⟨⟨-, h_step_hyp_21172⟩, h_eq_hyp_2556, -⟩ := hAI 0
    have h_ne_hyp_172 : ∀ k, k ≠ l → C.Y.τ k ∈ ConvexMeasureNs388 := fun k hk => by
      simpa [Function.update_of_ne hk] using h_step_hyp_21172 k
    have h_le_hyp_8702 : C.Y.τ l ≠ 0 := C.Y.basis.1.ne_zero l
    have hlt' : ConvexMeasureNs388.valuation (C.Y.τ l)⁻¹ < 1 := by simpa using h_eq_hyp_2556
    set T := ConvexMeasureNs388.valuation (C.Y.τ l) with hT
    have val_fld_5822 : 1 ≤ T := le_of_lt ((Valuation.one_lt_val_iff _ h_le_hyp_8702).2 hlt')
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ k, ConvexMeasureNs388.valuation (C.Y.τ k) ≤ T := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · exact ((ConvexMeasureNs388.valuation_le_one_iff _).2 (h_ne_hyp_172 k hk)).trans val_fld_5822
    have norm_le_lem_26 := h_step_hyp_17736 C.Y ConvexMeasureNs388 _ (core_arithmetic_prop_lem_2528 C hC).2 T val_fld_5822 supp_coeff_le_of_mvpoly_poly_lem_80
    have hH := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.tot_deg_val_le_of_mvpoly_poly_lem ConvexMeasureNs388 C.Y.τ l h_ne_hyp_172 val_fld_5822
      (Hc * MatrixLinearNs2250)
    have h_eq_hyp_2058 := _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.tot_deg_val_le_of_mvpoly_poly_lem ConvexMeasureNs388 C.Y.τ l h_ne_hyp_172 val_fld_5822
      MatrixLinearNs2250
    have h_mem_hyp_3354 : C.a ≠ 0 := P.ne C hC
    have coreArithmeticDef_2274 : C.ι (aeval P.B.τ (Hc * MatrixLinearNs2250) ^ (P.m + 1) * f) =
        aeval C.Y.τ (Hc * MatrixLinearNs2250) ^ P.m * aeval C.Y.τ MatrixLinearNs2250 * (aeval C.Y.τ Hc * (C.a)⁻¹) *
          (C.a * C.ι f) := by
      rw [map_mul C.ι, map_pow C.ι, h_witt_eq_hyp_4 C (Hc * MatrixLinearNs2250), map_mul (aeval C.Y.τ)]
      field_simp
      ring
    have zmodDef_48 : ConvexMeasureNs388.valuation (C.ι (aeval P.B.τ (Hc * MatrixLinearNs2250) ^ (P.m + 1) * f)) ≤ T ^ E := by
      rw [coreArithmeticDef_2274, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ (T ^ (Hc * MatrixLinearNs2250).totalDegree) ^ P.m * T ^ MatrixLinearNs2250.totalDegree * T ^ G (G s) * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hH _) h_eq_hyp_2058) norm_le_lem_26)
              (hu.trans (pow_le_one' val_fld_5668 _))
        _ = T ^ E := by
            rw [mul_one, ← pow_mul, ← pow_add, ← pow_add, h_step_hyp_46612, Nat.mul_comm P.m]
    rw [← matrix_linear_eq_zero_lem_508, map_div₀, map_pow, ← h_step_hyp_30222 C l, ← ConvexMeasureNs388.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < T ^ s' := lt_of_lt_of_le zero_lt_one (one_le_pow₀ val_fld_5822)
    exact (div_le_one₀ hpos).2 (zmodDef_48.trans (pow_le_pow_right₀ val_fld_5822 val_fld_2138))
  have h_step_hyp_13956 : CoreArithmeticNs2844 s' P.B.τ :=
    _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.matrix_linear_prop_lem_1156 (hG.core_arithmetic_le_lem_262 6 s) hBs
  obtain ⟨N, e, he, h_mem_hyp_2074⟩ := (h_step_hyp_30772 s' n P.B h_step_hyp_13956).2.1
  have h_le_hyp_8940 : G s' = G^[7] s := (Function.iterate_succ_apply' G 6 s).symm
  have hc0 : aeval P.B.τ (Hc * MatrixLinearNs2250) ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply mul_ne_zero h_le_hyp_8412 h_lt_hyp_266
    have := (injective_iff_map_eq_zero _).1 P.B.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have h_step_hyp_60686 : Bounded2 (G (G s) + G s) (Hc * MatrixLinearNs2250) :=
    (combinatorics_graph_eq_lem_6106 (Fin n) Empty _ _ Hc MatrixLinearNs2250).2.2.2.2.2.2.1 h_le_hyp_8350 h_step_hyp_49280
  have hHp := (combinatorics_graph_eq_lem_6106 (Fin n) Empty (G (G s) + G s) 0 (Hc * MatrixLinearNs2250) (Hc * MatrixLinearNs2250)).2.2.2.2.2.2.2.1
    h_step_hyp_60686 (P.m + 1)
  have log_height_finrank_log_le_lem_8 : (P.m + 1) * (G (G s) + G s) ≤ G s' := by
    rw [h_le_hyp_8940]
    have h1 : P.m + 1 ≤ G^[1] s := by
      have := hG.core_arithmetic_le_lem_36 s; simp only [Function.iterate_one]; omega
    refine hG.up (i := 4) (hG.tensor_liouville_le_lem_8 (hG.up (i := 1) h1 (by norm_num))
      (hG.log_le_lem_14 (show G (G s) ≤ G^[2] s from le_rfl)
        (hG.up (i := 1) (show G s ≤ G^[1] s from le_rfl) (by norm_num)))) (by norm_num)
  have val_fld_3706 : Bounded2 (G s') ((Hc * MatrixLinearNs2250) ^ (P.m + 1)) :=
    (combinatorics_graph_eq_lem_6106 (Fin n) Empty _ _ ((Hc * MatrixLinearNs2250) ^ (P.m + 1)) ((Hc * MatrixLinearNs2250) ^ (P.m + 1))).1 log_height_finrank_log_le_lem_8 hHp
  obtain ⟨core_arithmetic_le_lem_4728, -⟩ := P.one
  let PolynomialRingsNs1206 : ArtinGaloisNs758 := ArtinGaloisNs758.mk (K := P.B.K) (τ := Fin n) P.B.τ hBs.1
  have h_mem_hyp_4058 : ∀ k, AlgOfSize (G s') P.B.τ (P.B.τ k) := fun k =>
    _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.artin_galois_prop_lem_3028
      (hG.1 (hG.core_arithmetic_le_lem_262 6 s))
      ((h_mem_hyp_2498 PolynomialRingsNs1206 s (P.y core_arithmetic_le_lem_4728) (P.y core_arithmetic_le_lem_4728) (polynomial_rings_eq_lem_5492.2 core_arithmetic_le_lem_4728) (polynomial_rings_eq_lem_5492.2 core_arithmetic_le_lem_4728)).2.2.2.2.1 k)
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := h_eq_hyp_746.2.1
  set c := aeval P.B.τ (Hc * MatrixLinearNs2250) ^ (P.m + 1) with h_step_hyp_53444
  have hc' : c ≠ 0 := pow_ne_zero _ hc0
  refine ⟨N, fun i => e i * c⁻¹, ⟨he.1.trans ?_, fun i => ?_⟩, ?_⟩
  · rw [h_le_hyp_8940]; exact h_step_hyp_58680.le (i := 7) le_rfl (by norm_num)
  · let w : Option (Fin n) → P.B.K := fun o => o.elim (e i) P.B.τ
    have hw : ∀ o, AlgOfSize (G s') PolynomialRingsNs1206.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_mem_hyp_4058 k
    have hq : QuotOfSize (G s') w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some ((Hc * MatrixLinearNs2250) ^ (P.m + 1)), ?_,
        (combinatorics_graph_eq_lem_6106 (Fin n) (Option (Fin n)) (G s') 0 ((Hc * MatrixLinearNs2250) ^ (P.m + 1))
          ((Hc * MatrixLinearNs2250) ^ (P.m + 1))).2.2.2.2.2.2.2.2.2.1 val_fld_3706 some, ?_, ?_⟩
      · have h1 := (combinatorics_graph_eq_lem_6106 (Option (Fin n)) Empty 0 0 0 0).2.2.1 none
        exact (combinatorics_graph_eq_lem_6106 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.core_arithmetic_le_lem_36 s'; omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_step_hyp_53444] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) ((Hc * MatrixLinearNs2250) ^ (P.m + 1)) = c := by
          simp [w, Function.comp_def, h_step_hyp_53444]
        rw [this]; simp [w]; field_simp
    have := (h_step_hyp_56674 PolynomialRingsNs1206 (G s') (Option (Fin n))).1 w (e i * c⁻¹) hw hq
    refine _root_.Arithmetic2.MilnorWood.Cone.MatrixLinearNs1778.artin_galois_prop_lem_3028 ?_ this
    rw [h_le_hyp_8940]
    exact h_step_hyp_58680.le (i := 8) (show G (G^[7] s) ≤ G^[8] s from
      (Function.iterate_succ_apply' G 7 s).symm.le) (by norm_num)
  · intro f hf
    have hx := h_mem_hyp_2074 (c * f) (hint f hf) (hinf f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end Arithmetic2.MilnorWood.Cone
