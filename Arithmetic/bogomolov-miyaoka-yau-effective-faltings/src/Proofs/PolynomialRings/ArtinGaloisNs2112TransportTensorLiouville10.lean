import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting NumberField
open scoped ENNReal

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K : Type} [Field L] [Field K] [Algebra L K]

section Transport
variable {K' : Type} [Field K'] [Algebra L K'] (e : K' ≃ₐ[L] K)

theorem PolynomialRingsTransportNs2.tensorLiouvilleDef_10 {X : ArtinGaloisNs80 L K} {Y : ArtinGaloisNs80 L K'} (h : ∀ b, ∃ c, ∀ a, a ∈ Y.artin_galois_eq_lem_7100 c ↔ e a ∈ X.artin_galois_eq_lem_7100 b)
    {O : ValuationSubring K} (hO : PolynomialRingsTransportNs2 X O) : PolynomialRingsTransportNs2 Y (O.comap (e : K' →+* K)) := by
  obtain ⟨coeff_ne_zero_of_val_lem, b, q, hq⟩ := hO
  obtain ⟨c, hc⟩ := h b
  let φ : Y.artin_galois_eq_lem_7100 c →+* X.artin_galois_eq_lem_7100 b :=
    ((e : K' →+* K).comp (Y.artin_galois_eq_lem_7100 c).val.toRingHom).codRestrict (X.artin_galois_eq_lem_7100 b) fun a => (hc a).1 a.2
  refine ⟨fun ht => coeff_ne_zero_of_val_lem (eq_top_iff.2 fun a _ => ?_), c, PrimeSpectrum.comap φ q, Set.ext fun w => ?_⟩
  · have : e.symm a ∈ O.comap (e : K' →+* K) := ht ▸ trivial
    simpa [ValuationSubring.mem_comap] using this
  · change e w ∈ (O : Set K) ↔ _
    rw [hq]
    constructor
    · rintro ⟨s, hs, hw⟩
      refine ⟨⟨e.symm s, (hc _).2 (by simp)⟩, fun hm => hs ?_, (hc _).2 (by simpa using hw)⟩
      have hφ : φ ⟨e.symm s, (hc _).2 (by simp)⟩ = s := Subtype.ext (e.apply_symm_apply s)
      exact hφ ▸ hm
    · rintro ⟨s, hs, hw⟩
      exact ⟨φ s, hs, by have := (hc _).1 hw; rwa [map_mul] at this⟩

def convex_measure_le_lem_14 (X : ArtinGaloisNs80 L K) : ArtinGaloisNs80 L K' where
  M := X.M
  x i := e.symm (X.x i)
  x_zero := by rw [X.x_zero, map_one]
  x_ne b := (map_ne_zero _).2 (X.x_ne b)
  adjoin_x := by
    have h := IntermediateField.adjoin_map L (Set.range X.x) (e.symm : K →ₐ[L] K')
    rw [X.adjoin_x, ← Set.range_comp] at h
    exact eq_top_iff.2 fun a _ => h ▸ ⟨e a, trivial, e.symm_apply_apply a⟩

theorem polynomial_rings_iff_lem_548 (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (a : K') :
    a ∈ (convex_measure_le_lem_14 e X).artin_galois_eq_lem_7100 b ↔ e a ∈ X.artin_galois_eq_lem_7100 b := by
  have h : (convex_measure_le_lem_14 e X).artin_galois_eq_lem_7100 b = (X.artin_galois_eq_lem_7100 b).map (e.symm : K →ₐ[L] K') := by
    have h₁ : (fun i => e.symm (X.x i) / e.symm (X.x b)) = (e.symm : K →ₐ[L] K') ∘ fun i => X.x i / X.x b :=
      funext fun i => (map_div₀ e.symm _ _).symm
    change Algebra.adjoin L (Set.range fun i => e.symm (X.x i) / e.symm (X.x b)) = (Algebra.adjoin L _).map _
    rw [AlgHom.map_adjoin, h₁, Set.range_comp]
  rw [h, Subalgebra.mem_map]
  exact ⟨fun ⟨c, hc, hca⟩ => by simpa [← hca] using hc, fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩

theorem PolynomialRingsTransportNs2.convex_measure_le_lem_14 {X : ArtinGaloisNs80 L K} {O : ValuationSubring K} (hO : PolynomialRingsTransportNs2 X O) :
    PolynomialRingsTransportNs2 (convex_measure_le_lem_14 e X) (O.comap (e : K' →+* K)) :=
  hO.tensorLiouvilleDef_10 (Y := ArtinGaloisNs2112.convex_measure_le_lem_14 e X) e fun b => ⟨b, polynomial_rings_iff_lem_548 e X b⟩

end Transport

section absDef_86
variable [CharZero L] {E : IntermediateField L K} (e : E ≃ₐ[L] K) (he : ∀ a, e a = a)
include he

theorem polynomial_rings_prop_lem_2050 (differentials : WittSubspaceNs30) (chain : Chain2) {n m : ℕ} {τ : Fin n → E} {g : E}
    (hτ : IsTranscendenceBasis L τ) {W : ValuationSubring E} (h : IsRegularOn L n m
      (W.comap (e.symm : K →+* E) : Set K) (power_2 L m (fun i => (τ i : K)) (g : K))) :
    IsRegularOn L n m (W : Set E) (power_2 L m τ g) := by
  obtain ⟨h_sum_hyp_218, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := differentials L K n
  obtain ⟨D, hD⟩ := h_sum_hyp_218 (fun i => (τ i : K)) (hτ.1.map' (f := E.val) Subtype.val_injective)
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 m D
  have matrix_linear_le_lem_796 : mvpolyPolyMvpolyDef D (fun i => (τ i : K)) = 1 := by
    rw [mvpolyPolyMvpolyDef, show (Matrix.of fun a i => D a (τ i)) = 1 from Matrix.ext fun a i => by simp [hD, Matrix.one_apply],
      Matrix.det_one]
  obtain ⟨t, c, y, hc, hy, hsum⟩ := h
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  choose j hj hj' using fun s r => chain L K E n τ (fun l => e.symm (y s r l)) hτ
  have hj₁ : ∀ s r, mvpolyPolyMvpolyDef D (y s r) = j s r := fun s r => by simpa only [hs, matrix_linear_le_lem_796, mul_one] using hj' s r D
  have zmodDef_48 := congrArg ev hsum
  simp only [power_2, map_smul, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_le_lem_796, hj₁, smul_eq_mul, Finset.prod_const_one, mul_one] at zmodDef_48
  have h_step_hyp_40776 : g = ∑ s, e.symm (c s) * ∏ r, j s r := e.injective (by simpa [he, hs] using zmodDef_48)
  refine ⟨t, fun s => e.symm (c s), fun s r l => e.symm (y s r l), hc, hy, ?_⟩
  simp only [power_2, smul_smul, hj, MultilinearMap.map_smul_univ, h_step_hyp_40776, Finset.sum_smul]

theorem polynomial_rings_prop_lem_1878 (differentials : WittSubspaceNs30) (chain : Chain2) {X : ArtinGaloisNs80 L K}
    {μ : ValuationSubring K → ℝ≥0∞} {n m : ℕ} {τ : Fin n → E} {g : E} (hτ : IsTranscendenceBasis L τ)
    (h : IsArtinGaloisExistsPred28 X μ (power_2 L m (fun i => (τ i : K)) (g : K))) :
    IsArtinGaloisExistsPred28 (convex_measure_le_lem_14 e X) (artinGaloisDef_496 X μ E) (power_2 L m τ g) := by
  intro W hW
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨u, a, hu, hle, hreg⟩ := h _ (hW.tensorLiouvilleDef_10 e.symm fun b => ⟨b, fun a => by
    rw [polynomial_rings_iff_lem_548 e X b, e.apply_symm_apply]⟩)
  refine ⟨e.symm u, a, ⟨(map_ne_zero _).2 hu.1, fun w => ?_⟩, le_trans ?_ hle, ?_⟩
  · have := hu.2 (e w)
    rw [val_iff_lem_86, val_iff_lem_336] at this
    simpa using this
  · refine add_le_add le_rfl (ENNReal.div_le_div_left (le_iInf fun O => le_iInf fun r => le_iInf fun h => ?_) _)
    obtain rfl : W.comap (e.symm : K →+* E) = O := by
      ext w
      rw [← h.2.1]
      change (e.symm w : K) ∈ O ↔ _
      rw [hs]
    exact le_mul_of_one_le_left' (by exact_mod_cast h.2.nat_deg_exists_lem_2)
  · rw [power_2, smul_smul] at hreg ⊢
    refine polynomial_rings_prop_lem_2050 e he differentials chain hτ ?_
    rwa [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]

omit [CharZero L] in
theorem abs_lt_lem_288 (X : ArtinGaloisNs80 L K) : IsPolynomialRingsEqPred1080 X (convex_measure_le_lem_14 e X) := fun O hO => Or.inr <| by
  have h : algebraMap E K = (e : E →+* K) := RingHom.ext fun a => (he a).symm
  rw [h]
  exact hO.convex_measure_le_lem_14 e

omit [CharZero L] in
theorem PolynomialRingsTransportNs.polynomial_rings_prop_of_mvpoly_poly_lem_302 {X : ArtinGaloisNs80 L K} {G : MvPolynomial (Fin (X.M + 1)) L} {F : Type} [Field F] [Algebra F L]
    {P : Set (Fin (X.M + 1) → F)} (h : PolynomialRingsTransportNs X (convex_measure_le_lem_14 e X) G P) : IsAbsMvpolyPolyExistsPred4 G P := by
  refine Set.Finite.subset h fun Q hQ => ?_
  obtain ⟨y, hy, c, hc⟩ := hQ.2
  refine ⟨hQ.1, y, hy, 1, fun i : Fin (X.M + 1) => C c * .X i, algebraMap L K c, fun i : Fin (X.M + 1) =>
    ⟨(isHomogeneous_X L i).C_mul c, ?_, ?_⟩⟩
  · rw [map_mul, aeval_C, aeval_X, ← he]
    exact congrArg _ (e.apply_symm_apply _).symm
  · rw [map_mul, aeval_C, aeval_X]
    exact (congrFun hc i).symm

end absDef_86

theorem polynomial_rings_prop_lem_1468 (differentials : WittSubspaceNs30) (chain : Chain2) (val_fld_4340 : IdealPrimeStruct70)
    (artin_galois_eq_lem_3864 : PolynomialRingsStruct442) (finite : MvpolyPolyAbsStruct8) (rings : FinPlaceLogHeightIdealNormStruct) : MvpolyPolyFinPlaceStruct2 := by
  intro L K _ _ _ _ X Δ n hn hΔ ⟨m, ω, hω, hreg⟩
  obtain ⟨E, e, he⟩ : ∃ (E : IntermediateField L K) (e : E ≃ₐ[L] K), ∀ a, e a = a :=
    ⟨⊤, IntermediateField.topEquiv, fun _ => rfl⟩
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := hΔ.1
  choose f hf using fun i => ((differentials L K n).2.1 τ hτ).2 m (ω i)
  have hτ' : IsTranscendenceBasis L fun i => e.symm (τ i) := e.symm.isTranscendenceBasis hτ
  have h_le_hyp_1552 : IsFinPlaceIdealPrimeExistsPred Δ n m (fun i => (e.symm (τ i) : K)) fun i => (e.symm (f i) : K) :=
    ⟨hn, by simpa only [hs, ← hf] using hω, fun i b q hq => (hΔ.2.2.2 b q hq).imp fun z => Exists.imp fun ι hz =>
      ⟨hz, val_fld_4340 L K X Δ n n m E _ _ _ b q z ι hΔ (abs_lt_lem_288 e he X) hτ'
        (polynomial_rings_prop_lem_1878 e he differentials chain hτ' (by simpa only [hs, ← hf] using hreg i)) hq hz⟩⟩
  obtain ⟨G, g, hG, h_step_hyp_59642, hfin⟩ := finite L K X Δ n m E (convex_measure_le_lem_14 e X) _ _ hΔ.2.1 ⟨_, hτ'⟩
    ((artin_galois_eq_lem_3864 L K X Δ n n m _ _ hΔ).1 h_le_hyp_1552)
  refine ⟨G, g, hG, fun h0 => h_step_hyp_59642 ?_, fun F _ _ _ S => ?_, fun F _ _ _ T hF => (hfin F T hF).polynomial_rings_prop_of_mvpoly_poly_lem_302 e he⟩
  · exact (comp_aeval_apply X.x (e.symm : K →ₐ[L] E) G).symm.trans
      ((congrArg (e.symm : K →ₐ[L] E) h0).trans (map_zero _))
  · obtain ⟨T, -, hT⟩ := rings F S
    exact ((hfin F T (artin_galois_eq_lem_5962 F)).polynomial_rings_prop_of_mvpoly_poly_lem_302 e he).subset fun Q hQ =>
      ⟨hQ.1, hQ.2.imp fun y hy => ⟨hT L K X Δ y hy.1, hy.2⟩⟩

end Arithmetic2.ArtinGaloisNs2112
