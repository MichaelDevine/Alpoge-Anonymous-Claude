module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry NumberField Module IsLocalRing Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNs422

private theorem schemes_curves_eq_of_inj_lem_8 {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem schemes_curves_eq_lem_3102 {S S' A K ι : Type} [CommRing S] [CommRing S'] [CommRing A]
    [CommRing K] [Algebra S A] [Algebra S' K] (ρ : A →+* K) (δ' : ι → Derivation S A A)
    (δ : ι → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (L : List ι) (h : A) :
    ρ (schemesCurvesDef_680 δ' L h) = schemesCurvesDef_680 δ L (ρ h) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [schemesCurvesDef_680, List.foldr_cons] at ih ⊢
    rw [hδ, ih]

private theorem schemes_curves_eq_lem_202 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (matrix_linear_eq_lem_128 δ' u) = matrix_linear_eq_lem_128 δ fun i => ρ (u i) := by
  unfold matrix_linear_eq_lem_128
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem val_le_lem_72 {K : Type} [Field K] {O' O : ValuationSubring K}
    (hle : O' ≤ O) {f : K} (hf : 1 ≤ O'.valuation f) : 1 ≤ O.valuation f := by
  by_contra hlt
  push Not at hlt
  have hf' : f ∈ O'.nonunits :=
    ValuationSubring.nonunits_le_nonunits.2 hle ((ValuationSubring.mem_nonunits_iff _).2 hlt)
  exact not_le.2 ((ValuationSubring.mem_nonunits_iff _).1 hf') hf

private theorem coeff_mem_lem {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, hpc⟩ := (Algebra.IsIntegral.isIntegral c : IsIntegral ℚ c)
  let φ : ℚ →+* O := (Rat.castHom K).codRestrict O fun q => hO q
  have hint : IsIntegral O (algebraMap k K c) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap O K).comp φ = (algebraMap k K).comp (algebraMap ℚ k) :=
      Subsingleton.elim _ _
    rw [h1, ← Polynomial.hom_eval₂, hpc, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
  rw [← hy]
  exact y.2

private theorem schemes_curves_prop_lem_1262 {A : Type} [CommRing A] [IsLocalRing A] {e h : A}
    (he : IsUnit e) (hh : HasNormalCrossings h) : HasNormalCrossings (e * h) := by
  obtain ⟨R, _, _, _, _, hfl, polynomial_rings_eq_of_mvpoly_poly_lem_560, hm, r, z, hz, ha⟩ := hh
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, hfl, polynomial_rings_eq_of_mvpoly_poly_lem_560, hm, r, z, hz,
    ?_⟩
  rw [map_mul, map_mul]
  exact (associated_unit_mul_left _ _ ((he.map _).map _)).trans ha

end SchemesCurvesNs422

open SchemesCurvesNs422

theorem schemes_curves_mem_lem_332 : SchemesCurvesNs422 := by
  unfold SchemesCurvesNs422 SchemesCurvesStruct272
  intro h_step_hyp_26900 h_step_hyp_30092 h_step_hyp_6928 h_step_hyp_56614 h_step_hyp_62882 h_eq_hyp_1522 k _ _ V U s t combinatoricsGraphDef_198 D ω κ h O hU ht h_step_hyp_52284 hκ hD hh hO
  have h_step_hyp_16402 : ∀ c : k, algebraMap k V.K c ∈ O := coeff_mem_lem O hO.1
  have h_mem_hyp_2976 : ∀ f, (∀ x ∈ U.1, PolynomialRingsNs314 x f) → f ∈ O := by
    intro f hf
    have hf' := (ht f).1 hf
    clear hf
    induction hf' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hO.2 j
    | algebraMap r => exact h_step_hyp_16402 r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨x, hxU, h_mem_hyp_2404, O', h_step_hyp_42108, hdom⟩ := h_step_hyp_30092 k V U O hU h_mem_hyp_2976
  obtain ⟨I, hli, h_step_hyp_46074⟩ := h_step_hyp_6928 k V U s t x ht hxU
  obtain ⟨p, h_step_hyp_50082, h_step_hyp_28090⟩ := h_step_hyp_56614 k V x h_mem_hyp_2404
  obtain ⟨hx0, h_eq_hyp_9532, h_step_hyp_60276⟩ := hD x h_mem_hyp_2404
  set ρ := algebraMap (V.X.presheaf.stalk x) V.K with h_step_hyp_49854
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x) V.K
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq (h_step_hyp_62882 k V)
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat (h_step_hyp_62882 k V)
  have h_mem_hyp_2074 : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (t (I l))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli h_mem_hyp_2074.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (t (I l)) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  have hdt : ∀ i l, d l (t (I i)) = if i = l then 1 else 0 := by
    intro i l
    rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  have hdc : ∀ (c : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
      ∑ l, c l • KaehlerDifferential.D k V.K (t (I l)) → ∀ l, d l f = c l := by
    intro c f hf l
    rw [hd, hf]
    simp [← hb, Finsupp.single_apply]
  have hreg : ∀ l (a : V.X.presheaf.stalk x), ∃ a', ρ a' = d l (ρ a) := by
    intro l a
    obtain ⟨c, hc, hca⟩ := h_step_hyp_46074 (ρ a) ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (hc l : ∃ a', ρ a' = c l)
    exact ⟨a', by rw [ha', hdc c _ hca l]⟩
  choose d' hd' using fun l => schemes_curves_eq_of_inj_lem_8 ρ hρ (d l) (hreg l)
  have h_step_hyp_33672 : ∀ j, ∃ a, ρ a = t j := fun j => (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun i => h_step_hyp_33672 (I i)
  have h_step_hyp_37684 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt]
    split_ifs <;> simp
  have hunit : IsUnit (matrix_linear_eq_lem_128 d' p) := by
    choose e he hed using fun i => h_step_hyp_28090 (t (I i)) (h_step_hyp_33672 (I i))
    choose e' matrix_linear_eq_zero_lem_1192 using fun i l => (he i l : ∃ a, ρ a = e i l)
    have artin_galois_le_lem_3434 : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt i j]
      simp only [hd]
      rw [hed i]
      simp
    have h_step_hyp_51080 : ρ ((Matrix.of e').det * matrix_linear_eq_lem_128 d' p) = 1 := by
      unfold matrix_linear_eq_lem_128
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← matrix_linear_eq_zero_lem_1192] at artin_galois_le_lem_3434
      exact artin_galois_le_lem_3434 i j
    have h1 := hρ (h_step_hyp_51080.trans (map_one ρ).symm)
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨coeff_ne_zero_of_val_lem, ⟨e, he⟩, ⟨e', matrix_linear_eq_zero_lem_1192⟩⟩ := hh x hxU
  obtain ⟨h_step_hyp_39132, h_step_hyp_9916⟩ := div_ne_zero_iff.1 coeff_ne_zero_of_val_lem
  have h_step_hyp_26462 : IsUnit e := by
    refine IsUnit.of_mul_eq_one e' (hρ ?_)
    rw [map_mul, he, matrix_linear_eq_zero_lem_1192, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, map_one]
  have h_step_hyp_11380 : ρ (e * hx0) = h := by
    rw [map_mul, he, h_eq_hyp_9532, div_mul_cancel₀ _ h_step_hyp_9916]
  obtain ⟨u, hu, h_step_hyp_5298, zmodDef_48⟩ := h_step_hyp_26900 (V.X.presheaf.stalk x) V.K ρ O' V.dim d' y p (e * hx0)
    hdom h_step_hyp_37684 h_step_hyp_50082 hunit (by rw [h_step_hyp_11380]; exact h_step_hyp_39132) (schemes_curves_prop_lem_1262 h_step_hyp_26462 h_step_hyp_60276)
  have h_step_hyp_49718 : ρ (matrix_linear_eq_lem_128 d' u) = matrix_linear_eq_lem_128 d fun i => ρ (u i) := schemes_curves_eq_lem_202 ρ d' d hd' u
  refine ⟨I, d, fun i => ρ (u i), hdt, ?_, ?_, ?_⟩
  ·
    obtain ⟨_, -, h_step_hyp_35904⟩ := hκ x hxU
    have sumDef_264 : IsIdealSumExistsPred x (κ⁻¹ • ω) :=
      (h_step_hyp_52284.2 x κ⁻¹).2 (by rw [inv_mul_eq_div, ← inv_div]; exact h_step_hyp_35904)
    obtain ⟨T, c, z, hc, hz, h_eq_hyp_7372⟩ := sumDef_264
    choose c' hc' using fun a => (hc a : ∃ a', ρ a' = c a)
    choose z' hz' using fun a i => (hz a i : ∃ a', ρ a' = z a i)
    have hgen : ∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (ρ a) =
          ∑ i, ρ (c i) • KaehlerDifferential.D k V.K (ρ (y i)) := by
      intro a
      obtain ⟨c, hc, hca⟩ := h_step_hyp_46074 (ρ a) ⟨a, rfl⟩
      choose c' hc' using fun l => (hc l : ∃ a', ρ a' = c l)
      simp only [← hc'] at hca
      exact ⟨c', by simp only [hy]; exact hca⟩
    obtain ⟨s0, hs0⟩ := h_eq_hyp_1522 k V.K (V.X.presheaf.stalk x) V.dim y hgen T c' z'
    refine ⟨ρ s0, h_step_hyp_42108 (hdom.1 s0), ?_⟩
    rw [← h_step_hyp_49854] at hs0
    simp only [hy] at hs0
    rw [h_eq_hyp_7372]
    have h_step_hyp_31442 : ∀ a, z a = fun i => ρ (z' a i) := fun a => funext fun i => (hz' a i).symm
    simp only [← hc', h_step_hyp_31442, finrankSubmoduleMatrixDef, Function.comp_apply]
    exact hs0
  · intro i
    rcases hu i with ⟨l, hl⟩ | ⟨L, hL, hl⟩
    · exact Or.inl ⟨I l, by change ρ (u i) = _; rw [hl, hy]⟩
    · exact Or.inr ⟨L, hL, by change ρ (u i) = _; rw [hl, schemes_curves_eq_lem_3102 ρ d' d hd', h_step_hyp_11380]⟩
  · apply val_le_lem_72 h_step_hyp_42108
    rw [h_step_hyp_49718] at h_step_hyp_5298 zmodDef_48
    rw [h_step_hyp_11380] at zmodDef_48
    have hu0 : ∀ i, ρ (u i) ≠ 0 := by
      intro i h0
      apply h_step_hyp_5298
      unfold matrix_linear_eq_lem_128
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hP : ∏ i, O'.valuation (ρ (u i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hu0 i
    rw [map_div₀, map_mul, map_prod]
    calc (1 : O'.ValueGroup) = (∏ i, O'.valuation (ρ (u i))) * (∏ i, O'.valuation (ρ (u i)))⁻¹ :=
          (mul_inv_cancel₀ hP).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
end Arithmetic2.CompleteVarieties
