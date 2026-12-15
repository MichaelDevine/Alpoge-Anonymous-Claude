module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open NumberField NumberField.InfinitePlace IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace ArtinGaloisNs2560

open scoped Classical

variable {F : Type} [Field F] [NumberField F] [Algebra F M]

theorem artin_galois_eq_lem_10564 (σ : Gal(M/ℚ)) :
    σ ∈ artinGaloisDef_436 F M ↔ ∀ a : F, σ (algebraMap F M a) = algebraMap F M a :=
  Iff.rfl

noncomputable def artinGaloisDef_558 (φ : M →+* ℂ) (x : Gal(M/ℚ)) : F →+* ℂ :=
  (φ.comp (x : M →+* M)).comp (algebraMap F M)

theorem artin_galois_prop_lem_360 (φ : M →+* ℂ) (x : Gal(M/ℚ)) (a : F) :
    artinGaloisDef_558 (F := F) φ x a = φ (x (algebraMap F M a)) :=
  rfl

theorem artin_galois_prop_lem_314 (φ : M →+* ℂ) (x y : Gal(M/ℚ)) :
    artinGaloisDef_558 (F := F) φ x = artinGaloisDef_558 φ y ↔ x⁻¹ * y ∈ artinGaloisDef_436 F M := by
  rw [artin_galois_eq_lem_10564]
  constructor
  · intro h a
    have h2 : x (algebraMap F M a) = y (algebraMap F M a) := φ.injective (RingHom.congr_fun h a)
    change x.symm (y (algebraMap F M a)) = algebraMap F M a
    rw [← h2]
    exact x.symm_apply_apply _
  · intro h
    ext a
    rw [artin_galois_prop_lem_360, artin_galois_prop_lem_360]
    have h2 : x.symm (y (algebraMap F M a)) = algebraMap F M a := h a
    congr 1
    calc x (algebraMap F M a) = x (x.symm (y (algebraMap F M a))) := by rw [h2]
      _ = y (algebraMap F M a) := x.apply_symm_apply _

theorem finrank_card_abs_eq_lem (φ : M →+* ℂ) (x₀ : Gal(M/ℚ)) :
    Nat.card {x : Gal(M/ℚ) // artinGaloisDef_558 (F := F) φ x = artinGaloisDef_558 φ x₀} = Nat.card (artinGaloisDef_436 F M) :=
  Nat.card_congr
    { toFun := fun x => ⟨x₀⁻¹ * x.1, (artin_galois_prop_lem_314 φ x₀ x.1).1 x.2.symm⟩
      invFun := fun h => ⟨x₀ * h.1, ((artin_galois_prop_lem_314 φ x₀ (x₀ * h.1)).2 (by simpa using h.2)).symm⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }

theorem artin_galois_eq_lem_3534 (φ : M →+* ℂ) (η : F →+* ℂ) : ∃ x : Gal(M/ℚ), artinGaloisDef_558 φ x = η := by
  haveI : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.lift M η) (Subsingleton.elim _ _)
  refine ⟨σ.symm, ?_⟩
  ext a
  exact (RingHom.congr_fun hσ (algebraMap F M a)).trans
    (RingHom.congr_fun (ComplexEmbedding.lift_comp_algebraMap M η) a)

theorem artin_galois_prop_of_card_sum_lem (φ : M →+* ℂ) (f : (F →+* ℂ) → ℂ) :
    ∑ x : Gal(M/ℚ), f (artinGaloisDef_558 φ x) = (Nat.card (artinGaloisDef_436 F M) : ℂ) * ∑ η : F →+* ℂ, f η := by
  rw [← Fintype.sum_fiberwise (artinGaloisDef_558 (F := F) φ) (fun x => f (artinGaloisDef_558 φ x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  obtain ⟨x₀, rfl⟩ := artin_galois_eq_lem_3534 (F := F) φ η
  rw [Finset.sum_congr rfl fun i _ => congrArg f i.2, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, finrank_card_abs_eq_lem, nsmul_eq_mul]

theorem artin_galois_iff_lem_306 (φ : M →+* ℂ) {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ)
    (x : Gal(M/ℚ)) :
    x⁻¹ * τ * x ∈ artinGaloisDef_436 F M ↔ ComplexEmbedding.IsReal (artinGaloisDef_558 (F := F) φ x) := by
  have hc := hτ.comp x
  have key : ∀ a : F, star (artinGaloisDef_558 (F := F) φ x a) =
      φ (x ((x⁻¹ * τ * x) (algebraMap F M a))) := fun a => (hc.eq (algebraMap F M a)).symm
  rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, artin_galois_eq_lem_10564]
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply, starRingEnd_apply, key]
  exact ⟨fun h a => by rw [h a, artin_galois_prop_lem_360],
    fun h a => (φ.comp (x : M →+* M)).injective (by simpa [artin_galois_prop_lem_360] using h a)⟩

noncomputable def coreArithmeticDef_214 (c : ZetaLSeriesNs6 F) (η : F →+* ℂ) : ℂ :=
  if hη : ComplexEmbedding.IsReal η then (if mkReal ⟨η, hη⟩ ∈ c.inf_place_fld then -1 else 1) else 0

theorem matrix_linear_eq_lem_7446 {ψ : Gal(M/F) →* ℂˣ} {c : ZetaLSeriesNs6 F} (hc : IsInfPlaceIffPred ψ c) (φ : M →+* ℂ)
    {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ) (x : Gal(M/ℚ)) :
    (if h : x⁻¹ * τ * x ∈ artinGaloisDef_436 F M then ((galoisDef_6 ψ ⟨x⁻¹ * τ * x, h⟩ : ℂˣ) : ℂ) else 0) =
      coreArithmeticDef_214 c (artinGaloisDef_558 φ x) := by
  by_cases h : x⁻¹ * τ * x ∈ artinGaloisDef_436 F M
  · have hr := (artin_galois_iff_lem_306 φ hτ x).1 h
    rw [dif_pos h, coreArithmeticDef_214, dif_pos hr]
    have hconj : ComplexEmbedding.IsConj (φ.comp (x : M →+* M))
        (artinGaloisDef_1096 (K := F) ⟨x⁻¹ * τ * x, h⟩) := by
      have h3 := hτ.comp x
      ext y
      exact RingHom.congr_fun h3 y
    have h_eq_hyp_2418 : (φ.comp (x : M →+* M)).comp (algebraMap F M) =
        (mkReal ⟨artinGaloisDef_558 φ x, hr⟩ : {v : InfinitePlace F // v.IsReal}).1.embedding := by
      rw [mkReal_coe]
      exact (embedding_mk_eq_of_isReal hr).symm
    change ((ψ (artinGaloisDef_1096 ⟨x⁻¹ * τ * x, h⟩) : ℂˣ) : ℂ) = _
    generalize artinGaloisDef_1096 (K := F) ⟨x⁻¹ * τ * x, h⟩ = τ' at hconj ⊢
    have hiff := hc (mkReal ⟨artinGaloisDef_558 φ x, hr⟩) (φ.comp (x : M →+* M)) τ' h_eq_hyp_2418 hconj
    have hsq : τ' * τ' = 1 := AlgEquiv.ext fun y => ComplexEmbedding.isConj_apply_apply hconj y
    have hu : ((ψ τ' : ℂˣ) : ℂ) * ((ψ τ' : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    split_ifs with hA
    · rcases mul_self_eq_one_iff.1 hu with h1 | h1
      · exact absurd (Units.val_eq_one.1 h1) (hiff.1 hA)
      · exact h1
    · have h1 : ψ τ' = 1 := by
        by_contra coeff_ne_zero_of_val_lem
        exact hA (hiff.2 coeff_ne_zero_of_val_lem)
      rw [h1, Units.val_one]
  · rw [dif_neg h, coreArithmeticDef_214, dif_neg (mt (artin_galois_iff_lem_306 φ hτ x).2 h)]

theorem card_eq_of_sum_lem_6 (c : ZetaLSeriesNs6 F) :
    ∑ η : F →+* ℂ, coreArithmeticDef_214 c η = (nrRealPlaces F : ℂ) - 2 * c.inf_place_fld.card := by
  rw [← Fintype.sum_subtype_add_sum_subtype ComplexEmbedding.IsReal (coreArithmeticDef_214 c)]
  have h2 : ∑ a : {η : F →+* ℂ // ¬ComplexEmbedding.IsReal η}, coreArithmeticDef_214 c a.1 = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [coreArithmeticDef_214, dif_neg a.2]
  have h1 : ∑ a : {η : F →+* ℂ // ComplexEmbedding.IsReal η}, coreArithmeticDef_214 c a.1 =
      ∑ w : {w : InfinitePlace F // w.IsReal}, (if w ∈ c.inf_place_fld then (-1 : ℂ) else 1) := by
    rw [← Equiv.sum_comp mkReal]
    exact Finset.sum_congr rfl fun a _ => by rw [coreArithmeticDef_214, dif_pos a.2]
  have h3 : ∀ w : {w : InfinitePlace F // w.IsReal},
      (if w ∈ c.inf_place_fld then (-1 : ℂ) else 1) = 1 - 2 * (if w ∈ c.inf_place_fld then 1 else 0) := by
    intro w
    split_ifs <;> ring
  rw [h1, h2, add_zero, Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]

end ArtinGaloisNs2560

open ArtinGaloisNs2560 in
theorem card_eq_lem_154 {F : Type} [Field F] [NumberField F] [Algebra F M] (ψ : Gal(M/F) →* ℂˣ)
    (c : ZetaLSeriesNs6 F) (hc : IsInfPlaceIffPred ψ c) (φ : M →+* ℂ) (τ : Gal(M/ℚ))
    (hτ : ComplexEmbedding.IsConj φ τ) :
    ((nrRealPlaces F - c.inf_place_fld.card + nrComplexPlaces F : ℕ) : ℂ) =
        (artinGaloisDef_1276 (artinGaloisDef_436 F M) (galoisDef_6 ψ) 1 + artinGaloisDef_1276 (artinGaloisDef_436 F M) (galoisDef_6 ψ) τ) / 2 ∧
      ((c.inf_place_fld.card + nrComplexPlaces F : ℕ) : ℂ) =
        (artinGaloisDef_1276 (artinGaloisDef_436 F M) (galoisDef_6 ψ) 1 - artinGaloisDef_1276 (artinGaloisDef_436 F M) (galoisDef_6 ψ) τ) / 2 := by
  classical
  have hH : (Nat.card (artinGaloisDef_436 F M) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_step_hyp_32584 : artinGaloisDef_1276 (artinGaloisDef_436 F M) (galoisDef_6 ψ) τ =
      (nrRealPlaces F : ℂ) - 2 * c.inf_place_fld.card := by
    simp only [artinGaloisDef_1276, combinatorics_graph_prop_lem_596]
    rw [Finset.sum_congr rfl fun x _ => matrix_linear_eq_lem_7446 hc φ hτ x, artin_galois_prop_of_card_sum_lem φ (coreArithmeticDef_214 c), card_eq_of_sum_lem_6,
      ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have h_eq_hyp_9214 : artinGaloisDef_1276 (artinGaloisDef_436 F M) (galoisDef_6 ψ) 1 =
      (nrRealPlaces F : ℂ) + 2 * nrComplexPlaces F := by
    simp only [artinGaloisDef_1276, combinatorics_graph_prop_lem_596]
    have h_abs_hyp_36 : ∀ x : Gal(M/ℚ),
        (if h : x⁻¹ * 1 * x ∈ artinGaloisDef_436 F M then ((galoisDef_6 ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0) =
          (fun _ => (1 : ℂ)) (artinGaloisDef_558 (F := F) φ x) := by
      intro x
      have hm : x⁻¹ * 1 * x ∈ artinGaloisDef_436 F M := by simp
      rw [dif_pos hm]
      have h1 : (⟨x⁻¹ * 1 * x, hm⟩ : artinGaloisDef_436 F M) = 1 := Subtype.ext (by simp)
      rw [h1, map_one, Units.val_one]
    rw [Finset.sum_congr rfl fun x _ => h_abs_hyp_36 x, artin_galois_prop_of_card_sum_lem (F := F) φ (fun _ => (1 : ℂ)), ← mul_assoc, inv_mul_cancel₀ hH,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      NumberField.Embeddings.card, ← card_add_two_mul_card_eq_rank]
    push_cast
    ring
  have hA : c.inf_place_fld.card ≤ nrRealPlaces F :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_congr (Equiv.refl _))
  rw [h_eq_hyp_9214, h_step_hyp_32584]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_sub hA]
    ring
  · push_cast
    ring

end ArtinDedekindLSeries.CoreArithmeticNs70
