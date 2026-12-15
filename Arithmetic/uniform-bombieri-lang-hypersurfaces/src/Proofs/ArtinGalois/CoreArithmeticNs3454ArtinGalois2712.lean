module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisStruct140
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEqPart3
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisFamilyNsFamilyArtinGaloisFinite

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
namespace ArtinGaloisNs2848

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_prop_lem_2712 (hK : Corollaries.Curves.MatrixLinearNs232 k K) {D : Derivation k K K} {t : K}
    (ht : D t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hK.2 t halg
  rw [← hc, Derivation.map_algebraMap] at ht
  exact zero_ne_one ht

theorem artin_galois_eq_lem_8718 [CharZero k] (hK : ArtinGaloisStruct84 k K) {w : K} (hw : Transcendental k w)
    (D : Derivation k K K) (u : K) : D u = mvpolyPolyDerivDef_20 k K w u * D w := by
  have := ArtinGaloisFamilyNs.artin_galois_finite_lem_68 hK w hw
  obtain ⟨coeff_ne_zero_of_val_lem, -⟩ := ArtinGaloisNs2198.artin_galois_eq_lem_7846 hw
  have h := congrArg D.liftKaehlerDifferential (ArtinGaloisNs2198.artin_galois_eq_lem_3784 hw coeff_ne_zero_of_val_lem u)
  simpa [Derivation.liftKaehlerDifferential_comp_D] using h

theorem val_mem_lem_8 {V : ValuationSubring K} {x : K} (hx : V.valuation x < 1) : (1 + x)⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, Valuation.map_one_add_of_lt _ hx, inv_one]

end ArtinGaloisNs2848

open ArtinGaloisNs2848 in
theorem artin_galois_eq_lem_6810 : ArtinGaloisNs2848 := by
  intro hU h_eq_hyp_4562 h_le_hyp_10214 hCF k K _ _ _ _ hK D t h_step_hyp_24056 A _ s hs V hV
  have hCK := hCF k K hK
  have ht : Transcendental k t := artin_galois_prop_lem_2712 hK h_step_hyp_24056
  have hfin := ArtinGaloisFamilyNs.artin_galois_finite_lem_68 hCK t ht
  by_cases hx : ∃ x : K, x ∉ V
  · obtain ⟨π, hπ⟩ := hU k K t ht hfin V hV hx
    have h_ne_zero_hyp_1270 := ArtinGaloisNs2790.artin_galois_prop_lem_1470 hV hπ
    have h_eq_hyp_3704 : D π ≠ 0 := by
      intro h0
      have h := artin_galois_eq_lem_8718 hCK h_ne_zero_hyp_1270 D t
      rw [h0, mul_zero, h_step_hyp_24056] at h
      exact one_ne_zero h
    have hu : D (1 + π) = D π := by simp
    have hlt : V.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, V.one_mem, (mul_one π).symm⟩
    have h_mem_hyp_452 : ∀ a, s a / D π ∈ V := by
      intro a
      have hreg : IsSubmoduleAbsExistsPred64 k K V (s a • KaehlerDifferential.D k K t) :=
        (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hs a) V) hV
      have h := (h_le_hyp_10214 h_eq_hyp_4562 k K t ht hfin V π hV hπ (s a)).1 hreg
      rwa [artin_galois_eq_lem_8718 hCK ht D π, h_step_hyp_24056, mul_one]
    obtain ⟨c, h_mem_hyp_452, mvpoly_poly_supp_mem_lem_114⟩ : ∃ c : A → K, (∀ a, c a ∈ V) ∧ ∀ a, s a = c a * D π :=
      ⟨fun a => s a / D π, h_mem_hyp_452, fun a => (div_mul_cancel₀ _ h_eq_hyp_3704).symm⟩
    refine ⟨1 + π, V.add_mem _ _ V.one_mem hπ.1, val_mem_lem_8 hlt, hu ▸ h_eq_hyp_3704, fun a => ?_, ?_⟩
    · rw [hu, mvpoly_poly_supp_mem_lem_114 a, mul_div_cancel_right₀ _ h_eq_hyp_3704]
      exact h_mem_hyp_452 a
    · intro a b
      have he : ∀ a, mvpolyPolyDerivDef_20 k K π (c a) ∈ V := fun a => h_eq_hyp_4562 k K t ht hfin V π hV hπ (c a) (h_mem_hyp_452 a)
      have hW : s a * D (s b) - s b * D (s a) =
          D π ^ 3 * (c a * mvpolyPolyDerivDef_20 k K π (c b) - c b * mvpolyPolyDerivDef_20 k K π (c a)) := by
        simp only [mvpoly_poly_supp_mem_lem_114, Derivation.leibniz, smul_eq_mul, artin_galois_eq_lem_8718 hCK h_ne_zero_hyp_1270 D (c a),
          artin_galois_eq_lem_8718 hCK h_ne_zero_hyp_1270 D (c b)]
        ring
      rw [hu, hW, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_eq_hyp_3704)]
      exact V.sub_mem (V.mul_mem _ _ (h_mem_hyp_452 a) (he b)) (V.mul_mem _ _ (h_mem_hyp_452 b) (he a))
  · push Not at hx
    exact ⟨t, hx t, hx _, by rw [h_step_hyp_24056]; exact one_ne_zero, fun _ => hx _, fun _ _ => hx _⟩

end Arithmetic2.CoreArithmeticNs3454
