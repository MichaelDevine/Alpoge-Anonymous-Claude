import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

namespace DerivationLinearMapNs2

variable {L K K' : Type} [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K']

def conj (φ : K ≃ₐ[L] K') (D : Derivation L K' K') : Derivation L K K :=
  Derivation.mk' (φ.symm.toLinearMap ∘ₗ (D : K' →ₗ[L] K') ∘ₗ φ.toLinearMap) fun f g => by
    simp [Derivation.leibniz, smul_eq_mul]

theorem aux_eq_lem_202 (φ : K ≃ₐ[L] K') (D : Derivation L K' K') (f : K) :
    conj φ D f = φ.symm (D (φ f)) := rfl

theorem aux_decl_81 (hC : AuxNs2638) [AuxNs699 L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K')
    (f : K) : X'.D (φ f) = φ (X.D f) * X'.D (φ X.x) := by
  have h := DFunLike.congr_fun (hC.fld_949 L K X.D (conj φ X'.D) X.x X.hD) f
  rw [Derivation.smul_apply, smul_eq_mul, aux_eq_lem_202, aux_eq_lem_202] at h
  have h2 := congrArg φ h
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

theorem aux_sym_82 (hC : AuxNs2638) [AuxNs699 L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K') :
    X'.D (φ X.x) ≠ 0 := by
  intro h
  have := aux_decl_81 hC X X' φ (φ.symm X'.x)
  rw [AlgEquiv.apply_symm_apply, X'.hD, h, mul_zero] at this
  exact one_ne_zero this

theorem aux_sym_79 (hC : AuxNs2638) [AuxNs699 L K] (φ : K ≃ₐ[L] K') (P : aux_sym_9762 L K) (f : K) :
    (P.aux_sym_166 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).aux_sym_61 (φ f) = P.aux_sym_61 f ∧
    (P.aux_sym_166 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).val (φ f) = P.val f :=
  hC.fld_2163 L K K' ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem aux_sym_195 (hC : AuxNs2638) [AuxNs699 L K] [AuxNs699 L K'] (X : Frame L K) (X' : Frame L K')
    (φ : K ≃ₐ[L] K') (P : aux_sym_9762 L K) (P' : aux_sym_9762 L K')
    (aux_sym_6778 : ∀ f, P'.aux_sym_61 (φ f) = P.aux_sym_61 f ∧ P'.val (φ f) = P.val f) :
    (∀ q, q ≠ 0 → P'.aux_sym_61 (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.aux_sym_61 q + 2 * X.K P) ∧
    ∀ q, P.aux_decl_218 (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.aux_sym_350 / X'.D P'.aux_sym_350) ^ 2) =
        P.val (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) := by
  have hM := hC.aux_sym_7194
  have hc := aux_sym_82 hC X X' φ
  have hinj : ∀ f : K, f ≠ 0 → φ f ≠ 0 := fun f hf h => hf (φ.injective (h.trans (map_zero φ).symm))
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
  obtain ⟨hDz, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
  have hu : P'.aux_sym_61 (φ P.aux_sym_350) = 1 := (aux_sym_6778 _).1.trans hz
  obtain ⟨h_step_32482, hK'⟩ := X'.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P' hu
  have h_step_13533 := aux_decl_81 hC X X' φ P.aux_sym_350
  have h_step_14456 : P'.aux_sym_61 (X'.D (φ P.aux_sym_350)) = P.aux_sym_61 (X.D P.aux_sym_350) + P'.aux_sym_61 (X'.D (φ X.x)) := by
    rw [h_step_13533, hM L K' P' _ _ (hinj _ hDz) hc, (aux_sym_6778 _).1]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hM L K' P' _ _ (hinj q hq) (pow_ne_zero 2 hc), P'.aux_lem_108 hM hc, (aux_sym_6778 q).1, hK', h_step_14456, hK]
    push_cast; ring
  · by_cases aux_sym_2439 : q = 0
    · subst aux_sym_2439
      simp only [map_zero, zero_mul]
      have := (aux_sym_6778 0).2
      rwa [map_zero] at this
    have hz' := P'.aux_eq_lem_12895 hC.fld_1474
    have h_step_36377 := P'.aux_ne_zero_lem_266 hC.fld_1474
    obtain ⟨h_step_24666, h_step_32405⟩ := X'.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P' hz'
    have hu0 : φ P.aux_sym_350 ≠ 0 := hinj _ h_step_18726
    have h_step_2816 : φ (X.D P.aux_sym_350) ≠ 0 := hinj _ hDz
    have ha0 : X'.D P'.aux_sym_350 / P'.aux_sym_350 ≠ 0 := div_ne_zero h_step_24666 h_step_36377
    obtain ⟨r, hr⟩ : ∃ r, r = X'.D P'.aux_sym_350 / P'.aux_sym_350 * φ P.aux_sym_350 / X'.D (φ P.aux_sym_350) := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (mul_ne_zero ha0 hu0) h_step_32482
    have aux_sym_6598 : P'.aux_sym_61 r = 0 := by
      rw [hr, P'.aux_eq_lem_10546 hM (mul_ne_zero ha0 hu0) h_step_32482, hM L K' P' _ _ ha0 hu0,
        P'.aux_eq_lem_10546 hM h_step_24666 h_step_36377, hz', hu]
      linarith [hK', h_step_32405]
    have h_step_48273 := hC.fld_1103 L K' X' P' P'.aux_sym_350 h_step_36377
    rw [hz', Int.cast_one] at h_step_48273
    have aux_sym_1561 : P'.aux_decl_218 (-(X'.K P') - 1) (X'.D P'.aux_sym_350 / P'.aux_sym_350) := by
      rw [P'.aux_iff_lem_967 ha0, P'.aux_eq_lem_10546 hM h_step_24666 h_step_36377, hz', h_step_32405]
      linarith
    have h_step_25978 := hC.fld_1124 L K' X' P' (φ P.aux_sym_350) _ hu aux_sym_1561
    have h_step_714 : P'.val r = 1 := by rw [hr, ← h_step_25978, h_step_48273]
    have aux_sym_8526 : φ q * X'.D (φ X.x) ^ 2 * (P'.aux_sym_350 / X'.D P'.aux_sym_350) ^ 2 =
        φ (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) * (r⁻¹) ^ 2 := by
      rw [hr, map_mul, map_pow, map_div₀, h_step_13533]
      field_simp
    have hw : P.aux_decl_218 0 (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) := by
      have h1 : (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_step_18726 hDz)
      rw [P.aux_iff_lem_967 (mul_ne_zero aux_sym_2439 h1), hM L K P _ _ aux_sym_2439 h1, P.aux_lem_108 hM (div_ne_zero h_step_18726 hDz),
        P.aux_eq_lem_10546 hM h_step_18726 hDz, hz]
      rw [P.aux_iff_lem_967 aux_sym_2439] at hq
      push_cast
      linarith [hK]
    have hw' : P'.aux_decl_218 0 (φ (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2)) := by
      rcases hw with h | h
      · left; rw [h, map_zero]
      · right; rw [(aux_sym_6778 _).1]; exact h
    have h_step_16338 : P'.aux_decl_218 0 r⁻¹ := Or.inr (by rw [P'.aux_eq_lem_15486 hM hr0, aux_sym_6598]; simp)
    have hri : P'.aux_decl_218 0 (r⁻¹ ^ 2) := by
      right; rw [P'.aux_lem_108 hM (inv_ne_zero hr0), P'.aux_eq_lem_15486 hM hr0, aux_sym_6598]; simp
    rw [aux_sym_8526, P'.aux_lem_585 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hw' hri, (aux_sym_6778 _).2,
      P'.aux_lem_531 hC h_step_16338 2, P'.aux_sym_63 hC hr0 aux_sym_6598, h_step_714]
    simp

end DerivationLinearMapNs2

theorem aux_lem_11997 : auxDef_6017 := by
  intro hC L K K' _ _ _ _ _ _ _ X X' φ
  exact ⟨DerivationLinearMapNs2.aux_sym_82 hC X X' φ, DerivationLinearMapNs2.aux_decl_81 hC X X' φ, fun P P' hP =>
    DerivationLinearMapNs2.aux_sym_195 hC X X' φ P P' (by subst hP; exact DerivationLinearMapNs2.aux_sym_79 hC φ P)⟩

end aux_sym_5167.AuxNs6291.AuxNs3879
