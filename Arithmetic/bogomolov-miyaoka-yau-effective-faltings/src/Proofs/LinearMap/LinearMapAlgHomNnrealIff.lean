import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace LinearMapAlgHomNs

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

theorem iff_of_alg_hom_lem_16 (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) (x : K) : x ∈ (aux_sym_47 φ P).R ↔ φ.symm x ∈ P.R := Iff.rfl

theorem aux_sym_10662 (φ ψ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) : aux_sym_47 (φ * ψ) P = aux_sym_47 φ (aux_sym_47 ψ P) := by
  apply aux_sym_9762.aux_eq_lem_15170
  ext x
  rw [iff_of_alg_hom_lem_16, iff_of_alg_hom_lem_16, iff_of_alg_hom_lem_16]
  have : (φ * ψ).symm x = ψ.symm (φ.symm x) := by
    apply (φ * ψ).injective
    simp [AlgEquiv.mul_apply]
  rw [this]

theorem aux_sym_324 (P : aux_sym_9762 L K) : aux_sym_47 1 P = P := by
  apply aux_sym_9762.aux_eq_lem_15170
  ext x
  rw [iff_of_alg_hom_lem_16]
  have : (1 : K ≃ₐ[L] K).symm x = x := by
    apply (1 : K ≃ₐ[L] K).injective
    simp
  rw [this]

theorem aux_lem_631 (φ : K ≃ₐ[L] K) (n : ℕ) : aux_sym_47 (φ ^ n) = (aux_sym_47 φ)^[n] := by
  induction n with
  | zero => funext P; simp only [pow_zero, Function.iterate_zero, id_eq]; exact aux_sym_324 P
  | succ n ih => funext P; rw [pow_succ, aux_sym_10662, ih, Function.iterate_succ_apply]

theorem aux_lem_472 (φ : K ≃ₐ[L] K) : Function.Bijective (aux_sym_47 φ) :=
  Function.bijective_iff_has_inverse.2 ⟨aux_sym_47 φ⁻¹, fun P => by rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324],
    fun P => by rw [← aux_sym_10662, mul_inv_cancel, aux_sym_324]⟩

theorem lt_of_alg_hom_lem_8 (φ : K ≃ₐ[L] K) (hφ : IsOfFinOrder φ) (P : aux_sym_9762 L K) :
    0 < aux_sym_5201 φ P ∧ aux_sym_5201 φ P ∣ orderOf φ := by
  have hp : Function.IsPeriodicPt (aux_sym_47 φ) (orderOf φ) P := by
    show (aux_sym_47 φ)^[orderOf φ] P = P
    rw [← aux_lem_631, pow_orderOf_eq_one, aux_sym_324]
  exact ⟨hp.minimalPeriod_pos hφ.orderOf_pos, hp.minimalPeriod_dvd⟩

theorem aux_eq_lem_14644 (X : Frame L K) (φ : K ≃ₐ[L] K) (q : K) : pull X φ q = φ q * X.D (φ X.x) ^ 2 := rfl

theorem aux_eq_lem_6883 (X : Frame L K) : pull X 1 = 1 := by
  apply LinearMap.ext; intro f
  rw [aux_eq_lem_14644, AlgEquiv.one_apply, AlgEquiv.one_apply, X.hD, one_pow, mul_one, Module.End.one_apply]

theorem aux_eq_lem_12006 (h_step_43722 : AuxNs339) (X : Frame L K) (φ ψ : K ≃ₐ[L] K) :
    pull X (φ * ψ) = pull X φ * pull X ψ := by
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, aux_eq_lem_14644, aux_eq_lem_14644, aux_eq_lem_14644, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, map_pow, (h_step_43722 L K K X X φ).2.1 (ψ X.x)]
  ring

theorem eq_of_alg_hom_lem_293 (h_step_43722 : AuxNs339) (X : Frame L K) (φ : K ≃ₐ[L] K) (n : ℕ) : pull X (φ ^ n) = pull X φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact aux_eq_lem_6883 X
  | succ n ih => rw [pow_succ, pow_succ, aux_eq_lem_12006 h_step_43722, ih]

theorem aux_sym_79 (hC : AuxNs2638) (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) (f : K) :
    (aux_sym_47 φ P).aux_sym_61 (φ f) = P.aux_sym_61 f ∧ (aux_sym_47 φ P).val (φ f) = P.val f :=
  hC.fld_2163 L K K ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem aux_sym_35 (hC : AuxNs2638) (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) (h : aux_sym_47 φ P = P) (f : K) :
    P.aux_sym_61 (φ f) = P.aux_sym_61 f ∧ P.val (φ f) = P.val f := by
  have := aux_sym_79 hC φ P f
  rw [h] at this
  exact this

theorem aux_eq_lem_4743 (hC : AuxNs2638) (P : aux_sym_9762 L K) : aux_sym_7321 1 P = 1 := by
  unfold aux_sym_7321
  rw [AlgEquiv.one_apply, div_self (P.aux_ne_zero_lem_266 hC.fld_1474), P.aux_lem_319 hC]

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem aux_decl_137 (hC : AuxNs2638) (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) (h : aux_sym_47 φ P = P) (f : K) (hf : f ≠ 0) :
    P.aux_sym_61 (φ f / f) = 0 ∧ P.val (φ f / f) = aux_sym_7321 φ P ^ P.aux_sym_61 f := by
  have hM := hC.aux_sym_7194
  refine ⟨by rw [P.aux_eq_lem_10546 hM (inj φ f hf) hf, (aux_sym_35 hC φ P h f).1, sub_self], ?_⟩
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
  obtain ⟨m, hm⟩ : ∃ m, m = P.aux_sym_61 f := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = f * P.aux_sym_350 ^ (-m) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hf (zpow_ne_zero _ h_step_18726)
  have aux_sym_1189 : P.aux_sym_61 u = 0 := by
    rw [hu, hM L K P _ _ hf (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 hM h_step_18726, hz, hm]; ring
  have hfu : f = u * P.aux_sym_350 ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ h_step_18726, neg_add_cancel, zpow_zero, mul_one]
  have h_step_47166 := inj φ _ h_step_18726
  have hs0 : φ P.aux_sym_350 / P.aux_sym_350 ≠ 0 := div_ne_zero h_step_47166 h_step_18726
  have ha : P.aux_sym_61 (φ P.aux_sym_350 / P.aux_sym_350) = 0 := by
    rw [P.aux_eq_lem_10546 hM h_step_47166 h_step_18726, (aux_sym_35 hC φ P h _).1, sub_self]
  have hb : P.aux_sym_61 (φ u / u) = 0 := by rw [P.aux_eq_lem_10546 hM (inj φ _ hu0) hu0, (aux_sym_35 hC φ P h _).1, sub_self]
  have aux_sym_8526 : φ f / f = φ u / u * (φ P.aux_sym_350 / P.aux_sym_350) ^ m := by
    rw [hfu, map_mul, map_zpow₀, div_zpow]
    have := inj φ _ hu0
    field_simp
  have hvb : P.val (φ u / u) = 1 := by
    rw [P.aux_lem_517 hC (Or.inr ((aux_sym_35 hC φ P h u).1.trans aux_sym_1189).ge) hu0 aux_sym_1189, (aux_sym_35 hC φ P h u).2]
    exact div_self ((P.aux_iff_lem_31 hC hu0 (Or.inr aux_sym_1189.ge)).2 aux_sym_1189)
  have h_step_49849 : P.aux_sym_61 ((φ P.aux_sym_350 / P.aux_sym_350) ^ m) = 0 := by rw [P.aux_eq_lem_11419 hM hs0, ha, mul_zero]
  rw [aux_sym_8526, P.aux_lem_585 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr hb.ge) (Or.inr h_step_49849.ge), hvb, one_mul,
    P.aux_eq_lem_201 hC hs0 ha]
  rfl

theorem aux_decl_48 (hC : AuxNs2638) (h_step_43722 : AuxNs339) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K)
    (h : aux_sym_47 φ P = P) (q : K) (hq : q ≠ 0) :
    P.aux_sym_61 (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = aux_sym_7321 φ P ^ (P.aux_sym_61 q + 2 * X.K P + 2) := by
  have hM := hC.aux_sym_7194
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
  obtain ⟨hDz, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
  have hu : P.aux_sym_61 (φ P.aux_sym_350) = 1 := (aux_sym_35 hC φ P h _).1.trans hz
  have hu0 := inj φ _ h_step_18726
  obtain ⟨h_step_32482, hK'⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hu
  have hc := (h_step_43722 L K K X X φ).1
  have h_step_13533 := (h_step_43722 L K K X X φ).2.1 P.aux_sym_350
  have h_step_2816 := inj φ _ hDz
  obtain ⟨s, hs⟩ : ∃ s, s = X.D (φ P.aux_sym_350) / φ P.aux_sym_350 * P.aux_sym_350 / X.D P.aux_sym_350 := ⟨_, rfl⟩
  have ha0 : X.D (φ P.aux_sym_350) / φ P.aux_sym_350 ≠ 0 := div_ne_zero h_step_32482 hu0
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha0 h_step_18726) hDz
  have aux_sym_10391 : P.aux_sym_61 s = 0 := by
    rw [hs, P.aux_eq_lem_10546 hM (mul_ne_zero ha0 h_step_18726) hDz, hM L K P _ _ ha0 h_step_18726, P.aux_eq_lem_10546 hM h_step_32482 hu0, hz, hu]
    linarith [hK, hK']
  have h_step_48273 := hC.fld_1103 L K X P (φ P.aux_sym_350) hu0
  rw [hu, Int.cast_one] at h_step_48273
  have aux_sym_1561 : P.aux_decl_218 (-(X.K P) - 1) (X.D (φ P.aux_sym_350) / φ P.aux_sym_350) := by
    rw [P.aux_iff_lem_967 ha0, P.aux_eq_lem_10546 hM h_step_32482 hu0, hu, hK']
    linarith
  have h_step_25978 := hC.fld_1124 L K X P P.aux_sym_350 _ hz aux_sym_1561
  have hvs : P.val s = 1 := by rw [hs, ← h_step_25978, h_step_48273]
  have hw0 : (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_step_18726 hDz)
  have aux_sym_706 : q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2 ≠ 0 := mul_ne_zero hq hw0
  obtain ⟨ho, aux_sym_6589⟩ := aux_decl_137 hC φ P h _ aux_sym_706
  have h_step_22105 : P.aux_sym_61 (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) = P.aux_sym_61 q + 2 * X.K P + 2 := by
    rw [hM L K P _ _ hq hw0, P.aux_lem_108 hM (div_ne_zero h_step_18726 hDz), P.aux_eq_lem_10546 hM h_step_18726 hDz, hz, hK]
    push_cast; ring
  have aux_sym_8526 : pull X φ q / q =
      φ (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) / (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) * s ^ 2 := by
    rw [aux_eq_lem_14644, hs, map_mul, map_pow, map_div₀, h_step_13533]
    field_simp
    try ring
  have aux_sym_4074 : P.aux_sym_61 (s ^ 2) = 0 := by rw [P.aux_lem_108 hM hs0, aux_sym_10391, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [aux_sym_8526, hM L K P _ _ (div_ne_zero (inj φ _ aux_sym_706) aux_sym_706) (pow_ne_zero _ hs0), ho, aux_sym_4074, add_zero]
  · rw [aux_sym_8526, P.aux_lem_585 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr ho.ge) (Or.inr aux_sym_4074.ge), aux_sym_6589,
      P.aux_lem_531 hC (Or.inr aux_sym_10391.ge), hvs, one_pow, mul_one, h_step_22105]

theorem aux_sym_8244 (hC : AuxNs2638) (φ ψ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) (h : aux_sym_47 φ P = P) (h' : aux_sym_47 ψ P = P) :
    aux_sym_7321 (φ * ψ) P = aux_sym_7321 φ P * aux_sym_7321 ψ P := by
  have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
  have hu0 := inj φ _ h_step_18726
  have ho := (aux_decl_137 hC ψ P h' P.aux_sym_350 h_step_18726).1
  have aux_sym_8343 := aux_sym_35 hC φ P h (ψ P.aux_sym_350 / P.aux_sym_350)
  have aux_sym_8526 : (φ * ψ) P.aux_sym_350 / P.aux_sym_350 = φ (ψ P.aux_sym_350 / P.aux_sym_350) * (φ P.aux_sym_350 / P.aux_sym_350) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
  have hb : P.aux_sym_61 (φ P.aux_sym_350 / P.aux_sym_350) = 0 := (aux_decl_137 hC φ P h _ h_step_18726).1
  unfold aux_sym_7321
  rw [aux_sym_8526, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr (aux_sym_8343.1.trans ho).ge) (Or.inr hb.ge),
    aux_sym_8343.2, mul_comm]

end LinearMapAlgHomNs

theorem aux_lem_17022 : auxDef_9649 := by
  intro hC h_step_43722 L K _ _ _ _ X
  exact ⟨fun P => ⟨LinearMapAlgHomNs.aux_sym_324 P, LinearMapAlgHomNs.aux_eq_lem_4743 hC P⟩, LinearMapAlgHomNs.aux_eq_lem_6883 X, fun φ ψ =>
    ⟨LinearMapAlgHomNs.aux_sym_10662 φ ψ, LinearMapAlgHomNs.aux_eq_lem_12006 h_step_43722 X φ ψ, fun n => ⟨LinearMapAlgHomNs.aux_lem_631 φ n, LinearMapAlgHomNs.eq_of_alg_hom_lem_293 h_step_43722 X φ n⟩,
      LinearMapAlgHomNs.aux_lem_472 φ, LinearMapAlgHomNs.aux_sym_79 hC φ, fun hφ P => LinearMapAlgHomNs.lt_of_alg_hom_lem_8 φ hφ P,
      fun P h => ⟨LinearMapAlgHomNs.aux_decl_137 hC φ P h, LinearMapAlgHomNs.aux_decl_48 hC h_step_43722 X φ P h, LinearMapAlgHomNs.aux_sym_8244 hC φ ψ P h⟩⟩⟩

end aux_sym_5167.AuxNs6291.AuxNs3879
