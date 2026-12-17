import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank22
namespace aux_sym_5167.aux_sym_7037.AuxNs2870
open AuxNs6291
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K]

theorem eq_zero_of_complex_lem_137 (P : aux_sym_9762 ℂ K) : P.localRingDef_6 0 = 0 := by
  unfold aux_sym_9762.localRingDef_6
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem aux_sym_210 (P : aux_sym_9762 ℂ K) : P.aux_sym_61 0 = 0 := by
  unfold aux_sym_9762.aux_sym_61
  rw [if_pos P.R.zero_mem, eq_zero_of_complex_lem_137, Nat.cast_zero]

theorem aux_lem_603 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) : P.aux_sym_61 1 = 0 := by
  simpa using L.fld_124 ℂ K P 1 one_ne_zero

theorem aux_lem_136 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.aux_sym_61 (f * g) = P.aux_sym_61 f + P.aux_sym_61 g := L.aux_sym_7194 ℂ K P f g hf hg

theorem aux_eq_lem_15486 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {f : K} (hf : f ≠ 0) : P.aux_sym_61 f⁻¹ = -P.aux_sym_61 f := by
  have := L.aux_sym_7194 ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, aux_lem_603 L] at this
  omega

theorem aux_eq_lem_10546 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.aux_sym_61 (f / g) = P.aux_sym_61 f - P.aux_sym_61 g := by
  rw [div_eq_mul_inv, aux_lem_136 L P hf (inv_ne_zero hg), aux_eq_lem_15486 L P hg]
  omega

theorem aux_lem_108 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.aux_sym_61 (f ^ m) = m * P.aux_sym_61 f := by
  induction m with
  | zero => simp [aux_lem_603 L]
  | succ m ih =>
    rw [pow_succ, aux_lem_136 L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem aux_eq_lem_11419 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.aux_sym_61 (f ^ m) = m * P.aux_sym_61 f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, aux_lem_108 L P hf]
  · rw [zpow_neg, zpow_natCast, aux_eq_lem_15486 L P (pow_ne_zero _ hf), aux_lem_108 L P hf]
    ring

theorem alg_hom_eq_zero_lem_20 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.aux_sym_61 (algebraMap ℂ K c) = 0 := L.fld_124 ℂ K P c hc

theorem aux_sym_285 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {f : K} (hf : f ≠ 0) : P.aux_sym_61 (-f) = P.aux_sym_61 f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.aux_sym_7194 ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.fld_124 ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem aux_iff_lem_29 (P : aux_sym_9762 ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.aux_decl_218 n f ↔ n ≤ P.aux_sym_61 f := by
  simp [aux_sym_9762.aux_decl_218, hf]

theorem aux_sym_9741 (P : aux_sym_9762 ℂ K) (n : ℤ) : P.aux_decl_218 n 0 := Or.inl rfl

theorem aux_sym_7075 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {n : ℤ} {f : K} (h : P.aux_decl_218 n f) : P.aux_decl_218 n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [aux_iff_lem_29 P hf] at h
    rw [aux_iff_lem_29 P (neg_ne_zero.2 hf), aux_sym_285 L P hf]
    exact h

theorem aux_lem_26278 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {n : ℤ} {f g : K} (hf : P.aux_decl_218 n f) (hg : P.aux_decl_218 n g) :
    P.aux_decl_218 n (f + g) := L.aux_sym_3120 ℂ K P n f g hf hg

theorem aux_sym_3675 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {n : ℤ} {f g : K} (hf : P.aux_decl_218 n f) (hg : P.aux_decl_218 n g) :
    P.aux_decl_218 n (f - g) := by
  rw [sub_eq_add_neg]
  exact aux_lem_26278 L P hf (aux_sym_7075 L P hg)

theorem aux_lem_27824 (P : aux_sym_9762 ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.aux_decl_218 m f) : P.aux_decl_218 n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem alg_hom_lem_170 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.aux_decl_218 1 (algebraMap ℂ K c) := by
  rw [aux_iff_lem_29 P ((map_ne_zero (algebraMap ℂ K)).2 hc), alg_hom_eq_zero_lem_20 L P hc]
  omega

theorem ne_zero_of_complex_lem_85 (P : aux_sym_9762 ℂ K) {t : K} (ht : P.aux_sym_61 t = 1) : t ≠ 0 := by
  rintro rfl
  rw [aux_sym_210] at ht
  omega

theorem aux_sym_1074 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {t : K} (ht : P.aux_sym_61 t = 1) :
    ∀ c : ℂ, t ≠ algebraMap ℂ K c := by
  intro c hc
  rw [hc] at ht
  by_cases c0 : c = 0
  · rw [c0, map_zero, aux_sym_210] at ht
    omega
  · rw [alg_hom_eq_zero_lem_20 L P c0] at ht
    omega

end aux_sym_5167.aux_sym_7037.AuxNs2870
