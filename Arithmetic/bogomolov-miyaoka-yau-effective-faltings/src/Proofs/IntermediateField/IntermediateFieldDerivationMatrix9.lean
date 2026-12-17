module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.Derivation.DerivationMatrixDet39
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem3
public import Proofs.IntermediateField.IntermediateFieldValuationMatrixNeZero3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

def derivationMatrixAlgHomDef_4 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F : Fin n → Derivation ℚ L L) (w : Fin n → K) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a j => F j (algebraMap K L (w a)) / algebraMap K L (w a)

theorem alg_hom_sum_eq_of_derivation_lem_2 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) (hT : aux_sym_8946.auxDef_5423 P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Derivation ℚ L L) (w : P.K) :
    F (algebraMap P.K L w) = ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aux_sym_1508 c w) := by
  classical
  have h_step_39657 := (AuxNs5957.AuxNs373.intermediate_field_iff_lem_6 _).2 (aux_lem_15004 hP)
  let d₁ : Fin P.n → Derivation ℚ P.K L := fun c => (Algebra.linearMap P.K L).compDer (P.aux_sym_1508 c)
  have hd₁ : ∀ c v, d₁ c v = algebraMap P.K L (P.aux_sym_1508 c v) := fun _ _ => rfl
  let d : Derivation ℚ P.K L :=
    F.compAlgebraMap P.K - ∑ c, F (algebraMap P.K L (P.x (T c))) • d₁ c
  have hd : ∀ v, d v = F (algebraMap P.K L v) -
      ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aux_sym_1508 c v) := by
    intro v
    have hs : ∀ s : Finset (Fin P.n), (∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) • d₁ c) v =
        ∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aux_sym_1508 c v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul, hd₁]
    simp only [d, Derivation.sub_apply, Derivation.compAlgebraMap_apply, hs]
  have h0 := ext P.K ⊥ L (Fin P.n) (P.x ∘ T) h_step_39657 d ?_ ?_
  · have := hd w
    rw [h0, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · intro v aux_sym_6589
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 aux_sym_6589
    exact Derivation.map_algebraMap _ q
  · intro b
    rw [hd, sub_eq_zero, Finset.sum_eq_single b]
    · simp [hT b b]
    · intro c _ hcb
      simp [hT b c, Ne.symm hcb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

theorem derivation_sum_eq_lem_2 (dual : AuxNs5957.intermediateFieldDerivationDef_9) (ext : AuxNs5957.intermediateFieldDerivationDef_13)
    {M ι : Type} [Field M] [CharZero M] [Fintype ι] [DecidableEq ι] (ξ : ι → M)
    (hξ : IsTranscendenceBasis ℚ ξ) :
    ∃ F : ι → Derivation ℚ M M, (∀ j k, F j (ξ k) = if j = k then ξ k else 0) ∧
      ∀ (D : Derivation ℚ M M) (z : M), D z = ∑ j, D (ξ j) / ξ j * F j z := by
  obtain ⟨aux_sym_4596, -, h_step_16601⟩ := dual M ⊥ ι ξ ((AuxNs5957.AuxNs373.intermediate_field_iff_lem_6 ξ).2 hξ)
  have h_step_12211 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ M M := fun j => ξ j • aux_sym_4596 j
  have h_step_53335 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * aux_sym_4596 j (ξ k) = _
    rw [h_step_16601]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  refine ⟨F, h_step_53335, fun D z => ?_⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext M ⊥ M ι ξ ((AuxNs5957.AuxNs373.intermediate_field_iff_lem_6 ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, AuxNs5957.AuxNs373.sum_eq_lem_245, sub_eq_zero]
      simp_rw [h_step_53335]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h),
        div_mul_cancel₀ _ (h_step_12211 k)]
  conv_lhs => rw [hsum]
  rw [AuxNs5957.AuxNs373.sum_eq_lem_245]

theorem det_alg_hom_eq_of_derivation_lem_2 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) (hT : aux_sym_8946.auxDef_5423 P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Fin P.n → Derivation ℚ L L) (w : Fin P.n → P.K) :
    (derivationMatrixAlgHomDef_4 F w).det = algebraMap P.K L (P.aux_sym_10671 w) *
      (∏ c, algebraMap P.K L (P.x (T c))) * (derivationMatrixAlgHomDef_4 F (P.x ∘ T)).det := by
  have h : derivationMatrixAlgHomDef_4 F w = (algebraMap P.K L).mapMatrix (AuxNs2660.AuxNs3507.matrixDef_69 P w) *
      Matrix.diagonal (fun c => algebraMap P.K L (P.x (T c))) * derivationMatrixAlgHomDef_4 F (P.x ∘ T) := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, derivationMatrixAlgHomDef_4, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      AuxNs2660.AuxNs3507.matrixDef_69, Function.comp_apply]
    rw [alg_hom_sum_eq_of_derivation_lem_2 ext hP hT (F j) (w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : algebraMap P.K L (P.x (T c)) ≠ 0 := (map_ne_zero _).2 (P.x_ne _)
    rw [map_div₀]
    field_simp
  rw [h, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  rfl

theorem det_alg_hom_eq_of_derivation_lem {P : Pair} (u : Fin P.n → P.K) (hu : P.aux_sym_10671 u ≠ 0) {L : Type}
    [Field L] [CharZero L] [Algebra P.K L] (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ l a, D l (algebraMap P.K L a) = algebraMap P.K L (AuxNs2660.AuxNs3507.derivationSumDef_12 P u l a))
    (w : Fin P.n → P.K) :
    (derivationMatrixAlgHomDef_4 D w).det = algebraMap P.K L (P.aux_sym_10671 w / P.aux_sym_10671 u) := by
  have h : derivationMatrixAlgHomDef_4 D w = (algebraMap P.K L).mapMatrix
      (Matrix.of fun l i => AuxNs2660.AuxNs3507.derivationSumDef_12 P u i (w l) / w l) := by
    ext l i
    simp [derivationMatrixAlgHomDef_4, hD, map_div₀]
  rw [h, ← RingHom.map_det, AuxNs2660.AuxNs3507.matrix_det_eq_lem_70 P u hu w, mul_div_assoc,
    div_self hu, mul_one]

theorem eq_of_derivation_sum_lem_3 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F D : Fin n → Derivation ℚ L L) (ξ : Fin n → L)
    (hD : ∀ l z, D l z = ∑ k, D l (ξ k) / ξ k * F k z) (w : Fin n → K) :
    derivationMatrixAlgHomDef_4 D w = derivationMatrixAlgHomDef_4 F w * derivationMatrixAlgHomDef_4 D ξ := by
  ext a l
  simp only [derivationMatrixAlgHomDef_4, Matrix.mul_apply, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hD l, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
