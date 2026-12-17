module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.Polynomial.PolySubmoduleFinsetLe2
public import Proofs.Matrix.MatrixDetSubmoduleEq23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249
namespace GaloisNumberFieldNs18
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def auxDef_6251 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem aux_eq_lem_14471 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : aux_sym_2775 L σ * aux_sym_2775 L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem aux_eq_lem_903 (e : ℕ) :
    aux_sym_2775 L (auxDef_6251 e).symm * (aux_sym_8832 Unit (Fin e)).map (Int.castRingHom L) = aux_sym_10033.auxDef_4167 (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, aux_sym_2775, aux_sym_8832, Matrix.map_apply, aux_sym_10033.auxDef_4167, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [auxDef_6251]
    exact (ite_self _).symm
  | succ i =>
    simp [auxDef_6251]
    by_cases hij : j = i
    · subst hij; simp
    · have aux_sym_8036 : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, aux_sym_8036]

omit [NumberField L] [IsGalois ℚ L] in
theorem aux_eq_lem_7278 (e : ℕ) :
    (aux_sym_2340 Unit (Fin e)).map (Int.castRingHom L) * aux_sym_2775 L (auxDef_6251 e) = aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, aux_sym_2775, aux_sym_2340, Matrix.map_apply, aux_sym_10033.aux_sym_8762, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [auxDef_6251]
  | succ i => simp [auxDef_6251]

theorem aux_lem_26930 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) : h.W.AuxNs457 (E.aux_decl_973 e) := by
  unfold aux_sym_10033.AuxStruct29.aux_decl_973
  exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
    AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem log_le_lem_536 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k), E.aux_sym_10349 (0, 1) → ∀ e : ℕ,
    h.auxDef_6549 (E.aux_decl_973 (e + 1)) ≤ h.auxDef_6549 (E.aux_decl_973 e) + h.auxDef_6549 ((E.aux_decl_973 (e + 1)).map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := aux_lem_26930 h E (e + 1)
  set S := E.aux_decl_973 (e + 1) with hS
  set σ := auxDef_6251 e
  have h_step_5868 : h.W.AuxNs457 (S.map (aux_sym_2775 L σ)) := AuxStruct26.AuxNs457.map _ hw
  have h_step_26491 := h.toExt.log_card_le_lem_98 (κ := Unit) (κ' := Fin e) (S.map (aux_sym_2775 L σ)) h_step_5868
  have aux_sym_8919 : h.auxDef_6549 (S.map (aux_sym_2775 L σ)) = h.auxDef_6549 S := h.toExt.aux_eq_lem_12706 σ S hw
  have aux_sym_5603 : E.aux_sym_10349 (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (aux_sym_2775 L σ)).aux_sym_254 ((aux_sym_8832 Unit (Fin e)).map (Int.castRingHom L)) = E.aux_decl_973 e := by
    rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_14471 σ)
      (by simpa using aux_eq_lem_14471 (L := L) σ.symm), AuxStruct26.Sub.aux_eq_lem_255,
      aux_eq_lem_903, hS]
    exact E.toAuxStruct29.aux_eq_lem_15587 aux_sym_5603 e
  have aux_sym_5060 : (S.map (aux_sym_2775 L σ)).map ((aux_sym_2340 Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) (e + 1)) := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_7278]
  rw [hcomap, aux_sym_5060, aux_sym_8919] at h_step_26491
  have h_step_13495 : 0 ≤ h.A.aux_sym_358 (aux_decl_305 h.ω (toAuxStruct4 (aux_sym_2340 Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (aux_sym_2775 L σ))) /
      Fintype.card h.D :=
    div_nonneg (AuxNs5466.aux_le_lem_8962 _ (h.aux_sym_10175 _ h_step_5868)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at h_step_26491
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have aux_sym_5417 : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left aux_sym_5417 he
  nlinarith

end GaloisNumberFieldNs18
end aux_sym_9833.Field
