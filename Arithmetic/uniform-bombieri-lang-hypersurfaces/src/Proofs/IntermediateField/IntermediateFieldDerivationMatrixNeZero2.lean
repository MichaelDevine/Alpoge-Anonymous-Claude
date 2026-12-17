import Proofs.General.AuxLemmas303
import Proofs.Valuation.ValuationMvpolyPoly6
import Proofs.Derivation.DerivationKaehlerMvpoly3

noncomputable section

open aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace IntermediateFieldDerivationNs34

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem aux_ne_zero_lem_465 {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, aux_sym_14 B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, aux_sym_2720, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

def aux_sym_391 (E : Derivation k K K) : IntermediateField k K where
  carrier := {z | E z = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := E.map_algebraMap r
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

theorem eq_zero_of_intermediate_field_derivation_lem_16 {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (E : Derivation k K K) (h : ∀ i, E (x i) = 0) (z : K) : E z = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ aux_sym_391 E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at hle
  exact hle IntermediateField.mem_top

theorem lin_indep_of_derivation_lem (Y : AuxNs400 k K) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) :
    LinearIndependent K (derivationDef_80 Y.x D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h_step_40667 : ∀ i, g 0 * Y.x i + ∑ j, g j.succ * D j (Y.x i) = 0 := by
    intro i
    have := congrFun hg i
    simpa [Fin.sum_univ_succ, derivationDef_80] using this
  have h0 : g 0 = 0 := by simpa [Y.x_zero] using h_step_40667 0
  let E : Derivation k K K := ∑ j, g j.succ • D j
  have hE : ∀ z, E z = ∑ j, g j.succ * D j z := by
    intro z
    simp [E]
  have h_step_4522 : ∀ z, E z = 0 :=
    eq_zero_of_intermediate_field_derivation_lem_16 Y.x Y.intermediate_field_fld_3 E fun i => by simpa [hE, h0] using h_step_40667 i
  have hs : ∀ m : Fin n, g m.succ = 0 := by
    intro m
    have := h_step_4522 (ξ m)
    simpa [hE, hD] using this
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ m => exact hs m

def aux_decl_500 (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (T j))

theorem det_eq_lem_55 (T : Matrix (Fin n) (Fin n) K) : (aux_decl_500 T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [aux_decl_500, Matrix.submatrix]
  rfl

theorem eq_of_derivation_lem_725 {N : ℕ} (x : Fin N → K) (D D' : Fin n → Derivation k K K)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ j z, D' j z = ∑ m, T j m * D m z)
    (α : Fin (n + 1) → Fin N) :
    aux_sym_14 (derivationDef_80 x D') α = T.det * aux_sym_14 (derivationDef_80 x D) α := by
  have h_step_47478 : (Matrix.of fun a b => derivationDef_80 x D' a (α b)) =
      aux_decl_500 T * Matrix.of fun a b => derivationDef_80 x D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, aux_decl_500, derivationDef_80]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, aux_decl_500, derivationDef_80, hT]
  rw [aux_sym_14, aux_sym_14, h_step_47478, Matrix.det_mul, det_eq_lem_55]

end IntermediateFieldDerivationNs34

open IntermediateFieldDerivationNs34

theorem aux_lem_2080 : auxDef_9672 := by
  intro h_step_48183 k K _ _ _ _ n Y hK
  classical
  obtain ⟨h_step_55555, h_step_12211⟩ := hK
  obtain ⟨aux_sym_1531, hD0⟩ := derivation_eq_lem_12 h_step_12211
  obtain ⟨α0, hα0⟩ := aux_ne_zero_lem_465 _ (lin_indep_of_derivation_lem Y hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin (Y.M + 1)) → K := fun p =>
    Y.x p.1 * aux_sym_14 (derivationDef_80 Y.x aux_sym_1531) p.2
  have h_step_18726 : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.intermediate_field_fld_3]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, h_step_26873, aux_sym_4691, hbasis, hdom⟩ := h_step_48183 k K _ n z (0, α0) ⟨h_step_55555, h_step_12211⟩ h_step_18726 hadj
  obtain ⟨D, hD⟩ := derivation_eq_lem_12 hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => aux_sym_1531 j (ζ m.succ / ζ 0)
  have hT : ∀ j w, aux_sym_1531 j w = ∑ m, T j m * D m w := fun j w => sum_eq_of_derivation_lem_34 hbasis hD (aux_sym_1531 j) w
  have aux_sym_6395 : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (h_step_55555 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have h_step_19501 := eq_of_derivation_lem_725 Y.x D aux_sym_1531 T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h_step_26873 i)
  have aux_sym_1515 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero aux_sym_4691 aux_sym_6395, ?_, ?_⟩
  · intro i
    rw [aux_sym_1515, ← hc i]
    simp only [aux_sym_71, z, h_step_19501, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).aux_lem_454 (T.det)⁻¹
    simp only [z, h_step_19501] at h
    convert h using 1
    · funext i
      exact aux_sym_1515 i
    · field_simp

end aux_sym_5167.AuxNs5459
