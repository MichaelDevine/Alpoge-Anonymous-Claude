module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Matrix.MatrixDetLogEq5
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasurePolyMatrixEq22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249
namespace GaloisNumberFieldNs23

def auxDef_7594 (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

def matrixDef_351 (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j => auxDef_7594 Q i j

theorem aux_eq_lem_14776 {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    matrixDef_351 Q e * aux_sym_10033.auxDef_4167 (1 : ℚ) (-Q) e = 1 := by
  have hq : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  ext i k
  have hk : (k : ℕ) < e := k.isLt
  rw [Matrix.mul_apply]
  simp only [matrixDef_351, aux_sym_10033.auxDef_4167]
  rw [Fin.sum_univ_eq_sum_range (fun j => auxDef_7594 Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold auxDef_7594
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : ¬ ((k : ℕ) ≤ i) := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_neg a, if_neg b, if_neg c]
    ring
  · have c : i = k := Fin.ext h
    have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : (k : ℕ) ≤ i := by omega
    rw [if_neg a, if_pos b, if_pos c, show (i : ℕ) - k + 1 = 1 by omega]
    linear_combination hq
  · have a : (k : ℕ) + 1 ≤ i := by omega
    have b : (k : ℕ) ≤ i := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_pos a, if_pos b, if_neg c]
    obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) - (k + 1) + 1 = n + 1 := ⟨(i : ℕ) - (k + 1), rfl⟩
    rw [hn, show (i : ℕ) - k + 1 = n + 2 by omega]
    linear_combination (Q⁻¹) ^ (n + 1) * hq

theorem aux_le_lem_7546 {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((matrixDef_351 (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have h_step_37700 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_step_37700
  simp only [matrixDef_351, auxDef_7594]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 h1 (by omega)
  · simp only [Rat.cast_zero, abs_zero]
    positivity

theorem log_le_lem_299 (d e : ℕ) (hd : 1 ≤ d) :
    2 * aux_sym_9945 ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold aux_sym_9945
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by push_cast; ring
  rw [hc]
  have h1 : ((e : ℝ) + 1) * d + e * d ≤ 2 * ((e : ℝ) + 1) * d := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have h_step_17229 : 0 ≤ Real.log (2 * (((e : ℝ) + 1) * d + e * d)) := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc 2 * ((((e : ℝ) + 1) * d + e * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d)))
      ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d))) := by gcongr
    _ ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (4 * d * ((e : ℝ) + 1))) := by gcongr
    _ = d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem log_card_le_lem_61 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.AuxNs457 S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.auxDef_6549 (S.map (aux_sym_10033.auxDef_4167 (1 : L) (-(Q : L)) e)) ≤
      h.auxDef_6549 S - aux_sym_3844.aux_sym_6360 S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have h_step_34094 : 1 ≤ Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast h_step_34094
  have h_step_17208 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have h_step_18664 : (0 : ℝ) < 1 / (Q : ℝ) := div_pos one_pos (by exact_mod_cast (show 0 < Q by omega))
  set m : Matrix (Fin (e + 1)) (Fin e) L := aux_sym_10033.auxDef_4167 (1 : L) (-(Q : L)) e with hm
  have h_step_40041 : m = (aux_sym_10033.auxDef_4167 (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [aux_sym_10033.eq_of_ring_hom_lem_163]; simp [hm]
  set h_step_53953 : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := aux_sym_10033.auxDef_4167 (1 : 𝓞 L) (-(Q : 𝓞 L)) e with h_step_12186
  have aux_sym_1617 : m = toF h_step_53953 := by
    simp only [toF, h_step_12186]; rw [aux_sym_10033.eq_of_ring_hom_lem_163]; simp [hm]
  have h_step_38147 : h_step_53953 = (aux_sym_10033.auxDef_4167 (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [aux_sym_10033.eq_of_ring_hom_lem_163]; simp [h_step_12186]
  obtain ⟨sZ, h_step_48637⟩ := AuxNs4796.matrix_eq_lem_64 (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set aux_sym_7044 := aux_decl_305 h.ω h_step_53953 with h_step_26855
  have hsplit : aux_decl_305 h.ω (sZ.map (Int.castRingHom (𝓞 L))) * aux_sym_7044 = 1 := by
    rw [h_step_26855, ← aux_lem_30819, h_step_38147, ← Matrix.map_mul, h_step_48637, Matrix.map_one _ (map_zero _) (map_one _), aux_lem_16731]
  set M := aux_decl_305 h.b m with hM
  have h_step_22929 : M = aux_sym_9362 ℚ aux_sym_7044 := by rw [hM, aux_sym_1617]; exact eq_of_matrix_lem_641 h.ω h.b h.b_eq h_step_53953
  set T := aux_decl_305 h.b ((matrixDef_351 (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have h_step_9608 : T * M = 1 := by
    rw [hT, hM, ← aux_lem_30819, h_step_40041, ← Matrix.map_mul, aux_eq_lem_14776 h_step_17208,
      Matrix.map_one _ (map_zero _) (map_one _), aux_lem_16731]
  have h_step_30236 : matrixDef_16 T (1 / (Q : ℝ)) := by
    intro p q
    have aux_sym_1515 : T p q = matrixDef_351 (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      rw [hT]
      show h.b.repr (algebraMap ℚ L (matrixDef_351 (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := aux_le_lem_7546 hQ e p.1 q.1
    have h2 : |((Finsupp.single q.2 (1 : ℚ) p.2 : ℚ) : ℝ)| ≤ 1 := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [aux_sym_1515, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 h2 (abs_nonneg _) h_step_18664.le
      _ = _ := mul_one _
  have hw1 := h.aux_sym_10175 S hS
  have aux_sym_5848 : h.A.AuxNs457 ((h.e (Fin e) S).map M) := aux_sym_279.of_matrix_lem_316 M hw1
  have hS2 : h.e (Fin (e + 1)) (S.map m) = (h.e (Fin e) S).map M := h.e_map m S
  have hmul := h.deg.eq_of_matrix_lem_872 hw1 T M
  rw [h_step_9608, AuxStruct26.Sub.aux_lem_27450, inf_bot_eq, h.deg.matrix_eq_zero_lem_4 hw1,
    h.deg.eq_zero_of_matrix_lem_27 aux_sym_279.aux_sym_9692 (AuxStruct26.Sub.eq_of_matrix_lem_14 M)] at hmul
  have aux_sym_6589 : h.deg.matrixLogDef_4 (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have aux_sym_5181 : h.e (Fin e) S ⊓ AuxStruct26.Sub.aux_sym_254 M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc AuxStruct26.Sub.aux_sym_254 M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ AuxStruct26.Sub.aux_sym_254 M (AuxStruct26.Sub.aux_sym_254 T ⊥) := AuxStruct26.Sub.aux_lem_427 M bot_le
        _ = ⊥ := by rw [AuxStruct26.Sub.aux_eq_lem_255, h_step_9608, AuxStruct26.Sub.aux_lem_27450]
    rw [h_step_22929, h.deg.eq_of_matrix_lem_790 hw1]
    unfold AuxNs273.aux_sym_10069
    simp only [aux_sym_279.aux_sym_4418, aux_sym_279.aux_decl_255]
    rw [← h_step_22929, aux_sym_5181, h.deg.aux_lem_32774, AuxNs5324.eq_zero_of_matrix_lem_31 hsplit]
    ring
  have hle := h.deg.log_card_le_of_matrix_lem_17 aux_sym_5848 h_step_18664 h_step_30236
  rw [AuxStruct26.Sub.aux_eq_lem_195, h_step_9608, AuxStruct26.Sub.aux_lem_78, h.card_fld_10] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := log_le_lem_299 (Fintype.card h.D) e h_step_34094
  unfold Ext.auxDef_6549
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hfin : h.deg.deg ((h.e (Fin e) S).map M) =
      h.deg.deg (h.e (Fin e) S) + h.deg.matrixLogDef_4 ((h.e (Fin e) S).map M) T := by linarith
  rw [hfin]
  nlinarith [hle, hb]

end GaloisNumberFieldNs23
end aux_sym_9833.Field
