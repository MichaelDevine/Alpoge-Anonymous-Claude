module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.NumberField.NumberFieldPolyMatrix35
public import Proofs.Galois.GaloisNumberFieldMatrixEq18
public import Proofs.Galois.GaloisNumberFieldMatrixEq16
public import Proofs.Galois.GaloisNumberFieldFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace MeasureGaloisNs129
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem card_eq_lem_162 {k : ℕ} (R : Fin k → ℕ) : Fintype.card (AuxNs6798.AuxNs5479 R) = 2 * ∑ v, R v := by
  simp [AuxNs6798.AuxNs5479, Fintype.card_sigma, Finset.mul_sum]

theorem aux_le_lem_7763 {aux_sym_9065 d H : ℝ} (aux_sym_10160 : 1 ≤ aux_sym_9065) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (aux_sym_9065 * (2 * H) ^ (e - 1)) + 3 * aux_sym_9945 (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log aux_sym_9065 + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have h_step_37480 : 2 ≤ 2 * H * n := by nlinarith
  have h_step_5508 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) h_step_37480
  have h_step_24673 : 0 ≤ Λ := aux_sym_7560.le.trans h_step_5508
  have h_step_18255 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have h_step_14708 : 0 ≤ Real.log aux_sym_9065 := Real.log_nonneg aux_sym_10160
  have h_step_38942 : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log aux_sym_9065 / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg h_step_14708 aux_sym_7560.le
  have aux_sym_989 : 0 ≤ b := div_nonneg h_step_38942 aux_sym_7560.le
  have hca : Real.log aux_sym_9065 = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have h_step_27084 : Real.log aux_sym_9065 ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left h_step_5508 ha0
  have h_step_27884 : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left h_step_5508 aux_sym_989
  have hsplit : (80 + 20 * (Real.log aux_sym_9065 + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have h_step_28299 : Real.log (aux_sym_9065 * (2 * H) ^ (e - 1)) = Real.log aux_sym_9065 + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have h_step_38886 : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have aux_sym_9572 : Real.log (aux_sym_9065 * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [h_step_28299]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul h_step_38886 hlH h_step_18255 (by positivity)
    linarith
  have h_step_46769 : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have h_step_7659 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have aux_sym_10464 : aux_sym_9945 (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold aux_sym_9945
    exact mul_le_mul h_step_46769 hlm (Real.log_nonneg (by linarith)) (by positivity)
  have aux_sym_9278 : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have h_step_33771 : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul aux_sym_9278 h_step_27884 h_step_38942 (by positivity)
    linarith
  have h_step_50869 : ((2 * n : ℕ) : ℝ) * Real.log (aux_sym_9065 * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left aux_sym_9572 (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h_step_35539 : 0 ≤ a * Λ := mul_nonneg ha0 h_step_24673
  have h_step_53302 : 0 ≤ b * Λ := mul_nonneg aux_sym_989 h_step_24673
  have aux_sym_5336 : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn h_step_35539
  have aux_sym_5555 : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn h_step_53302
  have aux_sym_3657 : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn h_step_24673
  have aux_sym_9236 : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have aux_sym_4183 : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have aux_sym_7150 : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have aux_sym_9368 : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have aux_sym_9616 : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have aux_sym_647 : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at h_step_50869
  rw [aux_sym_9616] at h_step_33771
  rw [aux_sym_647]
  have h_step_49059 : 3 * aux_sym_9945 (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← aux_sym_9368]; linarith
  linarith

theorem sum_le_lem_220 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.AuxNs4061 k) (s : Finset (aux_sym_360 L)) (x : aux_sym_360 L → ℝ),
    (∀ p ∈ s, ∃ E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k, E.AuxNs3959 p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e))) →
    ∑ p ∈ s, x p * h.logCardDef_9 p ≤
      2 * E.aux_sym_5734 * (∑ v, h.aux_decl_136 (E.z v) + c * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := by
  classical
  obtain ⟨aux_sym_9065, aux_sym_10160, hN⟩ := GaloisNumberFieldNs35.number_field_matrix_le_lem_2 h
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log aux_sym_9065 + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, aux_sym_6910⟩ := GaloisNumberFieldNs109.sum_le_lem_270 h E
  set c := 80 + 20 * (Real.log aux_sym_9065 + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), ∀ g : aux_sym_360 L → ℝ,
      (∀ p ∈ s, ∃ E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k, E.AuxNs3959 p E' ∧
        g p = aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) →
      ∑ p ∈ s, g p * h.logCardDef_9 p ≤ ∑ v, h.aux_decl_136 (E.z v) + c * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
    intro e he g hg
    obtain ⟨he1, aux_sym_5187⟩ := Finset.mem_Icc.1 he
    have h_step_10895 := hN (matrixDef_292 E.aux_sym_9587 E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (number_field_le_of_matrix_lem E.aux_sym_9587 E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ aux_sym_9065 * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le aux_sym_10160 (one_le_pow₀ (by linarith))
    have hm := h.log_card_le_of_matrix_lem_18 (AuxNs6798.lam E.z E.R) hW (matrixDef_292 E.aux_sym_9587 E.R e) hN1 h_step_10895
      (s.image fun p => p.1.P)
    rw [card_eq_lem_162, Fintype.card_fin] at hm
    have h_step_33369 := aux_le_lem_7763 (d := (Fintype.card h.D : ℝ)) aux_sym_10160 aux_sym_1538 hH (n := E.aux_sym_5734) he1 aux_sym_5187
    set T := s.image fun p : aux_sym_360 L => p.1.P with hT
    have h_step_23817 : ∑ p ∈ s, g p * h.logCardDef_9 p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : aux_sym_360 L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.logCardDef_9, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (GaloisNumberFieldNs27.sum_le_of_finset_lem_61 h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.aux_sym_9836 P (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω (matrixDef_292 E.aux_sym_9587 E.R e)))
            (AuxStruct26.Sub.aux_sym_6126 ⊤ (h.e (AuxNs6798.AuxNs5479 E.R) (AuxNs6798.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.aux_sym_9836 P (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω (matrixDef_292 E.aux_sym_9587 E.R e)))
            (AuxStruct26.Sub.aux_sym_6126 ⊤ (h.e (AuxNs6798.AuxNs5479 E.R) (AuxNs6798.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h_step_10213 : E.aux_sym_5734 = ∑ v, E.R v := rfl
    rw [← h_step_10213] at hm
    rw [h_step_23817]
    linarith
  set g : ℕ → aux_sym_360 L → ℝ := fun e p =>
    if hp : p ∈ s then aux_sym_3844.aux_sym_6360 ((hx p hp).choose.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) else 0 with h_step_39327
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = aux_sym_3844.aux_sym_6360 ((hx p hp).choose.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) := by
    intro e p hp
    simp [h_step_39327, hp]
  calc ∑ p ∈ s, x p * h.logCardDef_9 p = ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), ∑ p ∈ s, g e p * h.logCardDef_9 p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734),
          (∑ v, h.aux_decl_136 (E.z v) + c * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.aux_sym_5734 * (∑ v, h.aux_decl_136 (E.z v) + c * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end MeasureGaloisNs129

end aux_sym_9833.Field
