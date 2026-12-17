module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace38
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq4
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq10

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311.AuxNs1843

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {f : auxDef_13761 s.σ.g → X.K} {b : AuxNs1848 s X.F}
  (h : C.AuxNs1843 f b) (sc : auxDef_12251 s.σ.g → X.F) (η : s.auxDef_1933)
include h

theorem aux_lem_14704 {q : aux_sym_5642 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) : b.aux_sym_177 q = AuxNs150.auxDef_3910 C.a q := by
  rw [AuxNs1848.aux_lem_14704 h.aux_sym_4513.branch hq, h.value]

private theorem aux_lem_31023 :
    AuxNs2547 (C.aux_sym_10431 (s.auxDef_10157 η)) (C.aux_sym_2797 (s.auxDef_10157 η)) (b.aux_sym_4716 (s.auxDef_10157 η)) := by
  rw [h.aux_sym_4716]
  exact (C.aux_sym_4741 _).aux_lem_11925

theorem aux_lem_11925 : AuxNs2547 (C.aux_sym_10431 (s.auxDef_10157 η)) (C.aux_sym_2797 (s.auxDef_10157 η)) (b.aux_sym_288 sc η).G :=
  h.aux_lem_31023 η

theorem aux_lem_26871 : (b.aux_sym_288 sc η).AuxNs1637 s.σ.auxDef_1669 (s.auxDef_922 η) :=
  AuxNs1848.aux_lem_11303 h.aux_sym_4513.branch sc η

theorem aux_ne_zero_lem_6 : (b.aux_sym_288 sc η).D ≠ 0 := by
  intro h0
  have h1 := h.aux_sym_4513.nonzero η
  change b.denom η = 0 at h0
  rw [AuxNs6744, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

private theorem aeval_eq_lem_18 : aeval (C.aux_sym_10431 (s.auxDef_10157 η)) (b.aux_sym_4650 η) = C.auxDef_5747 η := by
  rcases η with c | v
  · simp [AuxNs1848.aux_sym_4650, AuxNs1848.aux_sym_8676, AuxNs1848.auxDef_6200, AuxNs1848.aux_decl_415, AuxNs3311.auxDef_5747,
      AuxNs1294.auxDef_10157]
  · rw [AuxNs1848.alg_hom_aeval_eq_lem_14 h.aux_sym_4513.branch, h.poly, h.value]
    rfl

theorem aux_lem_7182 : (b.aux_sym_288 sc η).aux_sym_271 (C.aux_sym_10431 (s.auxDef_10157 η)) = C.auxDef_5747 η :=
  h.aeval_eq_lem_18 η

private theorem aux_eq_lem_8463 :
    aevalAeval (C.aux_sym_10431 (s.auxDef_10157 η)) (C.aux_sym_2797 (s.auxDef_10157 η)) (b.aux_sym_6956 η) = C.auxDef_12983 η := by
  rcases η with c | v
  · simp only [AuxNs1848.aux_sym_6956, map_pow, AuxNs3311.auxDef_12983, AuxNs3311.aux_sym_382, AuxNs1294.auxDef_10157, Sum.elim_inl,
      id, h.aux_sym_4716]
  · rw [AuxNs1848.aeval_eq_lem_78, AuxNs1848.aux_eq_lem_14140 h.aux_sym_4513.branch, h.value,
      h.aeval_eq_lem_18]
    rfl

theorem aux_sym_2154 (c : auxDef_12251 s.σ.g) :
    (b.aux_sym_288 sc η).aux_sym_42 (C.aux_sym_10431 (s.auxDef_10157 η)) (C.aux_sym_2797 (s.auxDef_10157 η)) c = sc c • C.aux_decl_524 f η c := by
  rcases c with i | _ | _
  · have hx := h.aux_lem_31023 η
    have hG : aevalAeval (C.aux_sym_10431 (s.auxDef_10157 η)) (C.aux_sym_2797 (s.auxDef_10157 η))
        (derivative (b.aux_sym_4716 (s.auxDef_10157 η))) ≠ 0 := by
      have hm := C.aux_ne_zero_lem_1174 (.inl (s.auxDef_10157 η))
      simp only [AuxNs3311.auxDef_12983, AuxNs3311.aux_sym_382] at hm
      rw [h.aux_sym_4716]
      exact ne_zero_pow (by have := AuxNs38.aux_le_lem_2594 s.σ; omega) hm
    have hnum := h.aux_sym_1845 (s.auxDef_10157 η) i
    simp only [AuxNs3311.aux_sym_382, ← h.aux_sym_4716] at hnum
    have key := h.aux_sym_4513.alg_hom_aeval_of_derivation_lem_2 (sc := sc) hx hG (aux_sym_1376 X.F X.x) i hnum
    rw [h.aeval_eq_lem_18, h.aux_eq_lem_8463] at key
    obtain ⟨-, hinv⟩ := C.aux_ne_zero_lem_1107 η
    have hw : (aux_sym_1376 X.F (C.auxDef_5747 η) X.x * aux_sym_1376 X.F X.x (C.auxDef_5747 η)) ^ i.1.1 = 1 := by
      rw [hinv, one_pow]
    simp only [AuxNs3311.aux_decl_524, Frame.triv, AuxNs3311.aux_sym_288, LinearMap.mulRight_apply, Algebra.smul_def]
    linear_combination
      (-(b.aux_sym_288 sc η).aux_sym_42 (C.aux_sym_10431 (s.auxDef_10157 η)) (C.aux_sym_2797 (s.auxDef_10157 η)) (.inl i)) * hw +
        aux_sym_1376 X.F (C.auxDef_5747 η) X.x ^ i.1.1 * key
  · rw [AuxNs1848.alg_hom_eq_lem_171, Algebra.smul_def]
    rfl
  · rw [AuxNs1848.alg_hom_lem_56, h.aux_eq_lem_8463, Algebra.smul_def]
    rfl

end AuxNs3311.AuxNs1843

end aux_sym_5167.aux_sym_3096
