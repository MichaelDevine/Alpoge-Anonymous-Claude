module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace18
public import Proofs.MvPolynomial.MvpolyFinsetEvalEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

namespace AuxNs3017

variable {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F}

private theorem eval_eq_lem (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    ((eval x p : E) : F) = eval (fun i => (x i : F)) (p.map (algebraMap E F)) := by
  change algebraMap E F (eval x p) = _
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem aux_eq_lem_2542 (u w : Fin 2 → E) :
    aux_decl_39 (fun i => (u i : F)) (fun i => (w i : F)) = ((aux_decl_39 u w : E) : F) := by
  simp [aux_decl_39]

omit [CharZero F] in
private theorem aux_eq_lem_14105 (a b : F) (u w : Fin 2 → F) :
    aux_decl_39 (a • u) (b • w) = a * b * aux_decl_39 u w := by
  simp only [aux_decl_39, Pi.smul_apply, smul_eq_mul]
  ring

private theorem eq_of_alg_hom_lem_102 {δ : ℕ} {f : AuxNs2124 F δ} {h : AuxNs2124 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (x : Fin 2 → E) :
    (fun i => (h.lift x i : F)) = c • f.lift (fun i => (x i : F)) := by
  funext e
  simp only [AuxNs2124.lift, Pi.smul_apply, smul_eq_mul]
  rw [eval_eq_lem, hf e, eval_mul, eval_C]

private theorem ne_zero_of_alg_hom_lem_11 {δ : ℕ} {f : AuxNs2124 F δ} {h : AuxNs2124 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (hc : c ≠ 0) (x : Fin 2 → E) :
    ∀ n : ℕ, ∃ a : F, a ≠ 0 ∧
      (fun i => ((h.lift^[n] x) i : F)) = a • f.lift^[n] (fun i => (x i : F))
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨a, ha, hx⟩ := ne_zero_of_alg_hom_lem_11 hf hc x n
    refine ⟨c * a ^ δ, mul_ne_zero hc (pow_ne_zero _ ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eq_of_alg_hom_lem_102 hf, hx,
      aux_lem_30633 F δ f a, smul_smul]

private theorem aux_iff_lem_48 (x : Fin 2 → E) : (fun i => (x i : F)) ≠ 0 ↔ x ≠ 0 := by
  refine not_congr ⟨fun h0 => funext fun i => ?_, fun h0 => ?_⟩
  · simpa using congrFun h0 i
  · funext i
    simp [h0]

end AuxNs3017

theorem aux_lem_21683 : AuxNs3017 := by
  intro F _ _ E δ f h c hc hf x
  unfold AuxNs2124.auxDef_7416
  rw [AuxNs3017.aux_iff_lem_48]
  refine and_congr_right' (exists_congr fun i => exists_congr fun j => and_congr_right' ?_)
  obtain ⟨a, ha, hi⟩ := AuxNs3017.ne_zero_of_alg_hom_lem_11 hf hc x i
  obtain ⟨b, hb, hj⟩ := AuxNs3017.ne_zero_of_alg_hom_lem_11 hf hc x j
  have key := AuxNs3017.aux_eq_lem_14105 a b (f.lift^[i] fun k => (x k : F))
    (f.lift^[j] fun k => (x k : F))
  rw [← hi, ← hj, AuxNs3017.aux_eq_lem_2542] at key
  have hE : ((aux_decl_39 (h.lift^[i] x) (h.lift^[j] x) : E) : F) = 0 ↔
      aux_decl_39 (h.lift^[i] x) (h.lift^[j] x) = 0 := by simp
  rw [← hE, key]
  simp [ha, hb]

end aux_sym_5167.AuxNs1607
