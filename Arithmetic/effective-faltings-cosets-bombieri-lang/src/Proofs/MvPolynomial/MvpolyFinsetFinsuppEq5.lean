module

public import Proofs.MvPolynomial.Mvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_eq_lem_43 {p : MvPolynomial (Fin 2) F} {m : ℕ} (hp : p.IsHomogeneous m)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ m * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← aux_sym_8921, hw]
  ring

private theorem aux_eq_lem_14105 (a b : F) (x y : Fin 2 → F) : aux_decl_39 (a • x) (b • y) = a * b * aux_decl_39 x y := by
  simp only [aux_decl_39, Pi.smul_apply, smul_eq_mul]
  ring

private theorem aux_eq_lem_4323 {v : Fin 2 → F} (h : v 1 ≠ 0) : v = v 1 • ![v 0 / v 1, 1] := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h]

private theorem aux_eq_lem_2383 {v : Fin 2 → F} (h : v 1 = 0) : v = v 0 • ![1, 0] := by
  funext i
  fin_cases i <;> simp [h]

namespace AuxNs2124

private theorem aux_lem_128 (f : AuxNs2124 F δ) (a : F) (x : Fin 2 → F) : f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [lift, Pi.smul_apply, smul_eq_mul]
  exact eval_eq_lem_43 (f.homogeneous e) a x

private theorem aux_eq_lem_6780 (f : AuxNs2124 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ δ ^ n • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, aux_lem_128, ← pow_mul, pow_succ]

private theorem aux_lem_3427 (f : AuxNs2124 F δ) {a : F} {x : Fin 2 → F} (h : f.auxDef_7416 (a • x)) :
    f.auxDef_7416 x := by
  obtain ⟨hx, i, j, hij, hb⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero_smul _ _)
  refine ⟨fun h0 => hx (by simp [h0]), i, j, hij, ?_⟩
  rw [aux_eq_lem_6780, aux_eq_lem_6780, aux_eq_lem_14105] at hb
  simpa [ha] using hb

end AuxNs2124

open Classical in
private def auxDef_10458 (P : Projectivization F (Fin 2 → F)) : Option F :=
  if P.rep 1 = 0 then none else some (P.rep 0 / P.rep 1)

private theorem aux_injective_lem_166 : Function.Injective (auxDef_10458 (F := F)) := by
  intro P Q h
  unfold auxDef_10458 at h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  split_ifs at h with hP hQ hQ
  · have h_step_17208 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by rw [aux_eq_lem_2383 hQ, h0, zero_smul])
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    calc (P.rep 0 / Q.rep 0) • Q.rep = (P.rep 0 / Q.rep 0) • Q.rep 0 • ![1, 0] := by
          rw [← aux_eq_lem_2383 hQ]
      _ = P.rep 0 • ![1, 0] := by rw [smul_smul, div_mul_cancel₀ _ h_step_17208]
      _ = P.rep := (aux_eq_lem_2383 hP).symm
  · refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    calc (P.rep 1 / Q.rep 1) • Q.rep = (P.rep 1 / Q.rep 1) • Q.rep 1 • ![Q.rep 0 / Q.rep 1, 1] := by
          rw [← aux_eq_lem_4323 hQ]
      _ = P.rep 1 • ![P.rep 0 / P.rep 1, 1] := by rw [smul_smul, div_mul_cancel₀ _ hQ, Option.some.inj h]
      _ = P.rep := (aux_eq_lem_4323 hP).symm

theorem aux_lem_5644 : auxDef_6897 := by
  intro F _ δ f S B hS hB
  have h_step_5657 : auxDef_10458 '' {P : Projectivization F (Fin 2 → F) | f.auxDef_7416 P.rep} ⊆
      insert none (Option.some '' S) := by
    rintro _ ⟨P, hP, rfl⟩
    unfold auxDef_10458
    split_ifs with h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨_, hS ?_, rfl⟩
      rw [Set.mem_ofPred_eq, aux_eq_lem_4323 h] at hP
      exact f.aux_lem_3427 hP
  unfold AuxNs2124.auxDef_2468
  calc _ = (auxDef_10458 '' {P : Projectivization F (Fin 2 → F) | f.auxDef_7416 P.rep}).encard :=
        (aux_injective_lem_166.encard_image _).symm
    _ ≤ (insert none (Option.some '' S)).encard := Set.encard_le_encard h_step_5657
    _ ≤ (Option.some '' S).encard + 1 := Set.encard_insert_le _ _
    _ = S.encard + 1 := by rw [(Option.some_injective F).encard_image]
    _ ≤ B + 1 := by gcongr
    _ = ((B + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end aux_sym_5167.AuxNs1607
