module

public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem mvpoly_poly_eq_lem_864 {p : MvPolynomial (Fin 2) F} {m : ℕ} (hp : p.IsHomogeneous m)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ m * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← IsPolyCoeffNatDegLePred6, hw]
  ring

private theorem polynomial_rings_ne_zero_lem_418 (a b : F) (x y : Fin 2 → F) : abelianHeightsDef_2 (a • x) (b • y) = a * b * abelianHeightsDef_2 x y := by
  simp only [abelianHeightsDef_2, Pi.smul_apply, smul_eq_mul]
  ring

private theorem polynomial_rings_eq_zero_lem_150 {v : Fin 2 → F} (h : v 1 ≠ 0) : v = v 1 • ![v 0 / v 1, 1] := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h]

private theorem polynomial_rings_lt_lem_34 {v : Fin 2 → F} (h : v 1 = 0) : v = v 0 • ![1, 0] := by
  funext i
  fin_cases i <;> simp [h]

namespace AbelianHeightsNs180

private theorem matrix_linear_prop_lem_6 (f : AbelianHeightsNs180 F δ) (a : F) (x : Fin 2 → F) : f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [lift, Pi.smul_apply, smul_eq_mul]
  exact mvpoly_poly_eq_lem_864 (f.homogeneous e) a x

private theorem polynomial_rings_eq_lem_3020 (f : AbelianHeightsNs180 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ δ ^ n • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, matrix_linear_prop_lem_6, ← pow_mul, pow_succ]

private theorem polynomial_rings_prop_lem_204 (f : AbelianHeightsNs180 F δ) {a : F} {x : Fin 2 → F} (h : f.IsAbelianHeightsExistsPred148 (a • x)) :
    f.IsAbelianHeightsExistsPred148 x := by
  obtain ⟨hx, i, j, hij, hb⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero_smul _ _)
  refine ⟨fun h0 => hx (by simp [h0]), i, j, hij, ?_⟩
  rw [polynomial_rings_eq_lem_3020, polynomial_rings_eq_lem_3020, polynomial_rings_ne_zero_lem_418] at hb
  simpa [ha] using hb

end AbelianHeightsNs180

open Classical in
private def schemeDef_198 (P : Projectivization F (Fin 2 → F)) : Option F :=
  if P.rep 1 = 0 then none else some (P.rep 0 / P.rep 1)

private theorem inj_ne_zero_lem_8 : Function.Injective (schemeDef_198 (F := F)) := by
  intro P Q h
  unfold schemeDef_198 at h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  split_ifs at h with hP hQ hQ
  · have h_ne_zero_hyp_604 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by rw [polynomial_rings_lt_lem_34 hQ, h0, zero_smul])
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    calc (P.rep 0 / Q.rep 0) • Q.rep = (P.rep 0 / Q.rep 0) • Q.rep 0 • ![1, 0] := by
          rw [← polynomial_rings_lt_lem_34 hQ]
      _ = P.rep 0 • ![1, 0] := by rw [smul_smul, div_mul_cancel₀ _ h_ne_zero_hyp_604]
      _ = P.rep := (polynomial_rings_lt_lem_34 hP).symm
  · refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    calc (P.rep 1 / Q.rep 1) • Q.rep = (P.rep 1 / Q.rep 1) • Q.rep 1 • ![Q.rep 0 / Q.rep 1, 1] := by
          rw [← polynomial_rings_eq_zero_lem_150 hQ]
      _ = P.rep 1 • ![P.rep 0 / P.rep 1, 1] := by rw [smul_smul, div_mul_cancel₀ _ hQ, Option.some.inj h]
      _ = P.rep := (polynomial_rings_eq_zero_lem_150 hP).symm

theorem abs_subset_lem_6 : NcardAbsStruct20 := by
  intro F _ δ f S B hS hB
  have h_step_hyp_6472 : schemeDef_198 '' {P : Projectivization F (Fin 2 → F) | f.IsAbelianHeightsExistsPred148 P.rep} ⊆
      insert none (Option.some '' S) := by
    rintro _ ⟨P, hP, rfl⟩
    unfold schemeDef_198
    split_ifs with h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨_, hS ?_, rfl⟩
      rw [Set.mem_ofPred_eq, polynomial_rings_eq_zero_lem_150 h] at hP
      exact f.polynomial_rings_prop_lem_204 hP
  unfold AbelianHeightsNs180.IsNcardAbsLePred4
  calc _ = (schemeDef_198 '' {P : Projectivization F (Fin 2 → F) | f.IsAbelianHeightsExistsPred148 P.rep}).encard :=
        (inj_ne_zero_lem_8.encard_image _).symm
    _ ≤ (insert none (Option.some '' S)).encard := Set.encard_le_encard h_step_hyp_6472
    _ ≤ (Option.some '' S).encard + 1 := Set.encard_insert_le _ _
    _ = S.encard + 1 := by rw [(Option.some_injective F).encard_image]
    _ ≤ B + 1 := by gcongr
    _ = ((B + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end Arithmetic2.PolynomialRingsNs518
