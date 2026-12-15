import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists

noncomputable section

namespace Arithmetic2.EffectiveForm.AbelianHeightsNs148

open V.SchemeSetting SearchHeights

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem core_arithmetic_prop_lem_612 {R S : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R) (e : ∀ a x, S a x ↔ R a x) :
    LinearRecurrenceNs10 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem core_arithmetic_prop_lem_2856 {R S : α → (ℕ → ℂ) → Prop} (h : SchemesCurvesNs14 R) (e : ∀ a x, S a x ↔ R a x) :
    SchemesCurvesNs14 S :=
  ⟨core_arithmetic_prop_lem_612 h.1 e, core_arithmetic_prop_lem_612 h.2 fun a x => not_congr (e a x)⟩

theorem matrix_linear_eq_lem_7446 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) (e : ∀ a x, ψ a x = φ a x) : LinearRecurrenceNs8 ψ := by
  rwa [show ψ = φ from funext fun a => funext fun x => e a x]

theorem linear_recurrence_eq_of_computable_lem_14 (T : PolynomialRingsNs54) {R : β → (ℕ → ℂ) → Prop} (h : SchemesCurvesNs14 R) {f : α → β}
    (hf : Computable f) {v : α × ℕ → ℕ} (core_arithmetic_eq_lem_15176 : Computable v) :
    SchemesCurvesNs14 fun a x => R (f a) fun i => x (v (a, i)) :=
  ⟨T.val_fld_5320.comp h.1 hf core_arithmetic_eq_lem_15176, T.val_fld_5320.comp h.2 hf core_arithmetic_eq_lem_15176⟩

theorem mvpoly_poly_eq_lem_20 (T : PolynomialRingsNs54) {φ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) : SchemesCurvesNs14 fun a x => φ a x = 0 :=
  core_arithmetic_prop_lem_2856 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem core_arithmetic_eq_of_computable_lem_84 (T : PolynomialRingsNs54) {c : α → SearchProcedure} (hc : Computable c) : LinearRecurrenceNs8 fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem core_arithmetic_eq_of_computable_lem_88 (T : PolynomialRingsNs54) {c : α → SearchProcedure} (hc : Computable c) :
    LinearRecurrenceNs8 fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

@[reducible] def ArtinGaloisNs846 (q : List SearchProcedure × SearchProcedure) (x : ℕ → ℂ) : Prop := (∀ c ∈ q.1, c.val x = 0) ∧ q.2.val x ≠ 0

theorem linear_recurrence_eq_zero_lem_32 (T : PolynomialRingsNs54) : SchemesCurvesNs14 fun (q : List SearchProcedure × SearchProcedure) x => ArtinGaloisNs846 q x := by
  have h0 : SchemesCurvesNs14 fun (p : (List SearchProcedure × SearchProcedure) × SearchProcedure) x => p.2.val x = 0 :=
    mvpoly_poly_eq_lem_20 T (core_arithmetic_eq_of_computable_lem_84 T Computable.snd)
  have h1 := (T.term.computable_fld_4 h0 (l := fun q : List SearchProcedure × SearchProcedure => q.1) Computable.fst).1
  have h2 := T.term.not (mvpoly_poly_eq_lem_20 T (core_arithmetic_eq_of_computable_lem_84 T (c := fun q : List SearchProcedure × SearchProcedure => q.2) Computable.snd))
  exact core_arithmetic_prop_lem_2856 (T.term.and h1 h2) fun q x => Iff.rfl

abbrev CoreArithmeticNs1380 : Type := List SearchProcedure × List SearchProcedure × List SearchProcedure × SearchProcedure × ℕ

abbrev CoreArithmeticNs96 : Type := List SearchProcedure × SearchProcedure

abbrev CoreArithmeticNs156 : Type := List CoreArithmeticNs1380 × List CoreArithmeticNs96

theorem computable_eq_lem_1158 : Computable fun p : CoreArithmeticNs1380 => p.1 := Computable.fst
theorem computable_eq_lem_878 : Computable fun p : CoreArithmeticNs1380 => p.2.1 := Computable.fst.comp Computable.snd
theorem computable_eq_lem_1104 : Computable fun p : CoreArithmeticNs1380 => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computable_eq_lem_802 : Computable fun p : CoreArithmeticNs1380 => p.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem computable_eq_lem_1296 : Computable fun p : CoreArithmeticNs1380 => p.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))

def ComplexAnalyticNs2 (p : CoreArithmeticNs1380) (z : ℕ → ℂ) : ℂ := p.2.2.2.1.val (fun i => z (i + 1)) * z 0 ^ (p.2.2.2.2 + 1) +
  ((List.range (p.2.2.2.2 + 1)).map fun i => (p.2.1.getD i []).val (fun i => z (i + 1)) * z 0 ^ i).sum

def CoreArithmeticStepNs2 (p : CoreArithmeticNs1380) (z : ℕ → ℂ) : ℕ → ℂ :=
  coreArithmeticDef_1216 (fun i => z (i + 1)) fun j => (p.2.2.1.getD j []).val z / p.2.2.2.1.val fun i => z (i + 1)

@[reducible] def ArtinGaloisNs2700 (E : α → List SearchProcedure) (q : α × CoreArithmeticNs1380) (z : ℕ → ℂ) : Prop :=
  ArtinGaloisNs846 (q.2.1, q.2.2.2.2.1) (fun i => z (i + 1)) ∧ ComplexAnalyticNs2 q.2 z = 0 ∧ ∃ c ∈ E q.1, c.val (CoreArithmeticStepNs2 q.2 z) ≠ 0

theorem linear_recurrence_eq_lem_640 (T : PolynomialRingsNs54) : LinearRecurrenceNs8 fun (p : CoreArithmeticNs1380) z => ComplexAnalyticNs2 p z := by
  have hθ : LinearRecurrenceNs8 fun (_ : CoreArithmeticNs1380) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have h_step_hyp_27092 : LinearRecurrenceNs8 fun (_ : CoreArithmeticNs1380 × ℕ) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hs : LinearRecurrenceNs8 fun (pi : CoreArithmeticNs1380 × ℕ) (z : ℕ → ℂ) =>
      (pi.1.2.1.getD pi.2 []).val (fun i => z (i + 1)) * z 0 ^ pi.2 :=
    T.term.mul (core_arithmetic_eq_of_computable_lem_88 T ((Primrec.list_getD []).to_comp.comp (computable_eq_lem_878.comp Computable.fst) Computable.snd))
      (T.term.pow h_step_hyp_27092 Computable.snd)
  have hsum := T.term.sum hs (l := fun p : CoreArithmeticNs1380 => List.range (p.2.2.2.2 + 1))
    (Primrec.list_range.to_comp.comp (Computable.succ.comp computable_eq_lem_1296))
  exact T.term.add (T.term.mul (core_arithmetic_eq_of_computable_lem_88 T computable_eq_lem_802) (T.term.pow hθ (Computable.succ.comp computable_eq_lem_1296))) hsum

theorem computable_eq_zero_lem (T : PolynomialRingsNs54) : LinearRecurrenceNs8 fun (pj : CoreArithmeticNs1380 × ℕ) z => CoreArithmeticStepNs2 pj.1 z pj.2 := by
  have hb : ComputablePred fun pj : CoreArithmeticNs1380 × ℕ => pj.2 % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hA : LinearRecurrenceNs8 fun (pj : CoreArithmeticNs1380 × ℕ) (z : ℕ → ℂ) => z (pj.2 / 2 + 1) :=
    T.term.var (Computable.succ.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
  have hB : LinearRecurrenceNs8 fun (pj : CoreArithmeticNs1380 × ℕ) (z : ℕ → ℂ) =>
      (pj.1.2.2.1.getD (pj.2 / 2) []).val z / pj.1.2.2.2.1.val fun i => z (i + 1) :=
    T.term.div (core_arithmetic_eq_of_computable_lem_84 T ((Primrec.list_getD []).to_comp.comp (computable_eq_lem_1104.comp Computable.fst)
      (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))) (core_arithmetic_eq_of_computable_lem_88 T (computable_eq_lem_802.comp Computable.fst))
  exact matrix_linear_eq_lem_7446 (T.term.ite hb hA hB) fun pj z => rfl

theorem linear_recurrence_eq_of_computable_lem_6 (T : PolynomialRingsNs54) {E : α → List SearchProcedure} (hE : Computable E) :
    LinearRecurrenceNs10 fun (q : α × CoreArithmeticNs1380) z => ArtinGaloisNs2700 E q z := by
  have h1 : LinearRecurrenceNs10 fun (q : α × CoreArithmeticNs1380) (z : ℕ → ℂ) => ArtinGaloisNs846 (q.2.1, q.2.2.2.2.1) fun i => z (i + 1) :=
    T.val_fld_5320.comp (linear_recurrence_eq_zero_lem_32 T).1 (f := fun q : α × CoreArithmeticNs1380 => (q.2.1, q.2.2.2.2.1))
      ((computable_eq_lem_1158.comp Computable.snd).pair (computable_eq_lem_802.comp Computable.snd))
      (v := fun sumDef_142 : (α × CoreArithmeticNs1380) × ℕ => sumDef_142.2 + 1) (Computable.succ.comp Computable.snd)
  have h2 : LinearRecurrenceNs10 fun (q : α × CoreArithmeticNs1380) (z : ℕ → ℂ) => ComplexAnalyticNs2 q.2 z = 0 :=
    (mvpoly_poly_eq_lem_20 T (T.term.comp (linear_recurrence_eq_lem_640 T) (f := fun q : α × CoreArithmeticNs1380 => q.2) Computable.snd
      (v := fun sumDef_142 : (α × CoreArithmeticNs1380) × ℕ => sumDef_142.2) Computable.snd)).1
  have core_arithmetic_eq_lem_15176 : LinearRecurrenceNs8 fun (qc : (α × CoreArithmeticNs1380) × SearchProcedure) (z : ℕ → ℂ) => qc.2.val (CoreArithmeticStepNs2 qc.1.2 z) :=
    T.term.val (c := fun qc : (α × CoreArithmeticNs1380) × SearchProcedure => qc.2) Computable.snd
      (φ := fun (h_step_hyp_43950 : ((α × CoreArithmeticNs1380) × SearchProcedure) × ℕ) z => CoreArithmeticStepNs2 h_step_hyp_43950.1.1.2 z h_step_hyp_43950.2)
      (T.term.comp (computable_eq_zero_lem T) (f := fun h_step_hyp_43950 : ((α × CoreArithmeticNs1380) × SearchProcedure) × ℕ => (h_step_hyp_43950.1.1.2, h_step_hyp_43950.2))
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
        (v := fun p : (((α × CoreArithmeticNs1380) × SearchProcedure) × ℕ) × ℕ => p.2) Computable.snd)
  have h3 : LinearRecurrenceNs10 fun (q : α × CoreArithmeticNs1380) (z : ℕ → ℂ) => ∃ c ∈ E q.1, c.val (CoreArithmeticStepNs2 q.2 z) ≠ 0 :=
    T.val_fld_5320.any (R := fun (qc : (α × CoreArithmeticNs1380) × SearchProcedure) z => qc.2.val (CoreArithmeticStepNs2 qc.1.2 z) ≠ 0)
      (T.term.not (mvpoly_poly_eq_lem_20 T core_arithmetic_eq_lem_15176)).1 (hE.comp Computable.fst)
  exact core_arithmetic_prop_lem_612 (T.val_fld_5320.and h1 (T.val_fld_5320.and h2 h3)) fun q z => Iff.rfl

theorem core_arithmetic_exists_lem_254 (z : ℕ → ℂ) : computable_eq_lem_6 (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem poly_abs_sum_exists_lem (g : ℕ → ℂ) (m : ℕ) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

open Polynomial in
theorem linear_recurrence_eq_zero_lem_90 (d : ℂ) (hd : d ≠ 0) (w : ℕ → ℂ) (n : ℕ) :
    ∃ θ : ℂ, d * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => w i * θ ^ i).sum = 0 := by
  let f : ℂ[X] := C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)
  have h1 : (C d * X ^ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow _ hd
  have h2 : (∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree < (C d * X ^ (n + 1)).degree := by
    rw [h1]; exact degree_sum_fin_lt (fun i : Fin (n + 1) => w i)
  have IsPolyCoeffNatDegLePred6 : 0 < f.degree := by
    change 0 < (C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree
    rw [degree_add_eq_left_of_degree_lt h2, h1]
    exact_mod_cast Nat.succ_pos n
  obtain ⟨θ, hθ⟩ := Complex.exists_root IsPolyCoeffNatDegLePred6
  refine ⟨θ, ?_⟩
  have h := hθ.eq_zero
  simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
  rw [poly_abs_sum_exists_lem, ← h, Fin.sum_univ_eq_sum_range (fun i => w i * θ ^ i)]

end Arithmetic2.EffectiveForm.AbelianHeightsNs148
