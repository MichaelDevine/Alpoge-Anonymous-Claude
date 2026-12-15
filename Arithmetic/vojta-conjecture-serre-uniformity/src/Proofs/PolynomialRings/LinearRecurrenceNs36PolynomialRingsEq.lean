import Proofs.LinearRecurrence.LinearRecurrenceNs36MvpolyPolySum

noncomputable section
namespace Arithmetic2.V.SharpForm.LinearRecurrenceNs36
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_232 {π ι K : Type} [Field K] (p : π → K) (w : ι → K) (F : MvPolynomial (π ⊕ ι) ℤ) :
    aeval w (subst p F) = aeval (Sum.elim p w) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst, map_mul] at hF ⊢
    rw [hF]
    rcases i with k | j <;> simp

private lemma deriv_eq_of_mvpoly_poly_lem_6 {π ι K : Type} [Field K] (p : π → K) (F : MvPolynomial (π ⊕ ι) ℤ) (j : ι) :
    pderiv j (subst p F) = subst p (pderiv (.inr j) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst] at hF ⊢
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, hF]
    rcases i with k | l <;> simp [Pi.single_apply]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1020 {α β : Type} {g : ℕ} {e : α → β} (he : Function.Injective e) {P : MvPolynomial α ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le e P).trans hP.1, ?_⟩
  rw [support_rename_of_injective he, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective he h]
  simpa [coeff_rename_mapDomain e he] using hP.2

private lemma mvpoly_poly_inj_le_lem_8 {α : Type} {g : ℕ} (h : 1 ≤ g) (i : α) : Bounded2 g (X i : MvPolynomial α ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact h, ?_⟩
  simpa [support_X, coeff_X] using Nat.one_le_two_pow

variable {σ ν : Type} [Fintype σ] [Fintype ν] (d r : ℕ) (R : Fin r → MvPolynomial (Option σ) ℤ) (n : σ → ℕ)
  (f : ν → Fin r)

def mvpolyPolyDef_368 : σ ⊕ ν → MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ
  | .inl s => IsMvpolyPolySumLePred6 d (n s) s (.inl s)
  | .inr u => rename .inr (rename (fun o : Option σ => o.elim (.inr u) .inl) (R (f u)))

omit [Fintype σ] [Fintype ν] in
theorem polynomial_rings_prop_lem_1136 (hB : CombinatoricsGraphNs518) {g : ℕ} (hn : ∀ s, n s ≤ d) (hR : ∀ l, Bounded2 g (R l))
    (hg : 2 * d + 1 ≤ g) (i : σ ⊕ ν) : Bounded2 g (mvpolyPolyDef_368 d r R n f i) := by
  have h_eq_hyp_9790 := fun (α β : Type) (P : MvPolynomial α ℤ) => (hB α β g g P 0).2.2.2.2.2.2.2.2.2.1
  rcases i with s | u
  · exact (hB _ Unit (2 * d + 1) g (IsMvpolyPolySumLePred6 d (n s) s (Sum.inl s) : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) 0).1 hg
      (linear_recurrence_prop_lem_28 d hB (hn s) s _)
  · exact h_eq_hyp_9790 _ _ _ (h_eq_hyp_9790 _ _ _ (hR _) _) _

theorem polynomial_rings_eq_of_deriv_lem_6 {K : Type} [Field K] (p : σ × Fin d → K) (w : σ ⊕ ν → K)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ s, aeval (Sum.elim p w) (IsMvpolyPolySumLePred6 d (n s) s (.inl s)) = 0)
    (h_eventually_hyp_196 : ∀ s, aeval (Sum.elim p w) (pderiv (.inr (.inl s)) (IsMvpolyPolySumLePred6 d (n s) s (.inl s))) ≠ 0)
    (hR : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (R (f u)) = 0)
    (hR' : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (pderiv none (R (f u))) ≠ 0) :
    IsMvpolyPolyPropPred238 ∅ (fun i => subst p (mvpolyPolyDef_368 d r R n f i)) w := by
  classical
  have key : ∀ (F : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) (l : σ ⊕ ν),
      aeval w (pderiv l (subst p F)) = aeval (Sum.elim p w) (pderiv (.inr l) F) := fun F l => by
    rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]
  have hinj : ∀ u : ν, Function.Injective (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) := by
    intro u o o' h
    rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all
  have matrix_linear_exists_lem_288 : ∀ u : ν, (Sum.elim p w ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) =
      fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl) := by
    intro u; funext o; rcases o with _ | s <;> rfl
  refine ⟨fun i _ => ?_, fun v _ core_arithmetic_eq_lem_15176 => ?_⟩
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_232]
    rcases i with s | u
    · exact artin_galois_exists_of_submodule_matrix_lem s
    · simp only [mvpolyPolyDef_368, aeval_rename, Function.comp_assoc]
      rw [← Function.comp_assoc, matrix_linear_exists_lem_288]
      exact hR u
  · have hs : ∀ s, v (.inl s) = 0 := by
      intro s
      have h := core_arithmetic_eq_lem_15176 (.inl s) (by simp)
      rw [Fintype.sum_eq_single (Sum.inl s)] at h
      · rw [key] at h
        exact (mul_eq_zero.mp h).resolve_right (h_eventually_hyp_196 s)
      · intro l hl
        rw [key]
        simp only [mvpolyPolyDef_368]
        rw [deriv_sum_eq_zero_lem_6 d (n s) s hl]
        simp
    funext i
    rcases i with s | u
    · exact hs s
    · have h := core_arithmetic_eq_lem_15176 (.inr u) (by simp)
      have hd : ∀ l : σ ⊕ ν, pderiv (Sum.inr l) (mvpolyPolyDef_368 d r R n f (.inr u)) =
          rename Sum.inr (pderiv l (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u)))) :=
        fun l => pderiv_rename Sum.inr_injective l _
      rw [Fintype.sum_eq_single (Sum.inr u)] at h
      · rw [key, hd] at h
        have h2 : pderiv (Sum.inr u) (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u))) =
            rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (pderiv none (R (f u))) :=
          pderiv_rename (hinj u) none _
        rw [h2, aeval_rename, aeval_rename, matrix_linear_exists_lem_288] at h
        exact (mul_eq_zero.mp h).resolve_right (hR' u)
      · intro l hl
        rcases l with s | u'
        · rw [hs s, zero_mul]
        · rw [key, hd, pderiv_eq_zero_of_notMem_vars, map_zero, map_zero, mul_zero]
          intro hmem
          obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
          rcases o with _ | s
          · exact hl (congrArg Sum.inr (Sum.inr_injective ho).symm)
          · exact Sum.inl_ne_inr ho

theorem mvpoly_poly_ne_zero_lem_270 {K : Type} [Field K] [CharZero K] {a g : ℕ} {G : ℕ → ℕ}
    (hE : WittSubspaceNs66.PolynomialRingsNs1758 a G) (p : σ × Fin d → K) (w : σ ⊕ ν → K) (hcard : card σ + card ν ≤ 2 * a)
    (hg : ∀ i, Bounded2 g (mvpolyPolyDef_368 d r R n f i)) (h1 : 1 ≤ g) (he : IsMvpolyPolyPropPred238 ∅ (fun i => subst p (mvpolyPolyDef_368 d r R n f i)) w)
    (t : σ ⊕ ν) : ∃ P : MvPolynomial ((σ × Fin d) ⊕ Option (Fin 0)) ℤ, Bounded2 (G g) P ∧ subst p P ≠ 0 ∧
      aeval (Sum.elim p fun o : Option (Fin 0) => o.elim (w t) Fin.elim0) P = 0 := by
  classical
  obtain ⟨P, hPb, hP0, hPe⟩ := hE g K K (σ × Fin d) (σ ⊕ ν) p ∅ (mvpolyPolyDef_368 d r R n f) (X (.inr t)) w
    (by rw [Fintype.card_sum]; exact hcard) hg (mvpoly_poly_inj_le_lem_8 h1 _) he
  let e : (∅ : Finset (σ ⊕ ν)) → Fin 0 := fun x => (Finset.notMem_empty _ x.2).elim
  have matrix_linear_eq_zero_lem_1192 : Function.Injective e := fun x => (Finset.notMem_empty _ x.2).elim
  have h_step_hyp_26980 : Function.Injective (Option.map e) := Option.map_injective matrix_linear_eq_zero_lem_1192
  have hm : Function.Injective (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) := Sum.map_injective.2 ⟨Function.injective_id, h_step_hyp_26980⟩
  refine ⟨rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) P, polynomial_rings_prop_of_mvpoly_poly_lem_1020 hm hPb, ?_, ?_⟩
  · have hs : ∀ Q : MvPolynomial ((σ × Fin d) ⊕ Option (∅ : Finset (σ ⊕ ν))) ℤ,
        subst p (rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) Q) = rename (Option.map e) (subst p Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp [subst]
      | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
      | mul_X F i hF =>
        simp only [subst, map_mul] at hF ⊢
        rw [hF]
        rcases i with k | o <;> simp
    rw [hs]
    intro h0
    exact hP0 (rename_injective _ h_step_hyp_26980 (by rw [h0, map_zero]))
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_232] at hPe
    rw [aeval_rename]
    convert hPe using 3
    funext x
    rcases x with k | _ | ⟨t', ht'⟩
    · rfl
    · simp [subst]
    · simp at ht'

end Arithmetic2.V.SharpForm.LinearRecurrenceNs36
