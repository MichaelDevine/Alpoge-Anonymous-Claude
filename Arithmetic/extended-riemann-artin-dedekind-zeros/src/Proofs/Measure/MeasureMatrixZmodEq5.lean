module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Polynomial.PolyMatrixDet56

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureMatrixNs49

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem aux_eq_lem_5268 {Γ β : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) (f : Γ → β) :
    H (fun o => f (X o)) = aux_sym_4249.aux_sym_10343.H f := by
  classical
  unfold aux_sym_4249.aux_sym_1256.H aux_sym_4249.aux_sym_10343.H
  have hp : ∀ c, (aux_sym_4249.aux_sym_1256.aux_sym_297 fun o => f (X o) = c) = aux_sym_4249.aux_sym_10343.aux_sym_297 fun g => f g = c :=
    fun c => aux_sym_1069.aux_eq_lem_2616 hX (fun g => f g = c)
  simp_rw [hp]
  apply finsum_eq_sum_of_support_subset
  intro c hc
  rw [Function.mem_support] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra h
  apply hc
  have h0 : aux_sym_4249.aux_sym_10343.aux_sym_297 (fun g : Γ => f g = c) = 0 := by
    unfold aux_sym_4249.aux_sym_10343.aux_sym_297
    rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ hg
      exact h ⟨g, Finset.mem_univ g, hg⟩
  rw [h0, Real.negMulLog_zero]

private def auxDef_7755 {κ m N : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) :
    E × (Fin κ → Fin (m + 1) → ZMod N) ≃ aux_sym_8954 (finsetDef_78 E) N :=
  Equiv.prodCongr
    ((Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.subtypeEquiv (fun a => by simp [finsetDef_78]))
    (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod N)).symm

private theorem aux_eq_lem_4674 {m : ℕ} (v : Fin 3) (Z : Fin (m + 1) → ℤ) : auxDef_22 (aux_sym_115 v) Z = aux_decl_460 v Z := by
  fin_cases v
  · rfl
  · rfl
  · funext j
    simp [auxDef_22, aux_decl_460, matrixDef_64, aux_sym_115, Matrix.mulVec, dotProduct]

theorem zmod_eq_of_finset_lem {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : aux_sym_1797 → aux_sym_8954 (finsetDef_78 E) N) (hX : AuxNs2909 X) :
    H X = aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) := by
  rw [show H X = H (fun o => id (X o)) from rfl, aux_eq_lem_5268 hX,
    ← aux_sym_4249.aux_sym_10343.aux_eq_lem_4749 (auxDef_7755 (N := N) E) id]
  exact aux_sym_4249.aux_sym_10343.aux_eq_lem_11571 (fun ω ω' => by simp)

theorem zmod_of_finset_lem_2 {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : aux_sym_1797 → aux_sym_8954 (finsetDef_78 E) N) (hX : AuxNs2909 X) (v : Fin 3) (i : Fin m) :
    H (fun o => auxDef_10052 (aux_sym_115 v) (i : ℕ) (finsetDef_400 (finsetDef_78 E) N (X o))) =
      aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
        fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
          aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) := by
  have key : ∀ (ω : E × (Fin κ → Fin (m + 1) → ZMod N)) (p : Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ (i : ℕ)}),
      auxDef_10052 (aux_sym_115 v) (i : ℕ) (finsetDef_400 (finsetDef_78 E) N (auxDef_7755 E ω)) p = aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 p.1) p.2.1 := by
    intro ω p
    simp only [auxDef_10052, ← aux_eq_lem_4674]
    rfl
  rw [aux_eq_lem_5268 hX (fun g => auxDef_10052 (aux_sym_115 v) (i : ℕ) (finsetDef_400 (finsetDef_78 E) N g)),
    ← aux_sym_4249.aux_sym_10343.aux_eq_lem_4749 (auxDef_7755 (N := N) E)]
  apply aux_sym_4249.aux_sym_10343.aux_eq_lem_11571
  intro ω ω'
  constructor
  · intro h
    funext p
    simp only [Function.comp_apply, key]
    have hp : (p.2.1 : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le p.2.2
    have := congrFun (congrFun h p.1) ⟨p.2.1, hp⟩
    simpa using this
  · intro h
    funext k l
    have hl : ((Fin.castLE (Nat.succ_le_succ i.2.le) l : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castLE]
      exact Nat.lt_succ_iff.mp l.2
    have := congrFun h (k, ⟨Fin.castLE (Nat.succ_le_succ i.2.le) l, hl⟩)
    simp only [Function.comp_apply, key] at this
    exact this

end aux_sym_10207.Filter.MeasureMatrixNs49
