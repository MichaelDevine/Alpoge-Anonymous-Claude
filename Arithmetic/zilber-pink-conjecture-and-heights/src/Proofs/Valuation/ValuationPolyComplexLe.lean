import Proofs.MvPolynomial.MvpolyPolyAlgHom37
import Proofs.Valuation.ValuationPolyMatrixMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5849
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem aux_sym_216 (aux_sym_4826 : ∃ ρ, 1 < v ρ) (h_step_9150 : ∃ ρ, 1 < v' ρ) : aux_sym_4970.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := aux_sym_373 d
  have c := aux_sym_294 (S := S) (P := fun k x => x ∈ aux_sym_4970.aux_decl_224 (k + 1) (S : Set (K × K'))) (fun _ => aux_sym_4970.aux_sym_363) ⟨aux_sym_4970.aux_sym_65, aux_sym_4970.aux_sym_173, aux_sym_4970.aux_sym_191 aux_sym_4970.aux_sym_173⟩
    fun _ _ _ p q => ⟨aux_sym_4970.add p q, aux_sym_4970.mul p q⟩
  obtain ⟨b', g⟩ := aux_sym_3597 aux_sym_4826 h_step_9150 (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (aux_sym_4970.up (c _ x p) l') y (aux_sym_4970.up (c _ y q) l')) b
  have e : ∀ f ∈ aux_sym_4970.aux_sym_123 d (aux_sym_4970.aux_decl_224 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (aux_sym_39 fun i m => mul (k := d) ?_ (mono (pow (k := 0) (aux_sym_363 (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ aux_sym_256, e ▸ aux_sym_62, aux_sym_363 (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem aux_sym_1168 : aux_sym_4970.aux_sym_3505 (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem aux_sym_4826 {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem aux_lem_23891 : aux_sym_4729.K.auxDef_8317 := aux_sym_4970.aux_lem_15294 (T := complexDef_579) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => aux_sym_1168 (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => aux_sym_216 (aux_sym_4826 w.2) (aux_sym_4826 w'.2)

end aux_sym_4729.aux_sym_5849
