module
public import Proofs.WittVector.WittMvpolyMatrix6

public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309

namespace AuxNs3903

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def wittRingHomDef_4 (ι : Type) : WittVector p (AuxNs536 K n ι) →+* AuxNs536 K n ι :=
  (iterateFrobenius (AuxNs536 K n ι) p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_25 {ι : Type} (x : WittVector p (AuxNs536 K n ι)) :
    wittRingHomDef_4 p K n ι x = x.coeff 0 ^ p ^ (n - 1) := by
  simp [wittRingHomDef_4, iterateFrobenius_def, WittVector.constantCoeff_apply]

theorem aux_eq_lem_13606 {ι : Type} (l : ι) :
    aux_sym_2528 p (fun _ : ι => n) K (X l) = wittRingHomDef_4 p K n ι (aux_sym_3790 p (fun _ : ι => n) K l) := by
  simp [aux_sym_2528, coeff_eq_of_witt_lem_25]

theorem witt_eval_lem {σ ι : Type} (v : σ → ι) (s : σ →₀ ℕ) :
    aux_sym_2528 p (fun _ : ι => n) K (rename v (monomial s (1 : K))) =
      wittRingHomDef_4 p K n ι (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => n) K (v l)) (monomial s 1)) := by
  rw [eval₂_monomial, monomial_eq]
  simp [map_finsuppProd, aux_eq_lem_13606]

omit [CharP K p] in
theorem witt_lem_44 {σ ι : Type} (e : σ → ι) (s : σ) :
    WittVector.map (pull p K n e).toRingHom (aux_sym_3790 p (fun _ : σ => n) K s) = aux_sym_3790 p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [aux_sym_3790, pull, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [aux_sym_3790, h]

omit [CharP K p] in
theorem witt_eval_of_mvpoly_lem_3 {σ ι α : Type} (e : σ → ι) (x : α → WittVector p (AuxNs536 K n σ))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom (wittMvpolyRingHomDef p K x P) =
      eval₂ (WittVector.map C) (fun l => WittVector.map (pull p K n e).toRingHom (x l)) P := by
  rw [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  ext y j
  simp [WittVector.map_coeff, algebraMap_eq]

omit [Fact p.Prime] [CharP K p] in
theorem aux_le_lem_3350 {ι κ : Type} {k₀ k : ℕ} (h : k₀ ≤ k) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) :
    aux_sym_8787 p K n k₀ r ≤ aux_sym_8787 p K n k r :=
  Submodule.map_mono (inf_le_inf_left _ (restrictSupport_mono K
    (Set.ofPred_subset_ofPred.2 fun _ ha => ha.trans (by exact_mod_cast h))))

end AuxNs3903

open AuxNs3903 in
theorem aux_lem_15258 : auxDef_784 := by
  intro aux_sym_6476 h_step_39391 p _ K α β σ μ _ _ _ _ _ n d k a E den num e u mon hn hk i
  have hb := fun q => h_step_39391 p K n k (wittMvpolyEvalDef_2 p K n den num e u a E mon) q hn hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (.inr (.inl false), i)
    rw [← coeff_eq_of_witt_lem_25] at h
    simp only [wittMvpolyEvalDef_2, mvpolyDef_41, eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, map_sub, map_mul] at h
    simp only [auxDef_7583, wittMvpolyCoeffDef_4, aux_eq_lem_13606, ← coeff_eq_of_witt_lem_25]
    convert h using 3
    rfl
  · have h := hb (.inr (.inl true), i)
    rw [← coeff_eq_of_witt_lem_25] at h
    simp only [wittMvpolyEvalDef_2, mvpolyDef_41, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, map_sub, map_mul, map_pow] at h
    simp only [auxDef_7583, aux_eq_lem_13606]
    exact h
  · intro b j
    have h := hb (.inr (.inr (b, j)), i)
    rw [← coeff_eq_of_witt_lem_25] at h
    simp only [wittMvpolyEvalDef_2, mvpolyDef_41, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_rename, map_sub, map_mul,
      map_add] at h
    simp only [auxDef_7583, mvpolyDef_312, aux_eq_lem_13606, witt_eval_lem]
    convert h using 4
    rfl
  · intro k₀ hk₀
    have hinj : Function.Injective fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    have h_step_21209 : Function.Injective fun l : β => ((.inl l : β ⊕ Bool ⊕ μ × μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    refine le_trans (((aux_sym_6476 p K n).2.2.2.1 _ hinj).2.2.2.2 _ (rel p K n (den i) (num i))
      (wittMvpolyEvalDef_2 p K n den num e u a E mon) k₀ h_step_21209 fun l j _ => ?_) (aux_le_lem_3350 p K n hk₀ _)
    congr 1
    simp only [rel, map_sub, map_mul, witt_eval_of_mvpoly_lem_3, witt_lem_44, wittMvpolyEvalDef_2, mvpolyDef_41, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_rename]
    rfl

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
