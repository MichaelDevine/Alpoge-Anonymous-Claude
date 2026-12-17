import Proofs.WittVector.WittMvpolySubmodule80
import Proofs.WittVector.WittNumberFieldPlace18
import Proofs.WittVector.WittMvpolySubmoduleMem20
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq2
import Proofs.MvPolynomial.MvpolySubmodulePrime14

noncomputable section
namespace aux_sym_4781.AuxNs508.AuxNs4381

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4781.aux_sym_5681.aux_sym_309 (auxDef_3118 mvpolyDef_41 wittRingHomDef_8 coeff_eq_of_witt_lem_33 witt_eval_of_mvpoly_lem_9)

def mvpolyDef_226 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    aux_sym_3628 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (AuxStruct4 K fun _ : auxDef_3118 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => aux_sym_3790 p (fun _ : auxDef_3118 α β μ × Fin d => n) K (l, q.2))
    (mvpolyDef_41 (den q.2) (num q.2) e u a E mon q.1)

def auxDef_8594 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → auxDef_3118 α β μ × Fin d :=
  fun l => (.inl l, i)

theorem aux_injective_lem_198 {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (auxDef_8594 (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem aux_mem_lem_2189 (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (wittRingHomDef_8 K m) (mvpolyDef_41 (den q.2) (num q.2) e u a E mon q.1))) ∈
      aux_sym_5167.aux_sym_8787 p K (m + 1) k (mvpolyDef_226 p K (m + 1) den num e u a E mon) := by
  have he : (mvpolyDef_226 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (wittRingHomDef_8 K m) (mvpolyDef_41 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← coeff_eq_of_witt_lem_33]
    exact witt_eval_of_mvpoly_lem_9 m (fun l => (l, q.2)) _
  rw [← he]
  exact aux_sym_6479.coeff_mem_lem_10 m _ k q hk

theorem aux_mem_lem_2323 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K
                (rename (fun l => auxDef_8594 (μ := μ) i (Sum.inl l)) (map (wittRingHomDef_8 K m) (den i))) ∈
      aux_sym_5167.aux_sym_8787 p K (m + 1) k (mvpolyDef_226 p K (m + 1) den num e u a E mon) := by
  simpa only [mvpolyDef_41, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, auxDef_8594] using
    aux_mem_lem_2189 den num e u a E mon m k hk (.inr (.inl false), i)

theorem aux_mem_lem_2162 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      aux_sym_5167.aux_sym_8787 p K (m + 1) k (mvpolyDef_226 p K (m + 1) den num e u a E mon) := by
  simpa only [mvpolyDef_41, map_sub, map_mul, map_pow, map_X, rename_X] using
    aux_mem_lem_2189 den num e u a E mon m k hk (.inr (.inl true), i)

theorem aux_mem_lem_823 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K
                  (rename (fun s => auxDef_8594 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                aux_sym_2528 p (fun _ : auxDef_3118 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      aux_sym_5167.aux_sym_8787 p K (m + 1) k (mvpolyDef_226 p K (m + 1) den num e u a E mon) := by
  simpa only [mvpolyDef_41, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, auxDef_8594] using
    aux_mem_lem_2189 den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem witt_lem_48 {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (aux_sym_8528.aux_decl_258 p K n e).toRingHom (aux_sym_3790 p (fun _ : σ => n) K s) =
      aux_sym_3790 p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [aux_sym_3790, aux_sym_8528.aux_decl_258, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [aux_sym_3790, h]

omit [CharP K p] in
private theorem witt_eval_of_mvpoly_lem_8 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (aux_sym_8528.aux_decl_258 p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact witt_lem_48 n e (y l)

omit [CharP K p] in
theorem witt_lem_24 (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (aux_sym_8528.aux_decl_258 p K n (auxDef_8594 (μ := μ) i)).toRingHom
        (aux_sym_8528.auxDef_402 p K n (den i) (num i) l) =
      mvpolyDef_226 p K n den num e u a E mon (.inl l, i) := by
  simp only [aux_sym_8528.auxDef_402, mvpolyDef_226, aux_sym_8528.wittMvpolyRingHomDef, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, witt_eval_of_mvpoly_lem_8, witt_lem_48, mvpolyDef_41, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, auxDef_8594]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem aux_le_lem_4079 (n k : ℕ) (h_step_50015 : aux_sym_8528.wittDef_13 p K n) (i : Fin d) :
    (aux_sym_5167.aux_sym_8787 p K n k (aux_sym_8528.auxDef_402 p K n (den i) (num i))).map
        (aux_sym_8528.aux_decl_258 p K n (auxDef_8594 (μ := μ) i)).toLinearMap ≤
      aux_sym_5167.aux_sym_8787 p K n k (mvpolyDef_226 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (h_step_50015 (auxDef_8594 i) (aux_injective_lem_198 i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [witt_lem_24 den num e u a E mon n i l]

omit [CharP K p] in
theorem of_mvpoly_lem_74 (n : ℕ) (h_step_50015 : aux_sym_8528.wittDef_13 p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    aux_sym_8528.aux_decl_258 p K n (auxDef_8594 (μ := μ) i) (aux_sym_2528 p _ K (rename g P)) =
      aux_sym_2528 p _ K (rename (fun x => auxDef_8594 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(h_step_50015 (auxDef_8594 i) (aux_injective_lem_198 i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem of_mvpoly_lem_300 (m : ℕ) {ι : Type} (x : aux_sym_3628 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (aux_sym_2528 p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (aux_sym_2528 p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [aux_sym_2528, aeval_X]
      simp only [aux_sym_3790, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_eval_eq_of_witt_lem_3 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittRingHomDef_8 K m) P) := by
  rw [← coeff_eq_of_witt_lem_33, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem coeff_sum_eq_of_mvpoly_lem_37 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_step_16576 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_step_16576 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end aux_sym_4781.AuxNs508.AuxNs4381
