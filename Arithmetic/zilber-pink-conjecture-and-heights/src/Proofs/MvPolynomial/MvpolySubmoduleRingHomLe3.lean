module
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHom16
public import Proofs.MvPolynomial.MvpolyPrimeFinsetEqZero2
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLt2
public import Proofs.Submodule.FinrankSubmoduleZmod2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ}

theorem aux_le_lem_5504 (m : ℕ) (l : Fin 7) : auxDef_13604 (m + 1) l ≤ m + 1 := by unfold auxDef_13604; split_ifs <;> omega

theorem eq_of_zmod_lem_338 {z : AuxNs4096.aux_sym_3628 (ZMod (p ^ (m + 1)))} {z' : AuxNs4096.aux_sym_3628 ℤ} {ω : Fin 7 →
    ℝ} {θ : ℝ}
    (h : ∀ l, ω l ≠ 0 → z l = (z' l : ZMod (p ^ (m + 1)))) :
    submoduleComapDef (auxDef_13604 (m + 1)) K (aux_sym_1754 p K z) ω θ = submoduleComapDef (auxDef_13604 (m + 1)) K (wittDef_21 p K z') ω θ := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine eq_of_witt_lem_23 fun l hl => witt_eq_lem_2 ?_
  have e : ((z l).val : ℤ) ≡ z' l [ZMOD (p : ℤ) ^ (m + 1)] := by
    rw [h l hl, ZMod.val_intCast]
    exact_mod_cast Int.mod_modEq _ _
  exact e.of_dvd (pow_dvd_pow _ (aux_le_lem_5504 m l))

variable (p K m N) in
def submoduleDef_116 : AuxNs4792 (AuxNs4096.aux_sym_3628 ℤ) → Submodule K (aux_sym_5392 p (auxDef_13604 (m + 1)) K N)
  | .t z T θ => aux_decl_558 p _ K N (submoduleComapDef _ K (wittDef_21 p K z) (aux_sym_5845 T) (θ * N))
  | .c ω γ => aux_decl_558 p _ K N (submoduleDef_41 p _ K (fun l => (ω l : ℝ)) (γ * N))

theorem eval_eq_lem_123 (x : aux_sym_7815 (AuxNs4792 (AuxNs4096.aux_sym_3628 ℤ))) :
    (up (ZMod (p ^ (m + 1))) x).eval (auxDef_2058 p K (m + 1) N) = x.eval (submoduleDef_116 p K m N) := by
  rw [up, aux_sym_7815.map, aux_sym_7815.eval_eq_lem_132]
  congr 1
  funext a
  cases a with
  | t z T θ =>
    simp only [aux_sym_7815.eval.eq_1, AuxNs4792.map, auxDef_2058, submoduleDef_116]
    exact congrArg (aux_decl_558 p _ K N) (eq_of_zmod_lem_338 (K := K) fun _ _ => rfl)
  | c ω γ => rfl

theorem eval_iff_of_submodule_list_lem {α : Type} {f : α → Submodule K (aux_sym_5392 p (auxDef_13604 (m +
    1)) K N)} {x₀ : aux_sym_7815 α} {L : List (aux_sym_7815 α)}
    {Q : AuxStruct4 K (auxDef_13604 (m + 1))} : Q ∈ aux_sym_8427 p _ K N ((aux_sym_7815.listDef_3 x₀ L).eval f) ↔
      Q ∈ aux_sym_8427 p _ K N (x₀.eval f) ∧ ∀ x ∈ L, Q ∈ aux_sym_8427 p _ K N (x.eval f) := by
  induction L with
  | nil => simp [aux_sym_7815.listDef_3]
  | cons x L ih =>
    rw [show aux_sym_7815.listDef_3 x₀ (x :: L) = x.sup (aux_sym_7815.listDef_3 x₀ L) from rfl, aux_sym_7815.eval.eq_2, eq_of_submodule_lem_16,
        Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

theorem eq_zero_of_submodule_lem_7 {V : Type} [AddCommGroup V] [Module K V] {A B : Submodule K V} (h : A ≤
    B) : finrankSubmoduleDef_10 A B = 0 := by
  rw [finrankSubmoduleDef_10, sup_eq_right.2 h, sub_self]

theorem aux_le_lem_303 (T : Finset (Fin 7)) (l : Fin 7) : 0 ≤ aux_sym_5845 T l :=
    by unfold aux_sym_5845; split_ifs <;> norm_num

theorem aux_le_lem_8360 {y : aux_sym_3628 p (Fin 7) K} {ω ω' : Fin 7 → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleComapDef (auxDef_13604 (m + 1)) K y ω θ ≤ submoduleComapDef (auxDef_13604 (m + 1)) K y ω' θ := by
  intro Q hQ
  rw [aux_iff_lem_394] at hQ ⊢
  exact fun I hI => hQ I ((aux_lem_31732 h I).trans hI)

theorem le_of_finset_lem_42 {T T' : Finset (Fin 7)} (h : T ⊆ T') (l : Fin 7) : aux_sym_5845 T l ≤ aux_sym_5845 T' l := by
  unfold aux_sym_5845
  by_cases hl : l ∈ T
  · simp [hl, h hl]
  · simp only [hl, ↓reduceIte]; split_ifs <;> norm_num

theorem eq_of_zmod_finset_lem_19 {z z' : AuxNs4096.aux_sym_3628 (ZMod (p ^ (m +
    1)))} {T : Finset (Fin 7)} {θ : ℝ} (h : ∀ l ∈ T, z l = z' l) :
    submoduleComapDef (auxDef_13604 (m + 1)) K (aux_sym_1754 p K z) (aux_sym_5845 T) θ = submoduleComapDef (auxDef_13604 (m +
        1)) K (aux_sym_1754 p K z') (aux_sym_5845 T) θ := by
  refine eq_of_witt_lem_23 fun l hl => ?_
  have hT : l ∈ T := by_contra fun hn => hl (by simp [aux_sym_5845, hn])
  simp only [aux_sym_1754, wittDef_21, h l hT]

theorem aux_eq_lem_370 : (fun l => (aux_sym_584.aux_sym_7367 l : ℝ)) = aux_sym_5845 {4, 5, 6} := by
  funext l; fin_cases l <;> simp [aux_sym_584.aux_sym_7367, aux_sym_5845]

private theorem le_of_submodule_lem_42 {A B : Submodule K (AuxStruct4 K (auxDef_13604 (m + 1)))} (h : A ≤ B) :
    aux_decl_558 p _ K N B ≤ aux_decl_558 p _ K N A :=
  Submodule.dualAnnihilator_anti (Submodule.comap_mono h)

theorem le_of_zmod_finset_lem_3 {z z' : AuxNs4096.aux_sym_3628 (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, z l = z' l) : auxDef_2058 p K (m + 1) N (.t z T' θ) ≤ auxDef_2058 p K (m + 1) N (.t z' T θ) := by
  refine le_of_submodule_lem_42 ?_
  rw [← eq_of_zmod_finset_lem_19 h]
  exact aux_le_lem_8360 (le_of_finset_lem_42 hT)

theorem le_of_zmod_finset_lem_2 {z z' : AuxNs4096.aux_sym_3628 (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ θ' : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) :
    auxDef_2058 p K (m + 1) N (.t z T' θ') ≤ auxDef_2058 p K (m + 1) N (.t z' T (θ' + θ)) ⊔ auxDef_2058 p K (m +
            1) N (.c aux_sym_584.aux_sym_7367 θ) := by
  set S := T.filter fun l : Fin 7 => (l : ℕ) < 4
  have hS : ∀ l ∈ S, z' l = z l := fun l hl => ((Finset.mem_filter.1 hl).elim (h l)).symm
  have hw : ∀ l, aux_sym_5845 T l ≤ aux_sym_5845 S l + (aux_sym_584.aux_sym_7367 l : ℝ) := by
    intro l
    rw [congrFun aux_eq_lem_370 l]
    unfold aux_sym_5845
    split_ifs with h1 h2 h3 <;> try norm_num
    exact h2 (Finset.mem_filter.2 ⟨h1, by fin_cases l <;> simp_all⟩)
  rw [iff_of_submodule_lem_16]
  simp only [auxDef_2058, eq_of_submodule_lem_16, eq_of_submodule_lem_11]
  rintro Q ⟨⟨h1, hO⟩, h2, -⟩
  refine ⟨?_, hO⟩
  rw [add_mul] at h1
  have h3 := aux_mem_lem_2373 (fun l => NNReal.coe_nonneg _) hw h1 h2
  rw [eq_of_zmod_finset_lem_19 hS] at h3
  exact aux_le_lem_8360 (le_of_finset_lem_42 ((Finset.filter_subset _ _).trans hT)) h3

theorem aux_mem_lem_335 {d B : ℕ} {ω : Fin d → ℤ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ B) : ω ∈ aux_sym_7090 d B := by
  simp only [aux_sym_7090, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun i => ⟨(ω i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  simp [Int.toNat_of_nonneg (h i).1]

private theorem aux_eq_lem_947 {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A)
    (l : Fin 7) : f (sig v e z l) = sig v e (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [sig]

private theorem eq_of_ring_hom_lem_229 {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (z : Fin 2 → A)
    (l : Fin 7) : f (auxDef_9556 v z l) = auxDef_9556 v (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [auxDef_9556]

theorem mvpoly_eval_eq_lem_40 (v : Fin 3) (e : ℕ) (ω : Fin 3 → ℤ) :
    (fun l => eval ω (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l)) = sig v e ω := by
  funext l
  rw [aux_eq_lem_947 (eval ω)]
  simp

theorem mvpoly_eval_eq_lem (v : Fin 3) (ω : Fin 2 → ℤ) :
    (fun l => eval ω (auxDef_9556 v (X : Fin 2 → MvPolynomial (Fin 2) ℤ) l)) = auxDef_9556 v ω := by
  funext l
  rw [eq_of_ring_hom_lem_229 (eval ω)]
  simp

theorem mvpoly_le_lem_287 (v : Fin 3) (e : ℕ) (l : Fin 7) :
    (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l).totalDegree ≤ e + 1 := by
  have hm : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2).totalDegree ≤ e + 1 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by simp)) (by simp))
  have hs : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2 - X 0).totalDegree ≤ e + 1 :=
    (totalDegree_sub _ _).trans (max_le hm (by simp))
  fin_cases v <;> fin_cases l <;> simp [sig] <;> first | exact hm | exact hs

theorem mvpoly_le_lem_324 (v : Fin 3) (l : Fin 7) : (auxDef_9556 v (X : Fin 2 →
    MvPolynomial (Fin 2) ℤ) l).totalDegree ≤ 1 := by
  fin_cases v <;> fin_cases l <;> simp [auxDef_9556]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem aux_eq_lem_4464 {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → ℤ) (l : Fin 7) :
    sig v e (fun i => (z i : A)) l = (sig v e z l : ℤ) := by
  simpa using (aux_eq_lem_947 (Int.castRingHom A) v e z l).symm

theorem aux_eq_lem_10293 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → ℤ) (l : Fin 7) :
    auxDef_9556 v (fun i => (z i : A)) l = (auxDef_9556 v z l : ℤ) := by
  simpa using (eq_of_ring_hom_lem_229 (Int.castRingHom A) v z l).symm

theorem aux_le_lem_2928 : aux_sym_8139 p (auxDef_13604 (m + 1)) K N ≤ submoduleDef_45 p _ K 1 N :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_iff_lem_1151.1 hQ a ha).le

theorem aux_eq_lem_1495 (a b : ℝ) (x : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_377 p ![a, b] x = a * aux_sym_377 p (aux_sym_5845 {0}) x + b * aux_sym_377 p (aux_sym_5845 {1}) x := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [aux_sym_5845] <;> ring

theorem aux_eq_zero_lem_1313 : wittDef_21 p K (0 : Fin 7 → ℤ) = 0 := by
  funext l
  simp [wittDef_21]

end aux_sym_4249.AuxNs4096.aux_sym_9450
