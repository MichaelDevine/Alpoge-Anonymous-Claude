import Proofs.MvPolynomial.MvpolyRingHomAlgHom19

set_option linter.unusedSectionVars false

namespace aux_sym_9224

open aux_sym_9224.K MvPolynomial

variable [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] {R : Type} [CommRing R] [Algebra R aux_sym_4014] [aux_sym_8072 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {σ : Type} [Fintype σ] {S : A → Finset (MvPolynomial σ R)}
  {t : σ → A → ∀ i, (ι → Ω i) → Ω i}

section
omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass]

variable (σ) in
noncomputable def finsuppListDef (l : List ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => l.count (Fintype.equivFin σ k).1

theorem eq_of_list_lem_140 (l : List ℕ) (k : σ) : finsuppListDef σ l k = l.count (Fintype.equivFin σ k).1 := rfl

end

omit [aux_sym_7783.ComputableClass] [Algebra R aux_sym_4014] [aux_sym_8072 R] [Primcodable aux_sym_4014] in
theorem aux_eq_lem_6668 (k : σ) : aux_sym_379 R σ (Fintype.equivFin σ k) = X k := by simp [aux_sym_379]

omit [aux_sym_7783.ComputableClass] [Algebra R aux_sym_4014] [aux_sym_8072 R] [Primcodable aux_sym_4014] in
theorem prod_eq_of_list_lem_10 (l : List ℕ) : (l.map (aux_sym_379 R σ)).prod = monomial (finsuppListDef σ l) 1 := by
  induction l with
  | nil => rw [show finsuppListDef σ [] = 0 from Finsupp.ext fun _ => rfl]; rfl
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : n < Fintype.card σ
    · obtain ⟨k, rfl⟩ : ∃ k, (Fintype.equivFin σ k).1 = n :=
        ⟨(Fintype.equivFin σ).symm ⟨n, h⟩, by simp⟩
      rw [aux_eq_lem_6668, X, monomial_mul_monomial, one_mul]
      congr 2
      ext j
      classical
      simp [eq_of_list_lem_140, List.count_cons, Finsupp.single_apply, Fin.val_inj, add_comm]
    · rw [aux_sym_379, dif_neg h, one_mul]
      congr 2
      ext j
      rw [eq_of_list_lem_140, eq_of_list_lem_140, List.count_cons_of_ne]
      rintro rfl
      exact h (Fin.isLt _)

omit [aux_sym_7783.ComputableClass] in
theorem sum_eq_lem_590 (m : aux_sym_8100) :
    aux_sym_5331 R σ m = (m.map fun t => monomial (finsuppListDef σ t.1) (aux_sym_7769 t.2 : R)).sum := by
  simp only [aux_sym_5331, prod_eq_of_list_lem_10, C_mul_monomial, mul_one]

omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] in
theorem computable_of_list_lem_15 {l : A → List ℕ} (hl : Computable l) (n : ℕ) :
    Computable fun a => (l a).count n :=
  (aux_sym_7783.aux_decl_250 (aux_sym_7783.aux_lem_469 hl (h := fun _ b => decide (b = n))
    (aux_sym_7783.aux_eq_lem_7371 Computable.snd (Computable.const n)).decide)).of_eq fun a => by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2

omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] in
theorem computable_sum_lem {f : σ → A → ℕ} (h : ∀ k, Computable (f k)) : Computable fun a => ∑ k, f k a := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact Computable.const 0
  | insert k s hk ih => exact (aux_sym_7783.add (h k) ih).of_eq fun a => by rw [Finset.sum_insert hk]

attribute [local irreducible] aux_sym_2464 aux_sym_9950

section
variable {R' : Type} [CommRing R'] [Algebra R' aux_sym_4014] [aux_sym_8072 R'] {f : ∀ i, R' →+* Ω i}

theorem eval_of_computable_lem (hf : aux_sym_2464 e fun (n : ℕ) i (_ : ι → Ω i) => f i (aux_sym_7769 n)) {m : A → aux_sym_8100}
    (hm : Computable m) (ht : ∀ k, aux_sym_2464 e (t k)) :
    aux_sym_2464 e fun a i x => eval₂ (f i) (fun k => t k a i x) (aux_sym_5331 R' σ (m a)) :=
  (aux_sym_2464.sum_of_computable_list_lem (F := fun y : A × List ℕ × ℕ => fun i x => f i (aux_sym_7769 y.2.2) *
      ∏ k, t k y.1 i x ^ y.2.1.count (Fintype.equivFin σ k).1)
    ((hf.comp (aux_sym_7783.snd .snd)).mul (.prod_lem_30 fun k => ((ht k).comp .fst).pow
      (computable_of_list_lem_15 (aux_sym_7783.aux_decl_90 .snd) _))) hm).aux_lem_439 fun a i x => by
    rw [sum_eq_lem_590, ← coe_eval₂Hom, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp [eval₂_monomial, Finsupp.prod_fintype, eq_of_list_lem_140]

theorem eval_eq_zero_of_mvpoly_finset_lem (hf : aux_sym_2464 e fun (n : ℕ) i (_ : ι → Ω i) => f i (aux_sym_7769 n))
    {S : A → Finset (MvPolynomial σ R')} (h : AuxNs6840 S) (ht : ∀ k, aux_sym_2464 e (t k)) :
    aux_sym_9950 e fun a i x => ∀ m ∈ S a, eval₂ (f i) (fun k => t k a i x) m = 0 := by
  obtain ⟨L, hL, k⟩ := h
  have h0 := eval_of_computable_lem (t := fun k (y : A × aux_sym_8100) => t k y.1) (m := fun y => y.2) hf .snd
    fun k => (ht k).comp (g := fun y : A × aux_sym_8100 => y.1) .fst
  have h1 := (h0.eq aux_sym_2464.aux_sym_256).mem_of_computable_list_lem_5 hL
  exact h1.congr fun a i x => by simp [k, mvpoly_finset_aux]

theorem of_mvpoly_finset_lem_3 {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    (hf : aux_sym_2464 e fun (n : ℕ) i (_ : ι ⊕ J → Ω i) => f i (aux_sym_7769 n))
    {S : A → Finset (MvPolynomial (Σ j, d j) R')} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}
    (h : AuxNs6840 S) (ht : ∀ j k, aux_sym_2464 e fun a i x => t a i x j k) :
    aux_sym_9950 e fun a i x => aux_sym_7044 (f i) (S a) (t a i x) := by
  have h0 := eval_eq_zero_of_mvpoly_finset_lem hf h fun y : Σ j, d j =>
    (aux_sym_2464.aux_sym_353 (Sum.inr y.1)).mul ((ht y.1 y.2).aux_sym_89 Sum.inl)
  exact aux_sym_9950.all (P := fun a i x (c : J → Ω i) =>
    ∀ m ∈ S a, eval₂ (f i) (fun y => c y.1 * t a i x y.1 y.2) m = 0) h0

end

theorem aux_lem_19514 : aux_sym_2464 e fun (n : ℕ) i (_ : ι → Ω i) => e i (aux_sym_7769 n) := .aux_sym_2745 aux_sym_8072.comp

theorem alg_hom_of_ring_hom_lem_9 {e : ∀ i, aux_sym_4014 →+* Ω i} :
    aux_sym_2464 e fun (n : ℕ) i (_ : ι → Ω i) => ((e i).comp (algebraMap R aux_sym_4014)) (aux_sym_7769 n) :=
  aux_sym_2464.aux_sym_2745 (c := fun n => algebraMap R aux_sym_4014 (aux_sym_7769 n)) aux_sym_8072.comp

theorem of_computable_list_lem_2 {σ : Type} {t : σ → A → ∀ i, (ι → Ω i) → Ω i} (ht : ∀ k, aux_sym_2464 e (t k)) (l : List σ)
    {n : A → ℕ} (hn : Computable n) :
    aux_sym_2464 e fun a i x => (l.map fun k => t k a i x).getD (n a) 0 := by
  induction l generalizing n with
  | nil => exact aux_sym_2464.aux_sym_256.aux_lem_439 fun _ _ _ => by simp
  | cons k l ih =>
    refine (aux_sym_2464.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 hn (.const 0)) (ht k) (ih (aux_sym_7783.aux_sym_60 hn (.const 1)))).aux_lem_439 fun a i x => ?_
    cases n a <;> simp

theorem aux_surjective_lem_55 : Function.Surjective (aux_sym_5331 R σ) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := aux_sym_8072.surj a
    exact ⟨[([], n)], by simp [aux_sym_5331]⟩
  | add p q h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨m', rfl⟩ := k
    exact ⟨m ++ m', by simp [aux_sym_5331]⟩
  | mul_X p k h =>
    obtain ⟨m, rfl⟩ := h
    refine ⟨m.map fun t => ((Fintype.equivFin σ k).1 :: t.1, t.2), ?_⟩
    rw [aux_sym_5331, aux_sym_5331, ← List.sum_map_mul_right, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons, aux_eq_lem_6668]
    ring

theorem aux_surjective_lem_33 : Function.Surjective (mvpoly_finset_aux R σ) := fun S => by
  obtain ⟨L, hL⟩ := (aux_surjective_lem_55 (R := R) (σ := σ)).list_map S.toList
  exact ⟨L, by ext; simp [mvpoly_finset_aux, hL]⟩

theorem mvpoly_sum_le_lem_10 (m : aux_sym_8100) : (aux_sym_5331 R σ m).totalDegree ≤ (m.map fun t => t.1.length).sum := by
  have := (algebraMap R aux_sym_4014).domain_nontrivial
  have h : ∀ l : List ℕ, (l.map (aux_sym_379 R σ)).prod.totalDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
      unfold aux_sym_379
      split_ifs <;> simp
  induction m with
  | nil => simp [aux_sym_5331]
  | cons s m ih =>
    rw [aux_sym_5331, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le (le_add_right ((totalDegree_mul _ _).trans ?_))
      (le_add_left ih))
    rw [totalDegree_C, zero_add]
    exact h _

theorem AuxNs6840.aux_decl_6 : AuxNs6840 (mvpoly_finset_aux R σ) := ⟨_, Computable.id, fun _ => rfl⟩

theorem AuxNs6840.const (S : Finset (MvPolynomial σ R)) : AuxNs6840 fun _ : A => S :=
  let ⟨L, h⟩ := aux_surjective_lem_33 S
  ⟨_, Computable.const L, fun _ => h.symm⟩

theorem AuxNs6840.comp (h : AuxNs6840 S) {g : B → A} (hg : Computable g) : AuxNs6840 fun b => S (g b) :=
  let ⟨_, hL, k⟩ := h
  ⟨_, hL.comp hg, fun _ => k _⟩

theorem aux_sym_2464.aux_sym_5331 {m : A → aux_sym_8100} (hm : Computable m) (ht : ∀ k, aux_sym_2464 e (t k)) :
    aux_sym_2464 e fun a i x => eval₂ (e i) (fun k => t k a i x) (aux_sym_9224.aux_sym_5331 R σ (m a)) :=
  eval_of_computable_lem aux_lem_19514 hm ht

theorem aux_sym_2464.aux_decl_121 {m : A → aux_sym_8100} (hm : Computable m) (ht : ∀ k, aux_sym_2464 e (t k)) (j : σ) :
    aux_sym_2464 e fun a i x => eval₂ (e i) (fun k => t k a i x) (MvPolynomial.pderiv j (aux_sym_9224.aux_sym_5331 R σ (m a))) := by
  classical
  refine (aux_sym_2464.sum_of_computable_list_lem (F := fun y : A × List ℕ × ℕ => fun i x => e i (aux_sym_7769 y.2.2) *
      (y.2.1.count (Fintype.equivFin σ j).1 : ℕ) *
      ∏ k, t k y.1 i x ^ (y.2.1.count (Fintype.equivFin σ k).1 - Finsupp.single j 1 k))
    (((aux_lem_19514.comp (aux_sym_7783.snd .snd)).mul (.aux_sym_121 (computable_of_list_lem_15 (aux_sym_7783.aux_decl_90 .snd) _))).mul
      (.prod_lem_30 fun k => ((ht k).comp .fst).pow
      (aux_sym_7783.aux_sym_60 (computable_of_list_lem_15 (aux_sym_7783.aux_decl_90 .snd) _) (.const _)))) hm).aux_lem_439 fun a i x => ?_
  rw [sum_eq_lem_590, map_list_sum, ← coe_eval₂Hom, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  simp [pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype, eq_of_list_lem_140]

theorem aux_sym_2464.aux_decl_80 {σ : Type} (p : MvPolynomial σ R) {t : σ → A → ∀ i, (ι → Ω i) → Ω i}
    (ht : ∀ k, aux_sym_2464 e (t k)) : aux_sym_2464 e fun a i x => eval₂ (e i) (fun k => t k a i x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (aux_sym_2464.aux_sym_2745 (c := fun _ => c) (.const _)).aux_lem_439 fun _ _ _ => by simp
  | add p q h k => exact (h.add k).aux_lem_439 fun _ _ _ => by simp
  | mul_X p n h => exact (h.mul (ht n)).aux_lem_439 fun _ _ _ => by simp

theorem aux_sym_2464.aux_sym_4158 {e : ∀ i, aux_sym_4014 →+* Ω i} {m : A → aux_sym_8100} (hm : Computable m) (ht : ∀ k, aux_sym_2464 e (t k)) :
    aux_sym_2464 e fun a i x => eval₂ ((e i).comp (algebraMap R aux_sym_4014)) (fun k => t k a i x) (aux_sym_9224.aux_sym_5331 R σ (m a)) :=
  eval_of_computable_lem alg_hom_of_ring_hom_lem_9 hm ht

theorem aux_sym_9950.aux_decl_108 (h : AuxNs6840 S) (ht : ∀ k, aux_sym_2464 e (t k)) :
    aux_sym_9950 e fun a i x => ∀ m ∈ S a, eval₂ (e i) (fun k => t k a i x) m = 0 :=
  eval_eq_zero_of_mvpoly_finset_lem aux_lem_19514 h ht

section
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
  {S : A → Finset (MvPolynomial (Σ j, d j) R)} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}

theorem aux_sym_9950.aux_sym_7331 (h : AuxNs6840 S) (ht : ∀ j k, aux_sym_2464 e fun a i x => t a i x j k) :
    aux_sym_9950 e fun a i x => aux_sym_7044 (e i) (S a) (t a i x) :=
  of_mvpoly_finset_lem_3 aux_lem_19514 h ht

theorem aux_sym_9950.aux_sym_2529 {e : ∀ i, aux_sym_4014 →+* Ω i} (h : AuxNs6840 S) (ht : ∀ j k, aux_sym_2464 e fun a i x => t a i x j k) :
    aux_sym_9950 e fun a i x => aux_sym_7044 ((e i).comp (algebraMap R aux_sym_4014)) (S a) (t a i x) :=
  of_mvpoly_finset_lem_3 alg_hom_of_ring_hom_lem_9 h ht

end

theorem list_lem_5 {M : Type} [Fintype M] (w : σ → M → ℕ) : ComputablePred fun x : aux_sym_8100 × List ℕ =>
    IsWeightedHomogeneous w (aux_sym_5331 R σ x.1) fun j => x.2.getD (Fintype.equivFin M j) 0 := by
  have h1 : Computable fun y : (aux_sym_8100 × List ℕ) × List ℕ × ℕ => (y.1.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.2.1.count (Fintype.equivFin σ k).1 then
        algebraMap R aux_sym_4014 (aux_sym_7769 s.2) else 0).sum :=
    aux_sym_7783.aux_sym_4824 (aux_sym_7783.map (aux_sym_7783.aux_decl_90 .fst) (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_sym_2125 fun k => aux_sym_7783.aux_eq_lem_7371 (computable_of_list_lem_15 (aux_sym_7783.aux_decl_90 .snd) _)
      (computable_of_list_lem_15 (aux_sym_7783.aux_decl_90 (aux_sym_7783.snd .fst)) _)) (aux_sym_8072.comp.comp (aux_sym_7783.snd .snd)) (.const 0)))
  refine (aux_sym_7783.mem_of_computable_list_lem (r := fun (x : aux_sym_8100 × List ℕ) (y : List ℕ × ℕ) => ¬ (x.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.1.count (Fintype.equivFin σ k).1 then
        algebraMap R aux_sym_4014 (aux_sym_7769 s.2) else 0).sum = 0 →
      ∀ j, ∑ k, y.1.count (Fintype.equivFin σ k).1 * w k j = x.2.getD (Fintype.equivFin M j) 0)
    (aux_sym_7783.aux_lem_13042 (aux_sym_7783.aux_eq_lem_7371 h1 (.const 0)).not (aux_sym_7783.aux_sym_2125 fun j => aux_sym_7783.aux_eq_lem_7371
    (computable_sum_lem fun k => aux_sym_7783.mul (computable_of_list_lem_15 (aux_sym_7783.aux_decl_90 .snd) (Fintype.equivFin σ k).1) (.const (w k j)))
    (aux_sym_7783.computable_lem_2 (aux_sym_7783.snd .fst) (.const (Fintype.equivFin M j).1) (.const 0)))) .fst).of_eq
    fun ⟨m, v⟩ => ?_
  classical
  have c : ∀ d, (aux_sym_5331 R σ m).coeff d =
      (m.map fun s => if finsuppListDef σ s.1 = d then (aux_sym_7769 s.2 : R) else 0).sum := fun d => by
    rw [sum_eq_lem_590, ← lcoeff_apply (R := R), map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => coeff_monomial _ _ _)
  have c' : ∀ l : List ℕ, (m.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = l.count (Fintype.equivFin σ k).1 then
        algebraMap R aux_sym_4014 (aux_sym_7769 s.2) else 0).sum = 0 ↔ (aux_sym_5331 R σ m).coeff (finsuppListDef σ l) = 0 := fun l => by
    rw [← map_eq_zero_iff _ (aux_sym_8072.inj (R := R)), c, map_list_sum, List.map_map]
    refine Eq.congr_left (congrArg _ (List.map_congr_left fun s _ => ?_))
    simp only [Function.comp_apply, Finsupp.ext_iff, eq_of_list_lem_140]
    split_ifs <;> simp
  have wt : ∀ l : List ℕ, (∀ j, ∑ k, l.count (Fintype.equivFin σ k).1 * w k j =
      v.getD (Fintype.equivFin M j) 0) ↔
      Finsupp.weight w (finsuppListDef σ l) = fun j => v.getD (Fintype.equivFin M j) 0 := fun l => by
    simp [_root_.funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, eq_of_list_lem_140]
  simp only [c', wt]
  refine ⟨fun h d hd => ?_, fun h s _ k => h k⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ m, finsuppListDef σ s.1 = d := by
    by_contra k
    refine hd ((c d).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => k ⟨s, hs, e⟩
  exact h s hs hd

end aux_sym_9224
