import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AuxNs2186.AuxNs6571.Y
open MvPolynomial Set AuxNs5378
open Function (update update_eq_self Injective comp_update)
open AuxNs (aux_sym_7787)
open Fintype (card)
open scoped Classical
variable {K σ τ : Type} [Field K] [Algebra aux_sym_7787 K] {g : ℕ}

theorem aux_lem_13535 {z z' : σ → K} (h : aux_sym_10453 g z z') (o : 1 ≤ g) {f : τ → σ} (i : f.Injective) : aux_sym_10453 g (z ∘ f) (z' ∘ f) := fun P p => by
  simpa only [aeval_rename] using h _ (p.aux_sym_9758 o i)
theorem aux_mem_lem_320 {S : Set (τ → K)} (h : aux_sym_7622 g S) (o : 1 ≤ g) {f : τ → σ} (i : f.Injective) : aux_sym_7622 g {z : σ → K | z ∘ f ∈ S} :=
  fun _ _ s m => h _ _ (aux_lem_13535 s o i) m
theorem aux_lem_14236 {S : Set (σ → K)} (h : aux_sym_7622 g S) : aux_sym_7622 g Sᶜ := fun _ _ s m n => m (h _ _ s.symm n)
def aux_sym_2504 (g : ℕ) (z : σ → K) (l : σ) : Prop := ∀ P, AuxNs30 g P → aeval z P = 0 → ∀ z' : σ → K, (∀ i ≠ l, z' i = z i) → aeval z' P = 0

theorem aux_decl_388 (z : σ → K) (l : σ) (P : MvPolynomial σ aux_sym_7787) (h : aeval z P ≠ 0) : {a | aeval (update z l a) P = 0}.Finite := by
  have e : ∀ a, Polynomial.eval a (aeval (update (fun i => Polynomial.C (z i)) l Polynomial.X) P) = aeval (update z l a) P := fun a => by
    have := comp_aeval_apply (update (fun i => Polynomial.C (z i)) l Polynomial.X) ((Polynomial.aeval a : Polynomial K →ₐ[K] K).restrictScalars aux_sym_7787) P
    refine Eq.trans (by simp) (this.trans (congrArg (fun w => aeval w P) (_root_.funext fun i => ?_)))
    by_cases q : i = l
    · simp [q]
    · simp [q]
  refine (Polynomial.finite_setOfPred_isRoot (p := aeval (update (fun i => Polynomial.C (z i)) l Polynomial.X) P) fun n => h ?_).subset fun a m => (e a).trans m
  rw [← update_eq_self l z, ← e, n, Polynomial.eval_zero]

theorem aux_sym_2504.fin {z : σ → K} {l : σ} (h : aux_sym_2504 g z l) (f : {P : MvPolynomial σ aux_sym_7787 | AuxNs30 g P}.Finite) :
    ∃ E : Set K, E.Finite ∧ ∀ z' : σ → K, (∀ i ≠ l, z' i = z i) → z' l ∉ E → aux_sym_10453 g z z' :=
  ⟨_, (f.subset fun P (m : P ∈ {P | AuxNs30 g P ∧ aeval z P ≠ 0}) => m.1).biUnion fun P m => aux_decl_388 z l P m.2, fun z' a q P p =>
    ⟨fun e => h P p e z' a, fun e => by_contra fun r => q (mem_biUnion (show P ∈ {P | AuxNs30 g P ∧ aeval z P ≠ 0} from ⟨p, r⟩)
      ((congrArg (fun w => aeval w P) (Function.eq_update_iff.2 ⟨rfl, a⟩)).symm.trans e))⟩⟩
theorem aux_lem_29336 (h : 2 ≤ g) (i j : σ) : aux_sym_7622 g {z : σ → K | z i = z j} := fun z z' s m => by
  have : AuxNs30 g (X i - X j : MvPolynomial σ aux_sym_7787) := ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => by
    simp only [coeff_sub, X, coeff_monomial]
    split_ifs
    exacts [by simpa using aux_lem_28408 (by omega), by simpa using aux_lem_22122 h, by simpa using aux_lem_14828 (q := -1) h, by simpa using aux_lem_28408 (by omega)]⟩
  simpa [sub_eq_zero] using (s _ this).1 (by simpa [sub_eq_zero] using m)

theorem aux_sym_369 [Finite σ] (A : Set (σ → K)) : {p ∈ A | ∃ f : MvPolynomial σ K, eval p f ≠ 0 ∧ {x ∈ A | eval x f ≠ 0}.Finite}.Finite := by
  let J : Ideal (MvPolynomial σ K) :=
    { carrier := {f | {x ∈ A | eval x f ≠ 0}.Finite}
      zero_mem' := by simp
      add_mem' := fun {a b} p q => (p.union q).subset fun x m => by_contra fun n => m.2 (by
        rw [map_add, not_not.1 fun r => n (.inl ⟨m.1, r⟩), not_not.1 fun r => n (.inr ⟨m.1, r⟩), add_zero])
      smul_mem' := fun c f p => p.subset fun x m => ⟨m.1, fun r => m.2 (by rw [smul_eq_mul, map_mul, r, mul_zero])⟩ }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  refine (s.finite_toSet.biUnion fun f m => (hs.le (Submodule.subset_span m) : f ∈ J)).subset fun p ⟨a, f, n, m⟩ => by_contra fun q => n ?_
  have : J ≤ RingHom.ker (eval p) := hs.ge.trans (Submodule.span_le.2 fun f m => by_contra fun r => q (mem_biUnion m ⟨a, r⟩))
  exact this m

theorem aux_decl_321 [Finite σ] (A : Set (σ → K)) {B : ℕ} (h1 : (vanishingIdeal K A).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal K A).minimalPrimes, AuxNs547 B q)
    {q} (hq : q ∈ (vanishingIdeal K A).minimalPrimes) : ∃ f : MvPolynomial σ K, f.totalDegree ≤ B * B ∧ (∃ p ∈ A, eval p f ≠ 0) ∧
      ∀ p ∈ A, eval p f ≠ 0 → q ≤ RingHom.ker (eval p) := by
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal K A)
  have pr : q.IsPrime := hq.1.1
  have : ∀ r ∈ (vanishingIdeal K A).minimalPrimes, ∃ f ∉ q, f.totalDegree ≤ B ∧ (r ≠ q → f ∈ r) := fun r m => by
    by_cases e : r = q
    · exact ⟨1, (Ideal.ne_top_iff_one q).1 pr.ne_top, by simp, fun n => (n e).elim⟩
    by_contra! n
    have le : r ≤ q := (le_of_eq (h2 r m)).trans (Ideal.span_le.2 fun f p => by_contra fun z => (n f z p.2).2 p.1)
    exact e (le.antisymm (hq.2 m.1 le))
  choose! f f1 f2 aux_sym_2616 using this
  refine ⟨∏ r ∈ fin.toFinset, f r, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun r m => f2 r (fin.mem_toFinset.1 m)).trans
    (Nat.mul_le_mul_right B ((ncard_eq_toFinset_card _ fin).ge.trans h1))), by_contra fun n => ?_, fun p m n => ?_⟩
  · have : ∏ r ∈ fin.toFinset, f r ∈ q := hq.1.2 (mem_vanishingIdeal_iff.2 fun p m => by_contra fun z => n ⟨p, m, z⟩)
    obtain ⟨r, m, z⟩ := Ideal.IsPrime.prod_mem_iff.1 this
    exact f1 r (fin.mem_toFinset.1 m) z
  · have := RingHom.ker_isPrime (eval p : MvPolynomial σ K →+* K)
    obtain ⟨r, a, b⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal K A) (J := RingHom.ker (eval p)) fun P z => mem_vanishingIdeal_iff.1 z p m
    refine by_contra fun z => n ?_
    rw [map_prod]
    exact Finset.prod_eq_zero (fin.mem_toFinset.2 a) (b (aux_sym_2616 r a fun e => z (e ▸ b)))

variable [Fintype σ] [Fintype τ]
theorem aux_decl_4 {D : ℕ} {A : MvPolynomial σ K} (h : A.totalDegree ≤ D) : ∃ c : (σ → Fin (D + 1)) → K, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  let e : (σ → Fin (D + 1)) → σ →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

theorem aux_sym_7090 {N : ℕ} (f : {P : MvPolynomial (σ ⊕ τ) aux_sym_7787 | AuxNs30 g P}.encard ≤ N) (x : σ → K) : ∃ b : τ → ℕ, (∀ l, b l ≤ N * g) ∧
    ∀ l, aux_sym_2504 g (Sum.elim x fun l => (b l : K)) (.inr l) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  have fin := finite_of_encard_le_coe f
  let R : MvPolynomial (σ ⊕ τ) aux_sym_7787 → MvPolynomial τ K := aeval (Sum.elim (fun i => C (x i)) X)
  have ev : ∀ P y, eval y (R P) = aeval (Sum.elim x y) P := fun P y => by
    have := comp_aeval_apply (Sum.elim (fun i => C (x i)) X) ((aeval y : MvPolynomial τ K →ₐ[K] K).restrictScalars aux_sym_7787) P
    exact this.trans (congrArg (fun w => aeval w P) (_root_.funext (by rintro (i | i) <;> simp)))
  have dg : ∀ P, (R P).totalDegree ≤ P.totalDegree := fun P => by
    simp only [R]
    rw [aeval_def, eval₂_eq']
    refine totalDegree_finsetSum_le fun m h => (totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (?_ : _ ≤ m i)) ?_)
    · rcases i with i | i <;> simp
    · exact le_trans (by rw [Finsupp.sum_fintype _ _ fun _ => rfl]) (le_totalDegree h)
  let s := fin.toFinset.filter fun P => R P ≠ 0
  have n : ∏ P ∈ s, R P ≠ 0 := Finset.prod_ne_zero_iff.2 fun P m => (Finset.mem_filter.1 m).2
  have d : (∏ P ∈ s, R P).totalDegree ≤ N * g := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun P m =>
      (dg P).trans (fin.mem_toFinset.1 (Finset.mem_filter.1 m).1).1).trans (Nat.mul_le_mul_right g ((Finset.card_filter_le _ _).trans ?_)))
    rwa [fin.encard_eq_coe_toFinset_card, Nat.cast_le] at f
  obtain ⟨y, aux_sym_2778, y2⟩ : ∃ y : τ → K, (∀ l, y l ∈ (Finset.range (N * g + 1)).image (Nat.cast : ℕ → K)) ∧ eval y (∏ P ∈ s, R P) ≠ 0 := by
    by_contra! z
    refine n (eq_zero_of_eval_zero_at_prod_finset _ _ (fun l => ?_) z)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ l).trans d)
  choose b aux_sym_8407 aux_sym_6691 using fun l => Finset.mem_image.1 (aux_sym_2778 l)
  refine ⟨b, fun l => Nat.lt_succ_iff.1 (Finset.mem_range.1 (aux_sym_8407 l)), fun l P p e z' a => ?_⟩
  rw [_root_.funext aux_sym_6691] at e
  have : R P = 0 := by_contra fun z => y2 (by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 p, z⟩) ((ev P y).trans e))
  rw [show z' = Sum.elim x (z' ∘ .inr) from _root_.funext (by rintro (i | i); exacts [a _ Sum.inl_ne_inr, rfl]), ← ev, this, map_zero]

variable [IsAlgClosed K]
theorem mem_of_card_lem_12 (aux_sym_3597 : aux_sym_1728) (c : card σ + card τ ≤ g) {S : Set (σ ⊕ τ → K)} (h : aux_sym_7622 g S) : aux_sym_7622 (U 9 g) {z | ∃ w, Sum.elim z w ∈ S} :=
  fun z z' s ⟨w, m⟩ => ((aux_sym_3597 K σ τ g c inferInstance).1 K z z' w s).imp fun _ r => h _ _ r m
theorem of_card_lem_7 (aux_sym_3597 : aux_sym_1728) (c : card σ + 1 ≤ g) (l : σ) : aux_sym_7622 (U 9 g) {z : σ → K | aux_sym_2504 g z l} := fun z z' s m P p e w a' => by
  obtain ⟨a, r⟩ := (aux_sym_3597 K σ Unit g c inferInstance).1 K z' z (fun _ => w l) s.symm
  have i : Injective (update (Sum.inl : σ → σ ⊕ Unit) l (.inr ())) := fun i j q => by
    by_cases u : i = l <;> by_cases v : j = l <;> simp_all
  have := aux_lem_13535 r (by omega) i P p
  rw [comp_update, comp_update] at this
  exact (congrArg (fun w => aeval w P) (Function.eq_update_iff.2 ⟨rfl, a'⟩)).trans
    (this.2 (m P p ((s P (p.mono (aux_le_lem_2112 9 g))).2 e) _ fun i n => Function.update_of_ne n _ _))
theorem aux_sym_4293 (aux_sym_5331 : auxDef_4762) (c : card σ ≤ g) : {P : MvPolynomial σ aux_sym_7787 | AuxNs30 g P}.encard ≤ U 1 g := (aux_sym_5331 aux_sym_7787 σ Empty g (by simpa using c)).2.2.2.1

theorem aux_sym_216 (aux_sym_5331 : auxDef_4762) (aux_sym_3597 : aux_sym_1728) (c : card σ + card τ + card τ + 2 ≤ g) {S : Set (σ ⊕ τ → K)} (h : aux_sym_7622 g S) : ∃ G : Finset τ → Set ((σ ⊕ τ) ⊕ τ → K), (∀ I, aux_sym_7622 (U 18 g) (G I)) ∧
    (∀ I y b p, Sum.elim (Sum.elim y b) p ∈ G I → (Sum.elim y p ∈ S ∧ ∀ l ∈ I, p l = b l) ∧ {p | Sum.elim y p ∈ S ∧ ∀ l ∈ I, p l = b l}.Finite) ∧
    ∀ y, (∃ p, Sum.elim y p ∈ S) → ∃ (I : Finset τ) (b : τ → ℕ) (p : τ → K), (∀ l, b l ≤ U 10 g * U 9 g) ∧ Sum.elim (Sum.elim y fun l => (b l : K)) p ∈ G I := by
  let T : Finset τ → Set ((σ ⊕ τ) ⊕ τ → K) := fun I => {z | z ∘ Sum.map .inl id ∈ S ∧ ∀ l ∈ I, z (.inr l) = z (.inl (.inr l))}
  have t : ∀ I y b p, Sum.elim (Sum.elim y b) p ∈ T I ↔ Sum.elim y p ∈ S ∧ ∀ l ∈ I, p l = b l := fun I y b p =>
    and_congr_left' (by rw [Sum.elim_comp_map]; rfl)
  have d : ∀ I, aux_sym_7622 (U 9 g) {x | ∃ p, Sum.elim x p ∈ T I} ∧ aux_sym_7622 g (T I) := fun I =>
    have : aux_sym_7622 g (T I) := fun z z' s m => ⟨aux_mem_lem_320 h (by omega) (Sum.inl_injective.sumMap Function.injective_id) z z' s m.1,
      fun l q => aux_lem_29336 (by omega) _ _ z z' s (m.2 l q)⟩
    ⟨mem_of_card_lem_12 aux_sym_3597 (by rw [Fintype.card_sum]; omega) this, this⟩
  have u := aux_le_lem_2112 9 g
  have u' : U 9 (U 9 g) ≤ U 18 g := aux_sym_604 le_rfl
  have u'' := aux_le_lem_2112 9 (U 9 g)
  have f := aux_sym_4293 (σ := σ ⊕ τ) (g := U 9 g) aux_sym_5331 (by rw [Fintype.card_sum]; omega)
  refine ⟨fun I => {z ∈ T I | (∀ l, aux_sym_2504 (U 9 g) (z ∘ .inl) (.inr l)) ∧ ∀ l ∉ I, ¬ ∃ p, Sum.elim (z ∘ .inl) p ∈ T (insert l I)}, fun I z z' s m => ?_,
    fun I y b p m => ⟨(t I y b p).1 m.1, ?_⟩, fun y n => ?_⟩
  · have s' := aux_lem_13535 s (by omega) Sum.inl_injective
    exact ⟨(d I).2 z z' (s.aux_sym_19 (by omega)) m.1, fun l => of_card_lem_7 aux_sym_3597 (by rw [Fintype.card_sum]; omega) _ _ _ (s'.aux_sym_19 u') (m.2.1 l),
      fun l q => aux_lem_14236 (d _).1 _ _ (s'.aux_sym_19 (by omega)) (m.2.2 l q)⟩
  · choose E e1 e2 using fun l => (m.2.1 l).fin (finite_of_encard_le_coe f)
    refine (Finite.pi' fun l => (e1 l).insert (b l)).subset fun p' q l => by_contra fun n => ?_
    have o : l ∉ I := fun o => n (.inl (q.2 l o))
    refine m.2.2 l o ((d _).1 _ _ (e2 l (Sum.elim y (update b l (p' l))) ?_ (by simpa using fun r => n (.inr r))).symm ⟨p', (t _ _ _ _).2 ⟨q.1, fun i r => ?_⟩⟩)
    · rintro (i | i) r
      exacts [rfl, Function.update_of_ne (fun w => r (congrArg _ w)) _ _]
    · rcases Finset.mem_insert.1 r with rfl | r
      · rw [Function.update_self]
      · rw [Function.update_of_ne (fun w => o (by rwa [← w])), q.2 i r]
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7090 f y
    obtain ⟨I, -, m⟩ := Finite.exists_le_maximal (p := fun I => ∃ p, Sum.elim (Sum.elim y fun l => (b l : K)) p ∈ T I) (a := ∅)
      (n.imp fun p q => (t _ _ _ _).2 ⟨q, by simp⟩)
    obtain ⟨p, q⟩ := m.1
    exact ⟨I, b, p, fun l => (aux_sym_8407 l).trans (by rw [aux_eq_lem_10980]), q, aux_sym_6691, fun l o r => o (m.2 r (Finset.subset_insert l I) (Finset.mem_insert_self l I))⟩

def aux_sym_6713 (s : ℕ) : ℕ := U 1 (2 * (U 9 s * U 9 s + 1) ^ s + s * (U 9 s * U 9 s) + 2 * s + 2)
def aux_decl_137 (s : ℕ) : ℕ := U 1 (U 27 (aux_sym_6713 s) + U 10 (aux_sym_6713 s) * U 9 (aux_sym_6713 s) + 1)

theorem aux_decl_21 (aux_sym_5331 : auxDef_4762) (aux_sym_3597 : aux_sym_1728) (h_step_15251 : submoduleIdealAlgHomDef_2) [Uncountable K] {s : ℕ} (S : Set (σ ⊕ τ → K)) (κ : σ → K) (c : card σ + card τ ≤ s) (h : aux_sym_7622 s S)
    {q} (hq : q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes) : ∃ p, Sum.elim κ p ∈ S ∧ q ≤ aux_sym_10583.aux_sym_407 K p ∧ ∀ l,
      ∃ P : MvPolynomial (Option σ) aux_sym_7787, AuxNs30 (aux_decl_137 s) P ∧ aeval (·.elim (p l) κ) P = 0 ∧ ∃ a' : K, aeval (·.elim a' κ) P ≠ 0 := by
  have i := (h_step_15251 K τ σ s (by omega) inferInstance).1 S κ inferInstance h
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := aux_decl_321 _ i.1 (fun q m => (i.2 q (.inr m)).1) hq
  obtain ⟨c₀, hc⟩ := aux_decl_4 f1
  unfold aux_decl_137 aux_sym_6713
  generalize U 9 s * U 9 s = D at c₀ hc ⊢
  have k : card (τ → Fin (D + 1)) ≤ (D + 1) ^ s := by simpa using Nat.pow_le_pow_right D.succ_pos (show card τ ≤ s by omega)
  have k' := Nat.mul_le_mul_right D (show card τ ≤ s by omega)
  have aux_sym_6886 := ((aux_sym_5331 K ((σ ⊕ (τ → Fin (D + 1))) ⊕ τ) (τ → Fin (D + 1)) (2 * (D + 1) ^ s + s * D + 2 * s + 2) (by simp only [Fintype.card_sum]; omega)).2.1
    (fun w => monomial (Finsupp.single (.inl (.inr w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1) fun w => aux_lem_8133 (by omega) (aux_lem_22122 (by omega)) (by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (w j : ℕ)) D fun j _ => (w j).is_le
      simp only [map_add, map_sum, Finsupp.degree_single]
      rw [smul_eq_mul, Finset.card_univ] at this
      omega)).1
  have u := aux_le_lem_2112 1 (2 * (D + 1) ^ s + s * D + 2 * s + 2)
  generalize U 1 (2 * (D + 1) ^ s + s * D + 2 * s + 2) = g at aux_sym_6886 u ⊢
  obtain ⟨G, aux_sym_10825, G2, aux_sym_8878⟩ := aux_sym_216 (K := K) (σ := σ ⊕ (τ → Fin (D + 1))) (τ := τ) (g := g) aux_sym_5331 aux_sym_3597 (by rw [Fintype.card_sum]; omega)
    (S := {z | z ∘ Sum.map .inl id ∈ S ∧ ∑ w, z (.inl (.inr w)) * ∏ j, z (.inr j) ^ (w j : ℕ) ≠ 0}) fun z z' r m =>
      ⟨aux_mem_lem_320 (h.mono (by omega)) (by omega) (Sum.inl_injective.sumMap Function.injective_id) z z' r m.1, fun n => m.2 (by
        have := r _ aux_sym_6886
        simp only [monomial_single_add, monomial_sum_one, ← X_pow_eq_monomial, map_sum, map_mul, map_prod, map_pow, aeval_X, pow_one] at this
        exact this.2 n)⟩
  simp only [mem_ofPred_eq, Sum.elim_comp_map, Function.comp_id, Sum.elim_inl, Sum.elim_inr] at G2 aux_sym_8878
  obtain ⟨I, b, p, aux_sym_8407, m⟩ := aux_sym_8878 (Sum.elim κ c₀) (f2.imp fun p r => ⟨r.1, (hc p).symm.trans_ne r.2⟩)
  have a := (G2 _ _ _ _ m).1.1
  refine ⟨p, a.1, aux_sym_2616 p a.1 ((hc p).trans_ne a.2), fun l => ?_⟩
  have u1 := aux_le_lem_2112 18 g
  have aux_sym_8753 := aux_le_lem_2112 27 g
  have aux_sym_10939 : U 9 (U 18 g) ≤ U 27 g := aux_sym_604 le_rfl
  let e : ((σ ⊕ (τ → Fin (D + 1))) ⊕ τ) ⊕ τ → Option (σ ⊕ τ) ⊕ (τ → Fin (D + 1)) ⊕ τ :=
    Sum.elim (Sum.elim (Sum.elim (fun i => .inl (some (.inl i))) fun w => .inr (.inl w)) fun j => .inl (some (.inr j))) fun j => .inr (.inr j)
  have aux_sym_1143 : Injective e := by rintro (((i | i) | i) | i) (((j | j) | j) | j) <;> simp [e]
  have aux_sym_2758 : ∀ (a : K) (w : (τ → Fin (D + 1)) ⊕ τ → K), Sum.elim (fun o : Option (σ ⊕ τ) => o.elim a (Sum.elim κ fun l => (b l : K))) w ∘ e =
      Sum.elim (Sum.elim (Sum.elim κ (w ∘ .inl)) fun l => (b l : K)) (w ∘ .inr) := fun a w => _root_.funext (by rintro (((i | i) | i) | i) <;> rfl)
  have W := mem_of_card_lem_12 (K := K) (g := U 18 g) aux_sym_3597 (by simp only [Fintype.card_sum, Fintype.card_option]; omega)
    (S := {z | z ∘ e ∈ G I ∧ z (.inl none) = z (.inr (.inr l))}) fun z z' r m => ⟨aux_mem_lem_320 (aux_sym_10825 I) (by omega) aux_sym_1143 z z' r m.1, aux_lem_29336 (by omega) _ _ z z' r m.2⟩
  have aux_sym_1319 : ¬ aux_sym_2504 (U 27 g) (fun o : Option (σ ⊕ τ) => o.elim (p l) (Sum.elim κ fun l => (b l : K))) none := fun n => by
    obtain ⟨E, e1, e2⟩ := n.fin (finite_of_encard_le_coe (aux_sym_4293 aux_sym_5331 (by simp only [Fintype.card_sum, Fintype.card_option]; omega)))
    refine infinite_univ ((e1.union ((aux_sym_369 {p | Sum.elim κ p ∈ S ∧ ∀ l ∈ I, p l = b l}).image (· l))).subset fun a _ => or_iff_not_imp_left.2 fun o => ?_)
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := W _ _ ((e2 (·.elim a (Sum.elim κ fun l => (b l : K))) (by rintro (_ | i) r; exacts [(r rfl).elim, rfl]) o).aux_sym_19 aux_sym_10939)
      ⟨Sum.elim c₀ p, (aux_sym_2758 _ _).symm ▸ m, rfl⟩
    obtain ⟨r1, r2⟩ := G2 _ _ _ _ (aux_sym_2758 _ _ ▸ aux_sym_3055)
    exact ⟨w ∘ .inr, ⟨⟨r1.1.1, r1.2⟩, ∑ v, C (w (.inl v)) * ∏ j, X j ^ (v j : ℕ), by simpa using r1.1.2,
      r2.subset fun x y => ⟨⟨y.1.1, by simpa using y.2⟩, y.1.2⟩⟩, aux_sym_2416.symm⟩
  simp only [aux_sym_2504, not_forall] at aux_sym_1319
  obtain ⟨P, aux_sym_918, aux_sym_3199, z, aux_sym_7014, aux_sym_619⟩ := aux_sym_1319
  let φ : Option (σ ⊕ τ) → MvPolynomial (Option σ) aux_sym_7787 := (·.elim (X none) (Sum.elim (fun i => X (some i)) fun j => C (b j : aux_sym_7787)))
  have ev : ∀ a : K, aeval (·.elim a κ) (bind₁ φ P) = aeval (·.elim a (Sum.elim κ fun l => (b l : K))) P := fun a => by
    rw [aeval_bind₁]
    exact congrArg (fun w => aeval w P) (_root_.funext (by rintro (_ | i | i) <;> simp [φ]))
  refine ⟨bind₁ φ P, ((aux_sym_5331 K (Option (σ ⊕ τ)) (Option σ) _ (by simp only [Fintype.card_sum, Fintype.card_option]; omega)).1 P (aux_sym_918.mono (by omega))).2.2.1 φ ?_,
    (ev _).trans aux_sym_3199, z none, (ev _).trans_ne fun r => aux_sym_619 ((congrArg (fun w => aeval w P) (_root_.funext ?_)).trans r)⟩
  · rintro (_ | i | i)
    exacts [aux_sym_10128 (by omega) _, aux_sym_10128 (by omega) _, mvpoly_lem_295 (by omega) (by simpa using aux_lem_14828 (q := b i) (by have := aux_sym_8407 i; omega))]
  · rintro (_ | i)
    exacts [rfl, aux_sym_7014 _ (Option.some_ne_none i)]
end AuxNs2186.AuxNs6571.Y
