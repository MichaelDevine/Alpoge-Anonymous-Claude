import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs2186.AuxNs5619.Y
open MvPolynomial Set AuxNs5378
open aux_sym_10583 (aux_sym_407)
open AuxNs (aux_sym_7787)
open Fintype (card)
open scoped Classical

section poly
variable {K L ν δ : Type} [Field K] [Field L] {M : Finset (ν →₀ ℕ)}

def aux_sym_68 {A : Type} [CommRing A] (e : M → A) : MvPolynomial ν A := ∑ m : M, monomial m.1 (e m)

theorem coeff_eq_of_mvpoly_lem_34 {A : MvPolynomial ν K} (h : A.support ⊆ M) : aux_sym_68 (fun m : M => A.coeff m.1) = A := by
  rw [aux_sym_68, Finset.sum_coe_sort M (fun m => monomial m (A.coeff m))]
  conv_rhs => rw [A.as_sum]
  exact (Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm, map_zero]).symm

theorem eq_of_ring_hom_lem_246 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (e : M → A) : map f (aux_sym_68 e) = aux_sym_68 (f ∘ e) := by
  simp [aux_sym_68, map_monomial]

theorem alg_hom_aeval_eq_lem_4 [Algebra K L] (ξ : ν → L) (e : M → K) : aeval ξ (aux_sym_68 e) = eval ξ (aux_sym_68 (algebraMap K L ∘ e)) := by
  rw [← eq_of_ring_hom_lem_246, eval_map, aeval_def]

theorem aux_le_lem_7433 {A : Type} [CommRing A] (e : M → A) {i : ν} {D : ℕ} (h : ∀ m ∈ M, m i ≤ D) : (aux_sym_68 e).degreeOf i ≤ D :=
  degreeOf_le_iff.2 fun m hm => by
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 (support_sum hm)
    rw [Finset.mem_singleton.1 (support_monomial_subset hq)]
    exact h _ q.2

theorem mvpoly_alg_hom_eq_lem_37 [Algebra K L] (e : M → L) : map (aeval e : MvPolynomial M K →ₐ[K] L).toRingHom (aux_sym_68 X) = aux_sym_68 e :=
  (eq_of_ring_hom_lem_246 _ _).trans (congrArg aux_sym_68 (_root_.funext fun m => aeval_X e m))

theorem aux_lem_29514 {E : Type} [Field E] [Algebra K E] [Algebra K L] (φ : E →ₐ[K] L) (ζ : ν → E) : aux_sym_407 K (φ ∘ ζ) = aux_sym_407 K ζ :=
  Ideal.ext fun P => by
    rw [aux_sym_407, aux_sym_407, RingHom.mem_ker, RingHom.mem_ker, show aeval (φ ∘ ζ) P = φ (aeval ζ P) from (comp_aeval_apply ζ φ P).symm,
      map_eq_zero]

theorem aux_lem_451 [Fintype ν] {B : ℕ} (h : ∀ m ∈ M, m.degree ≤ B) : card M ≤ (B + 1) ^ card ν := by
  have := Fintype.card_le_of_injective (fun (m : M) (i : ν) =>
    (⟨m.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i m.1).trans (h _ m.2))⟩ : Fin (B + 1))) fun m m' e =>
      Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))
  simpa using this

theorem box {Q : Type} [Fintype Q] {B : ℕ} (f : Q → MvPolynomial ν K) (h : ∀ q, (f q).totalDegree ≤ B) :
    ∃ (M : Finset (ν →₀ ℕ)) (e : Q → M → K), (∀ m ∈ M, m.degree ≤ B ∧ ∃ q, m ∈ (f q).support) ∧ ∀ q, aux_sym_68 (e q) = f q :=
  ⟨Finset.univ.biUnion fun q => (f q).support, fun q m => (f q).coeff m.1, fun m hm => by
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hm
    exact ⟨(le_totalDegree hq).trans (h q), q, hq⟩,
    fun q => coeff_eq_of_mvpoly_lem_34 (Finset.subset_biUnion_of_mem (fun q => (f q).support) (Finset.mem_univ q))⟩

theorem aux_sym_713 (a : δ → MvPolynomial ν K) (b : MvPolynomial ν K) (P : MvPolynomial δ K) : ∃ (n : ℕ) (Q : MvPolynomial ν K),
    ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), aeval ξ b ≠ 0 →
      aeval ξ Q = aeval ξ b ^ n * aeval (fun o => aeval ξ (a o) / aeval ξ b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ _ ξ _ => by simp⟩
  | add P P' h h' =>
    obtain ⟨n, Q, h⟩ := h
    obtain ⟨n', Q', h'⟩ := h'
    refine ⟨n + n', Q * b ^ n' + Q' * b ^ n, fun L _ _ ξ h0 => ?_⟩
    simp only [map_add, map_mul, map_pow, h L ξ h0, h' L ξ h0]
    ring
  | mul_X P o h =>
    obtain ⟨n, Q, h⟩ := h
    refine ⟨n + 1, Q * a o, fun L _ _ ξ h0 => ?_⟩
    simp only [map_mul, h L ξ h0, aeval_X]
    rw [pow_succ]
    field_simp

theorem aux_sym_138 [Algebra K L] {X : Set (ν → K)} {ξ : ν → L} (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0)
    (a : δ → MvPolynomial ν K) {b : MvPolynomial ν K} (aux_sym_3389 : aeval ξ b ≠ 0) (P : MvPolynomial δ K) :
    aeval (fun o => aeval ξ (a o) / aeval ξ b) P = 0 ↔
      ∀ x ∈ X, eval x b ≠ 0 → eval (fun o => eval x (a o) / eval x b) P = 0 := by
  obtain ⟨n, Q, h⟩ := aux_sym_713 a b P
  have h1 := hξ (b * Q)
  rw [map_mul, h L ξ aux_sym_3389, mul_eq_zero_iff_left aux_sym_3389, mul_eq_zero_iff_left (pow_ne_zero n aux_sym_3389)] at h1
  refine h1.trans (forall₂_congr fun x _ => ?_)
  have h2 := h K x
  simp only [aeval_eq_eval] at h2
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact forall_congr' fun h0 => by rw [h2 h0, mul_eq_zero_iff_left (pow_ne_zero n h0)]

theorem aux_decl_187 (p : Ideal (MvPolynomial ν K)) [p.IsPrime] : ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (ζ : ν → E),
    aux_sym_407 K ζ = p ∧ (Countable K → Countable ν → Countable E) ∧ ∀ (F : Type) [Field F] [Algebra K F] (x : ν → F), aux_sym_407 K x = p →
      ∃ φ : E →+* F, ∀ P : MvPolynomial ν K, φ (aeval ζ P) = aeval x P := by
  have e : ∀ P : MvPolynomial ν K, aeval (fun i => algebraMap (MvPolynomial ν K ⧸ p) (FractionRing (MvPolynomial ν K ⧸ p))
      (Ideal.Quotient.mk p (X i))) P = algebraMap (MvPolynomial ν K ⧸ p) _ (Ideal.Quotient.mk p P) := fun P =>
    DFunLike.congr_fun (algHom_ext (f := aeval _) (g := (IsScalarTower.toAlgHom K (MvPolynomial ν K ⧸ p)
      (FractionRing (MvPolynomial ν K ⧸ p))).comp (Ideal.Quotient.mkₐ K p)) fun i => aeval_X _ i) P
  refine ⟨FractionRing (MvPolynomial ν K ⧸ p), inferInstance, inferInstance,
    fun i => algebraMap (MvPolynomial ν K ⧸ p) _ (Ideal.Quotient.mk p (X i)), Ideal.ext fun P => ?_, fun _ _ => ?_,
    fun F _ _ x hx => ?_⟩
  rotate_left
  · have : Countable (MvPolynomial ν K) := Cardinal.mk_le_aleph0_iff.1
      (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have : Countable (MvPolynomial ν K ⧸ p) := Ideal.Quotient.mk_surjective.countable
    exact Cardinal.mk_le_aleph0_iff.1
      ((IsLocalization.cardinalMk_le (nonZeroDivisors (MvPolynomial ν K ⧸ p))).trans Cardinal.mk_le_aleph0)
  · have h1 : ∀ a ∈ p, (aeval x : MvPolynomial ν K →ₐ[K] F).toRingHom a = 0 := fun a ha => hx.ge ha
    exact ⟨IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal p h1 hx.le), fun P =>
      (congrArg _ (e P)).trans (IsFractionRing.lift_algebraMap _ _)⟩
  · rw [aux_sym_407, RingHom.mem_ker, e, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {τ : Type} [Algebra aux_sym_7787 K]

def ev (z : τ → K) (P : MvPolynomial (τ ⊕ δ) aux_sym_7787) : MvPolynomial δ K := aeval (Sum.elim (C ∘ z) X) P

theorem alg_hom_aeval_eq_of_mvpoly_lem_14 [Algebra K L] [Algebra aux_sym_7787 L] [IsScalarTower aux_sym_7787 K L] (z : τ → K) (w : δ → L) (P : MvPolynomial (τ ⊕ δ) aux_sym_7787) :
    aeval w (ev z P) = aeval (Sum.elim (algebraMap K L ∘ z) w) P :=
  DFunLike.congr_fun (algHom_ext (f := ((aeval w : MvPolynomial δ K →ₐ[K] L).restrictScalars aux_sym_7787).comp (aeval (Sum.elim (C ∘ z) X)))
    (g := aeval _) fun i => by cases i <;> simp) P

theorem aeval_eval_eq_of_mvpoly_lem_56 (z : τ → K) (u : δ → K) (P : MvPolynomial (τ ⊕ δ) aux_sym_7787) : eval u (ev z P) = aeval (Sum.elim z u) P :=
  alg_hom_aeval_eq_of_mvpoly_lem_14 z u P

theorem aux_lem_3395 (z : τ → K) (P : MvPolynomial (τ ⊕ δ) aux_sym_7787) : (ev z P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [ev, P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
  cases i <;> simp

def aux_decl_215 (i : M → τ) (j : ν → τ) : MvPolynomial τ aux_sym_7787 := ∑ m : M, monomial (Finsupp.single (i m) 1 + m.1.mapDomain j) 1

theorem aeval_eval_eq_lem_3 (z : τ → K) (i : M → τ) (j : ν → τ) : aeval z (aux_decl_215 i j) = eval (z ∘ j) (aux_sym_68 (z ∘ i)) := by
  rw [aux_decl_215, aux_sym_68, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [monomial_single_add, ← rename_monomial, map_mul, aeval_rename, aeval_monomial, eval_monomial]
  simp
end poly

section pass
variable (aux_sym_5331 : auxDef_4762) {K L σ ι ν : Type} [Field K] [Field L] [Algebra aux_sym_7787 K] [Algebra aux_sym_7787 L] [Fintype σ] {g : ℕ}
  {M : Finset (ν →₀ ℕ)} {z : σ → L} {z' : σ → K}
include aux_sym_5331

theorem of_card_lem_69 (c : card σ + card M + 2 ≤ g) (d : ∀ m ∈ M, m.degree < g) (i : M → σ) (j : ν → σ) : AuxNs30 (U 1 g) (aux_decl_215 i j) :=
  ((aux_sym_5331 aux_sym_7787 σ M g (by omega)).2.1 _ fun m => aux_lem_8133 (by omega) (aux_lem_22122 (by omega)) (by
    have h1 : (m.1.mapDomain j).degree = m.1.degree :=
      Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
    have := d _ m.2
    rw [map_add, Finsupp.degree_single, h1]
    omega)).1

theorem aux_sym_105 (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ aux_sym_7787} (p : AuxNs30 g P) (q : AuxNs30 g Q) :
    AuxNs30 (U 1 g) (P + Q) ∧ AuxNs30 (U 1 g) (P * Q) := by
  simpa using (aux_sym_5331 aux_sym_7787 σ (Fin 2) g (by simpa using c)).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)

variable (h : aux_sym_10453 (U 3 g) z z')
include h

theorem aux_sym_6521 [Fintype ι] [Fintype ν] (c : card ι + card ν + card σ ≤ g) (i : ι → σ) (j : ν → σ) {A : MvPolynomial (ι ⊕ ν) aux_sym_7787}
    (a : AuxNs30 g A) : aeval (Sum.elim (z ∘ i) (z ∘ j)) A = 0 ↔ aeval (Sum.elim (z' ∘ i) (z' ∘ j)) A = 0 := by
  have := h _ ((((aux_sym_5331 aux_sym_7787 (ι ⊕ ν) σ g (by simpa using c)).1 A a).2.2.2.2.1 (Sum.elim i j)).mono aux_sym_2393)
  rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim] at this

variable (c : card σ + card M + 2 ≤ g) (d : ∀ m ∈ M, m.degree < g)
include c d

theorem aux_sym_8983 (i : M → σ) (j : ν → σ) : eval (z ∘ j) (aux_sym_68 (z ∘ i)) = 0 ↔ eval (z' ∘ j) (aux_sym_68 (z' ∘ i)) = 0 := by
  have := h _ ((of_card_lem_69 aux_sym_5331 c d i j).mono aux_sym_2393)
  rwa [aeval_eval_eq_lem_3, aeval_eval_eq_lem_3] at this

theorem aux_sym_7674 (i i' : M → σ) (j : ν → σ) (l : σ) (e : eval (z ∘ j) (aux_sym_68 (z ∘ i)) * z l = eval (z ∘ j) (aux_sym_68 (z ∘ i'))) :
    eval (z' ∘ j) (aux_sym_68 (z' ∘ i)) * z' l = eval (z' ∘ j) (aux_sym_68 (z' ∘ i')) := by
  have g1 := aux_le_lem_2112 1 g
  have g2 := aux_le_lem_2112 1 (U 1 g)
  have p1 := (aux_sym_105 aux_sym_5331 (by omega) (of_card_lem_69 aux_sym_5331 c d i j) (aux_sym_10128 (by omega) l)).2
  have p2 := (aux_sym_105 aux_sym_5331 (by omega) (of_card_lem_69 aux_sym_5331 c d i' j) (mvpoly_lem_295 (by omega) (aux_lem_14828 (q := -1) (by simp; omega)))).2
  have := h _ ((aux_sym_105 aux_sym_5331 (by omega) p1 p2).1.mono (aux_sym_604 (aux_sym_604 le_rfl le_rfl)))
  simp only [map_add, map_mul, aeval_eval_eq_lem_3, aeval_X, map_intCast, Int.cast_neg, Int.cast_one, map_neg, map_one, mul_neg, mul_one,
    add_neg_eq_zero] at this
  exact this.1 e
end pass

section main
variable (aux_sym_5331 : auxDef_4762) (aux_sym_3597 : aux_sym_1728) {K L L' τ ι ν δ : Type} [Field K] [Field L] [Field L'] [Algebra aux_sym_7787 K] [IsAlgClosed K]
  [Algebra K L] [Algebra K L'] [Fintype τ] [Fintype ι] [Fintype ν] [Fintype δ] {g n : ℕ} {z z' : τ → K}
include aux_sym_3597

theorem aux_decl_613 (c : card τ + card δ ≤ g) (h : aux_sym_10453 (U 9 g) z z') {P : MvPolynomial (τ ⊕ δ) aux_sym_7787} (p : AuxNs30 g P) (e : ev z' P = 0) :
    ev z P = 0 := MvPolynomial.funext fun v => by
  obtain ⟨v', aux_sym_6589⟩ := (aux_sym_3597 K τ δ g c inferInstance).1 K z z' v h
  rw [map_zero, aeval_eval_eq_of_mvpoly_lem_56, aux_sym_6589 P p, ← aeval_eval_eq_of_mvpoly_lem_56, e, map_zero]

include aux_sym_5331
variable {T : Set (MvPolynomial (ι ⊕ ν) aux_sym_7787)} {X X' : Set (ν → K)} {ξ : ν → L} {aux_sym_444 : ν → L'}

theorem aux_sym_4779 (h_step_15251 : submoduleIdealAlgHomDef_2) [Uncountable K] {s : ℕ} {κ η : ι → K} (c : card ι + card ν ≤ s) (hT : ∀ A ∈ T, AuxNs30 s A)
    (hg : 9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) (h : aux_sym_10453 (U 9 (U 9 (U 3 g))) κ η)
    (hX : ∀ x, x ∈ X ↔ ∀ A ∈ T, aeval (Sum.elim κ x) A = 0) (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) :
    (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0} : Ideal (MvPolynomial ν K)).IsPrime := by
  obtain ⟨c1, c2⟩ := (h_step_15251 K ν ι s (by omega) inferInstance).1 {p | ∀ A ∈ T, aeval p A = 0} η inferInstance
    fun p p' e m A a => (e A (hT A a)).1 (m A a)
  simp only [mem_setOf_eq] at c1 c2
  generalize hI : (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0} : Ideal (MvPolynomial ν K)) = I at c1 c2
  have aux_sym_6346 : ∀ P, P ∈ I ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim η x) A = 0) → eval x P = 0 := fun P => by
    simp only [← hI, mem_vanishingIdeal_iff, aeval_eq_eval, mem_setOf_eq]
  by_contra aux_sym_10535
  have ex : ∀ q : I.minimalPrimes, ∃ f ∈ q.1, totalDegree f ≤ U 9 s ∧
      ∃ x, (∀ A ∈ T, aeval (Sum.elim η x) A = 0) ∧ eval x f ≠ 0 := fun q => by
    by_contra! n
    have l : q.1 ≤ I := (c2 q.1 (mem_insert_of_mem _ q.2)).1.le.trans (Ideal.span_le.2 fun f a => (aux_sym_6346 f).2 (n f a.1 a.2))
    exact aux_sym_10535 (le_antisymm l q.2.1.2 ▸ q.2.1.1)
  choose f f1 f2 x x1 aux_sym_9368 using ex
  have : Fintype I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at c1
  obtain ⟨M, e, d, he⟩ := box f f2
  have aux_sym_3979 : card M ≤ (U 9 s + 1) ^ s := (aux_lem_451 fun m hm => (d m hm).1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have aux_sym_5078 : card (I.minimalPrimes × (M ⊕ ν)) ≤ U 9 s * ((U 9 s + 1) ^ s + s) := by
    rw [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul c1 (by omega)
  have aux_sym_6713 := aux_le_lem_2112 9 s
  have g1 := aux_le_lem_2112 3 g
  have g2 := aux_le_lem_2112 9 (U 3 g)
  have d' : ∀ m ∈ M, m.degree < g := fun m hm => by have := (d m hm).1; omega
  obtain ⟨y, hy⟩ := (aux_sym_3597 K ι _ _ (by omega) inferInstance).1 K η κ
    (fun q : I.minimalPrimes × (M ⊕ ν) => Sum.elim (e q.1) (x q.1) q.2) h.symm
  have hy' := hy.aux_sym_19 g2
  have n0 : ∀ q, aeval ξ (aux_sym_68 fun m => y (q, .inl m)) ≠ 0 := fun q z0 => aux_sym_9368 q (by
    rw [← he]
    refine (aux_sym_8983 aux_sym_5331 hy' (by rw [Fintype.card_sum]; omega) d' (fun m => .inr (q, .inl m)) fun l => .inr (q, .inr l)).2 ?_
    exact (hξ _).1 z0 _ ((hX _).2 fun A a => (aux_sym_6521 aux_sym_5331 hy' (by rw [Fintype.card_sum]; omega) .inl (fun l => .inr (q, .inr l))
      ((hT A a).mono (by omega))).1 (x1 q A a)))
  obtain ⟨v, v1, v2⟩ : ∃ v ∈ X, eval v (∏ q, aux_sym_68 fun m => y (q, .inl m)) ≠ 0 := by
    by_contra! n
    have := (hξ _).2 n
    rw [map_prod] at this
    exact Finset.prod_ne_zero_iff.2 (fun q _ => n0 q) this
  obtain ⟨v', aux_sym_6589⟩ := (aux_sym_3597 K _ ν _ (by rw [Fintype.card_sum]; omega) inferInstance).1 K _ _ v hy.symm
  have r : ∏ q, f q ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 fun {q} m => Ideal.prod_mem q (Finset.mem_univ (⟨q, m⟩ : I.minimalPrimes)) (f1 ⟨q, m⟩)
  obtain ⟨k, r⟩ := r
  have r1 := (aux_sym_6346 _).1 r v' fun A a => (aux_sym_6521 aux_sym_5331 aux_sym_6589 (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (.inl ∘ .inl) .inr
    ((hT A a).mono (by omega))).1 ((hX v).1 v1 A a)
  rw [map_pow, map_prod] at r1
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 (pow_eq_zero_iff'.1 r1).1
  rw [← he] at hq
  rw [map_prod] at v2
  exact Finset.prod_ne_zero_iff.1 v2 q (Finset.mem_univ q) ((aux_sym_8983 aux_sym_5331 aux_sym_6589 (by rw [Fintype.card_sum, Fintype.card_sum]; omega) d'
    (fun m => .inl (.inr (q, .inl m))) .inr).2 hq)

theorem aux_sym_79 {M : Finset (ν →₀ ℕ)} {M' : Finset (Option δ →₀ ℕ)} (e : ι → τ) (i : Option (Option δ) → M → τ) (i' : M' → τ)
    (hT : ∀ A ∈ T, AuxNs30 g A) (d : ∀ m ∈ M, m.degree < g) (d' : ∀ m ∈ M', m.degree < g)
    (c : 3 * (card τ + card ι + card ν + card δ + card M + card M') + 9 ≤ g) (h : aux_sym_10453 (U 9 (U 9 (U 3 g))) z z')
    (hX : ∀ x, x ∈ X ↔ ∀ A ∈ T, aeval (Sum.elim (z ∘ e) x) A = 0) (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0)
    (hX' : ∀ x, x ∈ X' ↔ ∀ A ∈ T, aeval (Sum.elim (z' ∘ e) x) A = 0) (h_step_26704 : ∀ P, aeval aux_sym_444 P = 0 ↔ ∀ x ∈ X', eval x P = 0)
    (aux_sym_3389 : aeval ξ (aux_sym_68 (z ∘ i none)) ≠ 0)
    (ind : AlgebraicIndependent K fun o => aeval ξ (aux_sym_68 (z ∘ i (some (some o)))) / aeval ξ (aux_sym_68 (z ∘ i none)))
    (hR : aeval (fun o => aeval ξ (aux_sym_68 (z ∘ i (some o))) / aeval ξ (aux_sym_68 (z ∘ i none))) (aux_sym_68 (z ∘ i')) = 0) :
    (AlgebraicIndependent K fun o => aeval aux_sym_444 (aux_sym_68 (z' ∘ i (some (some o)))) / aeval aux_sym_444 (aux_sym_68 (z' ∘ i none))) ∧
      aeval (fun o => aeval aux_sym_444 (aux_sym_68 (z' ∘ i (some o))) / aeval aux_sym_444 (aux_sym_68 (z' ∘ i none))) (aux_sym_68 (z' ∘ i')) = 0 := by
  have g1 := aux_le_lem_2112 3 g
  have g2 := aux_le_lem_2112 9 (U 3 g)
  have h' := h.aux_sym_19 (aux_le_lem_2112 9 _)
  have aux_sym_8407 : aeval aux_sym_444 (aux_sym_68 (z' ∘ i none)) ≠ 0 := fun n => aux_sym_3389 ((hξ _).2 fun y hy => by
    obtain ⟨x, hx⟩ := (aux_sym_3597 K τ ν _ (by omega) inferInstance).1 K z z' y h'
    exact (aux_sym_8983 aux_sym_5331 hx (by rw [Fintype.card_sum]; omega) d (.inl ∘ i none) .inr).2 ((h_step_26704 _).1 n x ((hX' x).2 fun A a =>
      (aux_sym_6521 aux_sym_5331 hx (by rw [Fintype.card_sum]; omega) (.inl ∘ e) .inr (hT A a)).1 ((hX y).1 hy A a))))
  refine ⟨algebraicIndependent_iff.2 fun P' p0 => by_contra fun n => ?_, (aux_sym_138 h_step_26704 _ aux_sym_8407 _).2 fun x x1 aux_sym_9368 => ?_⟩
  · let _ : Algebra aux_sym_7787 L := ((algebraMap K L).comp (algebraMap aux_sym_7787 K)).toAlgebra
    have : IsScalarTower aux_sym_7787 K L := .of_algebraMap_eq fun _ => rfl
    have aux_sym_4494 : {P : MvPolynomial (τ ⊕ δ) aux_sym_7787 | AuxNs30 (U 9 (U 3 g)) P ∧ ev z' P ≠ 0}.Finite := (finite_of_encard_le_coe
      (aux_sym_5331 aux_sym_7787 (τ ⊕ δ) Empty (U 9 (U 3 g)) (by simp; omega)).2.2.2.1).subset fun P p => p.1
    obtain ⟨u, hu⟩ : ∃ u, eval u (P' * ∏ P ∈ aux_sym_4494.toFinset, ev z' P) ≠ 0 := by
      by_contra! m
      exact mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun P p => (aux_sym_4494.mem_toFinset.1 p).2)
        (MvPolynomial.funext fun u => by rw [m u, map_zero])
    rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hu
    obtain ⟨x, hx⟩ := (aux_sym_3597 K (τ ⊕ δ) ν (U 3 g) (by rw [Fintype.card_sum]; omega) inferInstance).1 L
      (Sum.elim (algebraMap K L ∘ z) fun o => aeval ξ (aux_sym_68 (z ∘ i (some (some o)))) / aeval ξ (aux_sym_68 (z ∘ i none)))
      (Sum.elim z' u) ξ fun P p => by
        rw [← alg_hom_aeval_eq_of_mvpoly_lem_14, ← aeval_eval_eq_of_mvpoly_lem_56]
        refine ⟨fun a => ?_, fun a => ?_⟩
        · rw [aux_decl_613 aux_sym_3597 (by omega) h.symm p (algebraicIndependent_iff.1 ind _ a), map_zero]
        · rw [aux_decl_613 aux_sym_3597 (by omega) h p (by_contra fun b => hu.2 P (aux_sym_4494.mem_toFinset.2 ⟨p, b⟩) a), map_zero]
    have c1 : card ((τ ⊕ δ) ⊕ ν) + card M + 2 ≤ g := by rw [Fintype.card_sum, Fintype.card_sum]; omega
    have x1 : x ∈ X' := (hX' x).2 fun A a => (aux_sym_6521 aux_sym_5331 hx (by rw [Fintype.card_sum, Fintype.card_sum]; omega)
      (.inl ∘ .inl ∘ e) .inr (hT A a)).1 ((alg_hom_aeval_eq_of_mvpoly_lem_14 (z ∘ e) ξ A).symm.trans ((hξ _).2 fun y hy =>
        (aeval_eval_eq_of_mvpoly_lem_56 _ y A).trans ((hX y).1 hy A a)))
    have aux_sym_9368 : eval x (aux_sym_68 (z' ∘ i none)) ≠ 0 := fun a =>
      aux_sym_3389 ((alg_hom_aeval_eq_lem_4 ξ _).trans ((aux_sym_8983 aux_sym_5331 hx c1 d (.inl ∘ .inl ∘ i none) .inr).2 a))
    have aux_sym_9616 := (aux_sym_138 h_step_26704 (fun o => aux_sym_68 (z' ∘ i (some (some o)))) aux_sym_8407 P').1 p0 x x1 aux_sym_9368
    refine hu.1 (Eq.trans (congrArg (fun v => eval v P') (_root_.funext fun o => ?_)) aux_sym_9616)
    refine eq_div_of_mul_eq aux_sym_9368 ((mul_comm _ _).trans
      (aux_sym_7674 aux_sym_5331 hx c1 d (.inl ∘ .inl ∘ i none) (.inl ∘ .inl ∘ i (some (some o))) .inr (.inl (.inr o)) ?_))
    exact (congrArg (· * _) (alg_hom_aeval_eq_lem_4 ξ _).symm).trans ((mul_div_cancel₀ _ aux_sym_3389).trans (alg_hom_aeval_eq_lem_4 ξ _))
  · obtain ⟨y, hy⟩ := (aux_sym_3597 K τ (ν ⊕ Option δ) _ (by simp; omega) inferInstance).1 K z' z
      (Sum.elim x fun o => eval x (aux_sym_68 (z' ∘ i (some o))) / eval x (aux_sym_68 (z' ∘ i none))) h'.symm
    have c0 : card (τ ⊕ ν ⊕ Option δ) = card τ + (card ν + (card δ + 1)) := by simp
    have aux_sym_2778 : y ∘ .inl ∈ X := (hX _).2 fun A a => (aux_sym_6521 aux_sym_5331 hy (by omega) (.inl ∘ e) (.inr ∘ .inl) (hT A a)).1 ((hX' x).1 x1 A a)
    have y2 : eval (y ∘ .inl) (aux_sym_68 (z ∘ i none)) ≠ 0 := fun a =>
      aux_sym_9368 ((aux_sym_8983 aux_sym_5331 hy (by omega) d (.inl ∘ i none) (.inr ∘ .inl)).2 a)
    have h_step_28263 := (aux_sym_138 hξ (fun o => aux_sym_68 (z ∘ i (some o))) aux_sym_3389 _).1 hR _ aux_sym_2778 y2
    refine (aux_sym_8983 aux_sym_5331 hy (by omega) d' (.inl ∘ i') (.inr ∘ .inr)).2
      (Eq.trans (congrArg (fun v => eval v (aux_sym_68 (z ∘ i'))) (_root_.funext fun o => ?_)) h_step_28263)
    exact eq_div_of_mul_eq y2 ((mul_comm _ _).trans (aux_sym_7674 aux_sym_5331 hy (by omega) d (.inl ∘ i none) (.inl ∘ i (some o)) (.inr ∘ .inl)
      (.inr (.inr o)) (mul_div_cancel₀ _ aux_sym_9368)))
end main

theorem aux_sym_7916 (cmp : auxDef_10406) (h_step_40174 : mvpolyIdealOptionDef) {K ι π : Type} [Field K] [Algebra aux_sym_7787 K] [Fintype ι] [Fintype π] [Countable aux_sym_7787]
    (emb : ∀ (k E : Type) [Field k] [Countable k] [Field E] [Algebra k E] [Algebra k K] [Countable E], Nonempty (E →ₐ[k] K))
    {G : ℕ} {κ η : ι → K} (c : π → K) (hG : 2 * card ι + card π + 2 ≤ G) (hη : AuxNs1704 G η) (h : aux_sym_11009 (U 35 (U 20 G)) (aux_sym_407 aux_sym_7787 η) κ) :
    ∃ c', aux_sym_10453 G (Sum.elim κ c) (Sum.elim η c') ∧ aux_sym_407 aux_sym_7787 (Sum.elim η c') ≤ aux_sym_407 aux_sym_7787 (Sum.elim κ c) := by
  obtain ⟨p, pp, p1, p2, aux_sym_838⟩ := cmp K (ι ⊕ π) Empty G (by simp; omega) {z | aux_sym_10453 G (Sum.elim κ c) z} (Sum.elim κ c)
    (fun z z' a b => aux_sym_10453.trans b a) fun _ _ => Iff.rfl
  obtain ⟨E, _, _, ζ, rfl, aux_sym_1771, -⟩ := aux_decl_187 p
  have := aux_sym_1771 inferInstance inferInstance
  have key : ∀ φ : E →ₐ[aux_sym_7787] K, aux_sym_407 aux_sym_7787 (φ ∘ ζ) = aux_sym_407 aux_sym_7787 ζ := fun φ => aux_lem_29514 φ ζ
  have g1 := aux_le_lem_2112 20 G
  have e : aux_sym_407 aux_sym_7787 (ζ ∘ Sum.inl) = aux_sym_407 aux_sym_7787 η := by
    refine le_antisymm (((h_step_40174 E (ι ⊕ π) ι (U 20 G) (by simp; omega)).1 ζ (ζ ∘ Sum.inl) ⟨by simp; omega, p1⟩
      fun l => aux_lem_23044 ζ (by omega) _).2.le fun P a b => h.2 P b ?_) (hη.2.le fun P a b => ?_)
    · exact (aeval_rename Sum.inl (Sum.elim κ c) P).symm.trans (p2 ((aeval_rename Sum.inl ζ P).trans a))
    · obtain ⟨φ⟩ := emb aux_sym_7787 E
      have s := aux_sym_838 _ (key φ ▸ aux_sym_11009.self (φ ∘ ζ)) _ (b.aux_sym_9758 (by omega) Sum.inl_injective)
      exact (aeval_rename Sum.inl ζ P).symm.trans ((key φ).le (s.1 ((aeval_rename Sum.inl (Sum.elim κ c) P).trans (h.1 a))))
  have : (aux_sym_407 aux_sym_7787 η).IsPrime := RingHom.ker_isPrime _
  obtain ⟨k, _, _, θ, -, aux_sym_3549, aux_sym_4565⟩ := aux_decl_187 (aux_sym_407 aux_sym_7787 η)
  have := aux_sym_3549 inferInstance inferInstance
  obtain ⟨φ₁, h₁⟩ := aux_sym_4565 E _ e
  obtain ⟨φ₂, h₂⟩ := aux_sym_4565 K η rfl
  let _ := φ₁.toAlgebra
  let _ := φ₂.toAlgebra
  obtain ⟨ψ⟩ := emb k E
  have hψ : ∀ P : MvPolynomial ι aux_sym_7787, ψ (aeval (ζ ∘ Sum.inl) P) = aeval η P := fun P => by
    rw [← h₁, ← h₂]
    exact ψ.commutes _
  let φ : E →ₐ[aux_sym_7787] K := ⟨ψ.toRingHom, fun a => by simpa using hψ (C a)⟩
  have e2 : Sum.elim η (φ ∘ ζ ∘ Sum.inr) = φ ∘ ζ := _root_.funext fun o => by
    cases o with
    | inl i => exact ((aeval_X η i).symm.trans (hψ (X i)).symm).trans (congrArg ψ (aeval_X _ i))
    | inr i => rfl
  refine ⟨φ ∘ ζ ∘ Sum.inr, ?_⟩
  rw [e2, key]
  exact ⟨aux_sym_838 _ (key φ ▸ aux_sym_11009.self (φ ∘ ζ)), p2⟩

end AuxNs2186.AuxNs5619.Y
