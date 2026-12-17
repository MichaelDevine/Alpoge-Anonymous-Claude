import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
import Proofs.Derivation.DerivationMvpolyPoly12

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (auxDef_270 K N)}

theorem eval_lem {σ : Type} {G : MvPolynomial σ K} (h : G.IsHomogeneous m) (c : K) (x : σ → K) :
    eval (c • x) G = c ^ m * eval x G := AuxNs.aeval_eq_lem_68 h c x
theorem eval_eq_lem_132 {σ τ : Type} (F : σ → MvPolynomial τ K) (G : MvPolynomial σ K) (x : τ → K) :
    eval x (bind₁ F G) = eval (fun i => eval x (F i)) G := eval₂Hom_bind₁ _ _ _ _
theorem eval_eq_of_mvpoly_lem_5 {σ : Type} (s : K →+* L) (G : MvPolynomial σ K) (x : σ → K) : eval (s ∘ x) (map s G) = s (eval x G) := by
  rw [eval_map, eval₂_comp]

section
variable {p q : auxDef_270 K N → Prop}
theorem aux_iff_lem_112 : AuxStruct27 k X ↔ ∀ (G : AuxNs223 K N) m, G.IsHomogeneous m → m ≤ k → (∀ x ∈ X, eval x G = 0) → G = 0 :=
  ⟨fun h G m a b c => by_contra fun n => h ⟨G, m, n, a, b, fun x y z => z (c x y)⟩,
    fun h ⟨G, m, n, a, b, c⟩ => n (h G m a b fun x y => by_contra (c x y))⟩
theorem aux_sym_10349.mono (h : aux_sym_10349 k X p) (a : k ≤ l) (b : Y ⊆ X) (c : ∀ x ∈ Y, p x → q x) : aux_sym_10349 l Y q :=
  let ⟨G, m, n, u, v, w⟩ := h
  ⟨G, m, n, u, v.trans a, fun x y z => c x y (w x (b y) z)⟩
theorem aux_lem_25493 (h : ∀ x ∈ X, p x) : aux_sym_10349 k X p := ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, k.zero_le, fun x y _ => h x y⟩
theorem aux_sym_10349.aux_decl_400 (h : aux_sym_10349 k X p) (h' : aux_sym_10349 l X q) : aux_sym_10349 (k + l) X fun x => p x ∧ q x :=
  let ⟨G, m, n, u, v, w⟩ := h
  let ⟨G', m', n', u', v', w'⟩ := h'
  ⟨G * G', m + m', mul_ne_zero n n', u.mul u', add_le_add v v', fun x y z =>
    ⟨w x y (left_ne_zero_of_mul (map_mul (eval x) G G' ▸ z)), w' x y (right_ne_zero_of_mul (map_mul (eval x) G G' ▸ z))⟩⟩
theorem aux_sym_10349.all {ι : Type} (s : Finset ι) {p : ι → auxDef_270 K N → Prop} (h : ∀ i ∈ s, aux_sym_10349 k X (p i)) :
    aux_sym_10349 (s.card * k) X fun x => ∀ i ∈ s, p i x := by
  induction s using Finset.cons_induction with
  | empty => exact aux_lem_25493 (by simp)
  | cons a s n ih =>
    exact ((ih fun i b => h i (Finset.mem_cons_of_mem b)).aux_decl_400 (h a (Finset.mem_cons_self _ _))).mono
      (by rw [Finset.card_cons, add_mul, one_mul]) subset_rfl fun x _ y => (Finset.forall_mem_cons _ _).2 y.symm
theorem AuxStruct27.mono (h : AuxStruct27 k X) (a : l ≤ k) (b : X ⊆ Y) : AuxStruct27 l Y := fun c => h (c.mono a b fun _ _ => id)
theorem AuxStruct27.aux_lem_4 (h : AuxStruct27 (k + l) X) (h' : aux_sym_10349 l X p) : AuxStruct27 k {x ∈ X | p x} := fun ⟨G, m, n, u, v, w⟩ =>
  h ((aux_sym_10349.aux_decl_400 (p := fun x => eval x G ≠ 0) ⟨G, m, n, u, v, fun _ _ => id⟩ h').mono le_rfl subset_rfl
    fun x y z => w x ⟨y, z.2⟩ z.1)
theorem AuxStruct27.ex (h : AuxStruct27 k X) (h' : aux_sym_10349 k X p) : ∃ x ∈ X, p x := by
  by_contra! n
  exact h (h'.mono le_rfl subset_rfl n)
theorem AuxStruct27.smul (h : AuxStruct27 k X) (a : ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • x ∈ Y) : AuxStruct27 k Y :=
  aux_iff_lem_112.2 fun G m u v w => aux_iff_lem_112.1 h G m u v fun x y =>
    let ⟨c, c0, z⟩ := a x y
    (mul_eq_zero.1 ((eval_lem u c x).symm.trans (w _ z))).resolve_left (pow_ne_zero _ c0)
end

theorem mvpoly_coeff_ne_zero_of_ring_hom_lem {σ : Type} (s : K →+* L) {a : L} (h : a ≠ 0) : ∃ (φ : L →+ K) (Φ : MvPolynomial σ L → MvPolynomial σ K),
    φ a ≠ 0 ∧ (∀ b t, φ (b * s t) = φ b * t) ∧ ∀ H, (∀ μ, (Φ H).coeff μ = φ (H.coeff μ)) ∧
      (∀ m, H.IsHomogeneous m → (Φ H).IsHomogeneous m) ∧ ∀ x, eval x (Φ H) = φ (eval (s ∘ x) H) := by
  classical
  let _ := s.toAlgebra
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K a).1 h)
  have e : ∀ b t, φ (b * s t) = φ b * t := fun b t => by
    rw [mul_comm, mul_comm (φ b)]; exact map_smul φ t b
  have c : ∀ (H : MvPolynomial σ L) μ, (∑ ν ∈ H.support, monomial ν (φ (H.coeff ν))).coeff μ = φ (H.coeff μ) := fun H μ => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with z
    exacts [rfl, by rw [not_not.1 z, map_zero]]
  refine ⟨φ.toAddMonoidHom, _, hφ, e, fun H => ⟨c H, fun m u μ z => u fun y => z (by rw [c, y, map_zero]), fun x => ?_⟩⟩
  rw [eval_eq (s ∘ x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [eval_monomial, ← e, map_finsuppProd]
  simp only [map_pow]
  rfl
theorem aux_lem_20866 (s : K →+* L) : AuxStruct27 k ((s ∘ ·) '' X) ↔ AuxStruct27 k X := by
  refine ⟨fun h => aux_iff_lem_112.2 fun G m u v w => map_injective s s.injective ((aux_iff_lem_112.1 h _ m (u.map s) v ?_).trans
    (map_zero _).symm), fun h => aux_iff_lem_112.2 fun H m u v w => MvPolynomial.ext _ _ fun μ => by_contra fun n => ?_⟩
  · rintro _ ⟨x, y, rfl⟩
    rw [eval_eq_of_mvpoly_lem_5, w x y, map_zero]
  · obtain ⟨φ, Φ, a, -, b⟩ := mvpoly_coeff_ne_zero_of_ring_hom_lem (σ := Fin (N + 1)) s n
    rw [← (b H).1, aux_iff_lem_112.1 h _ m ((b H).2.1 m u) v fun x y => by rw [(b H).2.2, w _ ⟨x, y, rfl⟩, map_zero]] at a
    exact a rfl
theorem aux_sym_10349.map (s : K →+* L) {p : auxDef_270 K N → Prop} (h : aux_sym_10349 k X p) : aux_sym_10349 k ((s ∘ ·) '' X) fun y => ∃ x ∈ X, p x ∧ s ∘ x = y := by
  obtain ⟨G, m, n, u, v, w⟩ := h
  refine ⟨_, m, (map_ne_zero_iff _ (map_injective s s.injective)).2 n, u.map s, v, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  exact ⟨x, y, w x y fun a => z (by rw [eval_eq_of_mvpoly_lem_5, a, map_zero]), rfl⟩

theorem mvpoly_sum_eq_of_ideal_lem_3 {σ ι : Type} [Fintype ι] {F : ι → MvPolynomial σ K} (h : ∀ i, (F i).IsHomogeneous e) {G : MvPolynomial σ K}
    (u : G.IsHomogeneous (m + e)) (v : G ∈ Ideal.span (Set.range F)) :
    ∃ q : ι → MvPolynomial σ K, (∀ i, (q i).IsHomogeneous m) ∧ ∑ i, q i * F i = G := by
  obtain ⟨p, hp⟩ := Ideal.mem_span_range_iff_exists_fun.1 v
  refine ⟨fun i => homogeneousComponent m (p i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h2 := congrArg (fun A => (AuxNs.aux_sym_6580 A).coeff (m + e)) hp
  simp only [AuxNs.poly_eq_lem_87 u, Polynomial.coeff_C_mul_X_pow, if_true] at h2
  rw [← h2, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, AuxNs.poly_eq_lem_87 (h i), ← mul_assoc, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, AuxNs.coeff_eq_of_mvpoly_lem_22]
namespace aux_sym_328
variable (f : aux_sym_328 K N e)
theorem null : ∃ n, ∀ i, MvPolynomial.X i ^ n ∈ Ideal.span (Set.range f.F) := by
  have : ∀ i, MvPolynomial.X i ∈ (Ideal.span (Set.range f.F)).radical := fun i => by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
    intro y hy
    rw [aeval_X, f.aux_sym_5360 y fun i => hy _ (Ideal.subset_span ⟨i, rfl⟩)]
    rfl
  choose n hn using this
  exact ⟨_, fun i => Ideal.pow_mem_of_pow_mem _ (hn i) (Finset.le_sup (Finset.mem_univ i))⟩
theorem aux_lem_98 (φ : AuxNs223 K N →+* L) (h : ∀ i, φ (f.F i) = 0) (i) : φ (MvPolynomial.X i) = 0 :=
  let ⟨n, hn⟩ := f.null
  eq_zero_of_pow_eq_zero ((map_pow φ _ n).symm.trans
    ((Ideal.span_le (I := RingHom.ker φ)).2 (by rintro _ ⟨j, rfl⟩; exact h j) (hn i)))
theorem aux_ne_zero_lem_1096 {x : auxDef_270 K N} (h : x ≠ 0) : f.aux_sym_47 x ≠ 0 := fun z =>
  h (funext fun i => (eval_X i).symm.trans (f.aux_lem_98 (eval x) (congrFun z) i))
theorem aux_eq_lem_12521 (c : K) (x : auxDef_270 K N) : f.aux_sym_47 (c • x) = c ^ e • f.aux_sym_47 x := funext fun i => eval_lem (f.hom i) c x
theorem eval_eq_lem_50 (G : AuxNs223 K N) (x : auxDef_270 K N) : eval x (bind₁ f.F G) = eval (f.aux_sym_47 x) G := eval_eq_lem_132 _ _ _
theorem aux_ne_zero_lem_431 (e0 : 0 < e) {G : AuxNs223 K N} (h : G ≠ 0) : bind₁ f.F G ≠ 0 := fun z => by
  let s := algebraMap K (AlgebraicClosure K)
  refine h (map_injective s s.injective (AuxNs.aux_sym_328.aux_injective_lem_156 ⟨fun i => MvPolynomial.map s (f.F i), e, e0,
    fun i => (f.hom i).map s, fun y a => f.aux_sym_5360 y fun i => (eval_map _ _ _).symm.trans (a i)⟩ ?_))
  rw [map_zero, map_zero]
  exact (map_bind₁ _ _ _).symm.trans (by rw [z, map_zero])
def map (s : K →+* L) : aux_sym_328 L N e := ⟨fun i => MvPolynomial.map s (f.F i), fun i => (f.hom i).map s, fun y h =>
  funext fun i => by simpa using f.aux_lem_98 ((aeval y).toRingHom.comp (MvPolynomial.map s)) h i⟩
theorem aux_lem_148 (s : K →+* L) (x : auxDef_270 K N) : (f.map s).aux_sym_47 (s ∘ x) = s ∘ f.aux_sym_47 x := funext fun _ => eval_eq_of_mvpoly_lem_5 _ _ _
def comp (g : aux_sym_328 K N e') : aux_sym_328 K N (e * e') := ⟨fun i => bind₁ f.F (g.F i), fun i => (g.hom i).aeval _ f.hom,
  fun y h => f.aux_sym_5360 y (congrFun (g.aux_sym_5360 _ fun i => (aeval_bind₁ _ _ _).symm.trans (h i)))⟩
theorem aux_eq_lem_6352 (g : aux_sym_328 K N e') (x : auxDef_270 K N) : (f.comp g).aux_sym_47 x = g.aux_sym_47 (f.aux_sym_47 x) := funext fun _ => eval_eq_lem_132 _ _ _
def aux_sym_9569 (K : Type) [Field K] (N m : ℕ) : aux_sym_328 K N m := ⟨fun i => MvPolynomial.X i ^ m, fun i => isHomogeneous_X_pow i m,
  fun y h => funext fun i => eq_zero_of_pow_eq_zero (n := m) (by simpa only [map_pow, aeval_X] using h i)⟩
theorem aux_eq_lem_11545 (x : auxDef_270 K N) : (aux_sym_9569 K N m).aux_sym_47 x = x ^ m := funext fun _ => by simp [aux_sym_9569, aux_sym_47]
def aux_decl_214 : ∀ n, aux_sym_328 K N (e ^ n)
  | 0 => aux_sym_9569 K N 1
  | n + 1 => (aux_decl_214 n).comp f
theorem aux_eq_lem_807 (n : ℕ) (x : auxDef_270 K N) : (f.aux_decl_214 n).aux_sym_47 x = f.aux_sym_47^[n] x := by
  induction n with
  | zero => exact (aux_eq_lem_11545 x).trans (pow_one x)
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact aux_eq_lem_6352 _ _ _
def aux_sym_378 (u : GL (Fin (N + 1)) K) : aux_sym_328 K N 1 := ⟨fun i => ∑ j, C (u.1 i j) * MvPolynomial.X j,
  fun _ => IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun y h =>
    mulVec_injective_iff_isUnit.2 (u.isUnit.map (algebraMap K (AlgebraicClosure K)).mapMatrix)
      (funext fun i => by simpa [mulVec, dotProduct] using h i)⟩
theorem aux_eq_lem_12787 (u : GL (Fin (N + 1)) K) (x : auxDef_270 K N) : (aux_sym_378 u).aux_sym_47 x = u.1 *ᵥ x :=
  funext fun _ => by simp [aux_sym_378, aux_sym_47, mulVec, dotProduct]
def aux_decl_221 (h : e = e') : aux_sym_328 K N e' := ⟨f.F, h ▸ f.hom, f.aux_sym_5360⟩
def conj (u v : GL (Fin (N + 1)) K) : aux_sym_328 K N e := (((aux_sym_378 u⁻¹).comp f).comp (aux_sym_378 v)).aux_decl_221 (by simp)
theorem aux_eq_lem_13278 (u v : GL (Fin (N + 1)) K) (x : auxDef_270 K N) : (f.conj u v).aux_sym_47 (u.1 *ᵥ x) = v.1 *ᵥ f.aux_sym_47 x :=
  (aux_eq_lem_6352 _ _ _).trans (by rw [aux_eq_lem_6352, aux_eq_lem_12787, aux_eq_lem_12787, mulVec_mulVec, u.inv_mul, one_mulVec])
theorem aux_lem_538 {G : Fin (N + 1) → AuxNs223 K N} (h : ∀ i, (G i).IsHomogeneous e) (c : ∀ i j, f.F i * G j = f.F j * G i) :
    ∃ t : K, ∀ i, G i = C t * f.F i := by
  obtain ⟨n, hn⟩ := f.null
  choose q aux_sym_1323 aux_sym_1492 using fun i => mvpoly_sum_eq_of_ideal_lem_3 f.hom (isHomogeneous_X_pow i (n + e))
    (Ideal.pow_mem_of_pow_mem _ (hn i) (Nat.le_add_right _ _))
  have a : ∀ i j, MvPolynomial.X i ^ (n + e) * G j = (∑ l, q i l * G l) * f.F j := fun i j => by
    rw [← aux_sym_1492, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ : ∃ j, f.F j ≠ 0 := by
    by_contra! z
    exact pow_ne_zero _ (X_ne_zero 0) ((aux_sym_1492 0).symm.trans (by simp [z]))
  have b := IsHomogeneous.sum Finset.univ _ _ fun l _ => (aux_sym_1323 0 l).mul (h l)
  refine ⟨(∑ l, q 0 l * G l).coeff (Finsupp.single 0 (n + e)), fun i =>
    mul_left_cancel₀ (pow_ne_zero (n + e) (X_ne_zero 0)) ?_⟩
  rw [a, ← mul_assoc, mul_comm _ (C _), C_mul_X_pow_eq_monomial]
  refine congrArg (· * _) (eq_monomial_of_support_subset_singleton fun μ z => by_contra fun y => ?_)
  have d : μ.degree = n + e := by_contra fun w => mem_support_iff.1 z (b.coeff_eq_zero w)
  obtain ⟨l, aux_sym_7933, hl⟩ : ∃ l, l ≠ 0 ∧ μ l ≠ 0 := by
    by_contra! w
    have : μ = Finsupp.single 0 (μ 0) := Finsupp.ext fun l => by
      by_cases u : l = 0
      · simp [u]
      · simp [u, w l u]
    rw [this, Finsupp.degree_single] at d
    exact y (d ▸ this)
  have w : MvPolynomial.X l ^ (n + e) * ∑ l, q 0 l * G l = MvPolynomial.X 0 ^ (n + e) * ∑ i, q l i * G i :=
    mul_right_cancel₀ hj (by rw [mul_assoc, mul_assoc, ← a, ← a, mul_left_comm])
  replace w := congrArg (·.coeff (Finsupp.single l (n + e) + μ)) w
  beta_reduce at w
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial_mul, coeff_monomial_mul', if_neg, one_mul] at w
  · exact mem_support_iff.1 z w
  · have := Finset.add_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l) (Finset.mem_univ 0) aux_sym_7933
    rw [← Finsupp.degree_eq_sum, d] at this
    rw [Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne aux_sym_7933.symm]
    omega
theorem eq_of_eval_lem_3 {G : Fin (N + 1) → AuxNs223 K N} (h : ∀ i, (G i).IsHomogeneous e) (g : AuxStruct27 (2 * e) X)
    (c : ∀ x ∈ X, ∀ i j, f.aux_sym_47 x i * eval x (G j) = f.aux_sym_47 x j * eval x (G i)) : ∃ t : K, ∀ i, G i = C t * f.F i :=
  f.aux_lem_538 h fun i j => sub_eq_zero.1 (aux_iff_lem_112.1 g _ _ (((f.hom i).mul (h j)).sub ((f.hom j).mul (h i))) (two_mul e).ge
    fun x y => by rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 (c x y i j))
variable {f}
theorem AuxNs8.comp {g : aux_sym_328 K N e'} {Z : Set (auxDef_270 K N)} (h : f.AuxNs8 X Y) (h' : g.AuxNs8 Y Z) : (f.comp g).AuxNs8 X Z := fun x a =>
  let ⟨c, c0, b⟩ := h x a
  let ⟨d, d0, b'⟩ := h' _ b
  ⟨d * c ^ e', mul_ne_zero d0 (pow_ne_zero _ c0), by rwa [aux_eq_lem_6352, ← smul_smul, ← aux_eq_lem_12521]⟩
theorem AuxNs8.map (h : f.AuxNs8 X Y) (s : K →+* L) : (f.map s).AuxNs8 ((s ∘ ·) '' X) ((s ∘ ·) '' Y) := by
  rintro _ ⟨x, a, rfl⟩
  obtain ⟨c, c0, b⟩ := h x a
  exact ⟨s c, (map_ne_zero s).2 c0, _, b, by rw [aux_lem_148]; exact funext fun i => map_mul s _ _⟩
theorem AuxNs8.conj (h : f.AuxNs8 X Y) (u v : GL (Fin (N + 1)) K) : (f.conj u v).AuxNs8 ((u.1 *ᵥ ·) '' X) ((v.1 *ᵥ ·) '' Y) := by
  rintro _ ⟨x, a, rfl⟩
  obtain ⟨c, c0, b⟩ := h x a
  exact ⟨c, c0, _, b, by rw [aux_eq_lem_13278]; exact mulVec_smul _ _ _⟩
theorem AuxNs8.pull (h : f.AuxNs8 X Y) (e0 : 0 < e) {p : auxDef_270 K N → Prop} (o : aux_sym_10349 k Y p) :
    aux_sym_10349 (e * k) X fun x => ∃ c : K, c ≠ 0 ∧ c • f.aux_sym_47 x ∈ Y ∧ p (c • f.aux_sym_47 x) :=
  let ⟨G, m, n, u, v, w⟩ := o
  ⟨_, e * m, f.aux_ne_zero_lem_431 e0 n, u.aeval _ f.hom, Nat.mul_le_mul_left _ v, fun x y z => (h x y).imp fun c a =>
    ⟨a.1, a.2, w _ a.2 (by rw [eval_lem u, ← f.eval_eq_lem_50]; exact mul_ne_zero (pow_ne_zero _ a.1) z)⟩⟩
theorem AuxNs8.push (h : f.AuxNs8 X Y) (e0 : 0 < e) (g : AuxStruct27 (e * k) X) : AuxStruct27 k Y := fun o =>
  g ((h.pull e0 o).mono le_rfl subset_rfl fun _ _ ⟨_, _, _, z⟩ => z)
theorem aux_sym_188 (f : aux_sym_328 L N e) (s : K →+* L) (g : AuxStruct27 (2 * e) X)
    (h : ∀ x ∈ X, ∃ (c : L) (y : auxDef_270 K N), f.aux_sym_47 (s ∘ x) = c • s ∘ y) :
    ∃ (f₁ : aux_sym_328 K N e) (t : L), t ≠ 0 ∧ ∀ i, MvPolynomial.map s (f₁.F i) = C t * f.F i := by
  obtain ⟨j, μ, hj⟩ : ∃ j μ, (f.F j).coeff μ ≠ 0 := by
    by_contra! z
    exact f.aux_ne_zero_lem_1096 one_ne_zero (funext fun i => (congrArg _ (MvPolynomial.ext _ 0 (z i))).trans (map_zero _))
  obtain ⟨φ, Φ, a, b, d⟩ := mvpoly_coeff_ne_zero_of_ring_hom_lem (σ := Fin (N + 1)) s hj
  obtain ⟨t, ht⟩ := f.eq_of_eval_lem_3 (fun i => ((d _).2.1 e (f.hom i)).map s) ((aux_lem_20866 s).2 g) (by
    rintro _ ⟨x, y, rfl⟩ i j
    obtain ⟨c, z, w⟩ := h x y
    have : ∀ i, eval (s ∘ x) (f.F i) = c * s (z i) := congrFun w
    simp only [eval_eq_of_mvpoly_lem_5, (d _).2.2, aux_sym_47, this, b, map_mul]
    ring)
  have t0 : t ≠ 0 := fun z => a (by simpa [z, coeff_map, (d _).1] using congrArg (·.coeff μ) (ht j))
  refine ⟨⟨_, fun i => (d _).2.1 e (f.hom i), fun y w => funext fun i => ?_⟩, t, t0, ht⟩
  let _ := ((algebraMap L (AlgebraicClosure L)).comp s).toAlgebra
  let ψ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  refine (map_eq_zero ψ).1 (congrFun (f.aux_sym_5360 (fun i => ψ (y i)) fun i => ?_) i)
  have := congrArg (aeval fun i => ψ (y i)) (ht i)
  rw [aeval_def, eval₂_map] at this
  replace this := (comp_aeval_apply y ψ _).trans this
  rw [w, map_zero, map_mul, aeval_C] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero _).2 t0)
end aux_sym_328
theorem AuxStruct27.aux_sym_378 (h : AuxStruct27 k X) (u : GL (Fin (N + 1)) K) : AuxStruct27 k ((u.1 *ᵥ ·) '' X) :=
  aux_sym_328.AuxNs8.push (f := aux_sym_328.aux_sym_378 u) (fun x a => ⟨1, one_ne_zero, x, a, by rw [one_smul, aux_sym_328.aux_eq_lem_12787]⟩) one_pos
    (by rwa [one_mul])

def Frame (X : Set (auxDef_270 K N)) : Prop := (1 : auxDef_270 K N) ∈ X ∧ ∀ i, ∃ c : K, c ≠ 0 ∧ Pi.single i c ∈ X
theorem aux_lem_5061 (h : AuxStruct27 (N + 1) X) : ∃ u : GL (Fin (N + 1)) K, Frame ((u.1 *ᵥ ·) '' X) := by
  have sp : Submodule.span K X = ⊤ := by
    by_contra n
    obtain ⟨φ, a, b⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have c : ∀ x, eval x (∑ j, C (φ (Pi.single j 1)) * MvPolynomial.X j) = φ x := fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp [mul_comm]
    refine a (LinearMap.ext fun x => ?_)
    rw [← c, aux_iff_lem_112.1 h _ 1 (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _) (by omega)
      fun x y => (c x).trans (b (Submodule.subset_span y)), map_zero]
    rfl
  have := Submodule.exists_fun_fin_finrank_span_eq K X
  rw [sp, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨x, x1, -, aux_sym_9368⟩ := this
  obtain ⟨P, hP⟩ := (linearIndependent_cols_iff_isUnit (A := (of x)ᵀ)).1 aux_sym_9368
  obtain ⟨_, ⟨z, aux_sym_7014, rfl⟩, aux_sym_619⟩ := (h.aux_sym_378 P⁻¹).ex (p := fun y => ∀ i, y i ≠ 0) ⟨∏ i, MvPolynomial.X i, _,
    Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i, IsHomogeneous.prod _ _ (fun _ => 1) fun i _ => isHomogeneous_X _ i,
    by simp, fun y _ a => by simpa [Finset.prod_eq_zero_iff] using a⟩
  obtain ⟨D, hD⟩ := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (inv_ne_zero (aux_sym_619 i)).isUnit)
  refine ⟨D * P⁻¹, ⟨z, aux_sym_7014, funext fun i => ?_⟩, fun i => ⟨_, inv_ne_zero (aux_sym_619 i), x i, x1 i, ?_⟩⟩
  · rw [Units.val_mul, hD]
    beta_reduce
    rw [← mulVec_mulVec, mulVec_diagonal]
    exact inv_mul_cancel₀ (aux_sym_619 i)
  · beta_reduce
    rw [show x i = P.1 *ᵥ Pi.single i 1 by rw [hP, mulVec_single_one]; rfl, mulVec_mulVec, Units.val_mul, mul_assoc,
      P.inv_mul, mul_one, hD, diagonal_mulVec_single, mul_one]
theorem Frame.aux_decl_414 (h : Frame X) (s s' : K →+* L) {A : Matrix (Fin (N + 1)) (Fin (N + 1)) L}
    (a : ∀ x ∈ X, ∃ c : L, A *ᵥ (s ∘ x) = c • s' ∘ x) : ∃ t : L, A = t • 1 := by
  have d : ∀ i j, j ≠ i → A i j = 0 := fun i j n => by
    obtain ⟨c, c0, b⟩ := h.2 j
    obtain ⟨t, w⟩ := a _ b
    simpa [mulVec, dotProduct, Pi.single_apply, apply_ite s, n.symm, c0] using congrFun w i
  obtain ⟨t, w⟩ := a _ h.1
  refine ⟨t, Matrix.ext fun i j => ?_⟩
  by_cases n : j = i
  · simpa [mulVec, dotProduct, n, Fintype.sum_eq_single i (d i)] using congrFun w i
  · simp [d i j n, Ne.symm n]

end aux_sym_10004
