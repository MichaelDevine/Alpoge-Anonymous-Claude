import Proofs.Galois.GaloisIntermediateFieldNumberField63

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open MvPolynomial hiding funext
open Module Submodule
variable {A ι τ : Type} {𝓕 : ℕ → Set (A → ℂ)} {X Z Z' : Set A} {V V' : Set (A → ℂ)} {m m' j k w : ℕ} {f g : A → ℂ}

theorem finrank_complex_le_lem_2 [Fintype ι] (h : aux_decl_267 V Z m) (f : ι → A → ℂ) (hf : ∀ i, f i ∈ V) :
    finrank ℂ (span ℂ (Set.range fun i (y : Z) => f i y)) ≤ m := by
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' ℂ fun i (y : Z) => f i y
  haveI := Fintype.ofInjective a inj
  rw [← sp, finrank_span_eq_card li]
  by_contra c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin (m + 1)).trans_le (not_le.1 c))
  obtain ⟨c, c0, hc⟩ := h (fun t => f (a (e t))) fun _ => hf _
  exact c0 (funext (Fintype.linearIndependent_iff.1 (li.comp e e.injective) c (funext fun y =>
    (Finset.sum_apply _ _ _).trans (hc y y.2))))
theorem complex_sum_ne_zero_of_card_lem [Fintype ι] [Fintype τ] (h : aux_decl_267 V Z m) (f : ι → τ → A → ℂ) (hf : ∀ i t, f i t ∈ V)
    (c : Fintype.card ι * m < Fintype.card τ) : ∃ a : τ → ℂ, a ≠ 0 ∧ ∀ i, ∀ y ∈ Z, ∑ t, a t * f i t y = 0 := by
  have r := finrank_complex_le_lem_2 h (fun p : ι × τ => f p.1 p.2) fun _ => hf _ _
  have mem : ∀ i t, (fun y : Z => f i t y) ∈ span ℂ (Set.range fun (p : ι × τ) (y : Z) => f p.1 p.2 y) := fun i t =>
    subset_span ⟨(i, t), rfl⟩
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun (p : ι × τ) (y : Z) => f p.1 p.2 y)
  generalize span ℂ (Set.range fun (p : ι × τ) (y : Z) => f p.1 p.2 y) = S at *
  obtain ⟨a, a1, a2⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent ℂ fun t i => (⟨_, mem i t⟩ : S) =>
    c.not_ge (l.fintype_card_le_finrank.trans (by
      rw [finrank_pi_fintype, Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_left _ r))
  exact ⟨a, Function.ne_iff.2 a2, fun i y m => by simpa using congrArg (fun s : ι → S => (s i).1 ⟨y, m⟩) a1⟩
theorem aux_lem_11280 (h : aux_decl_267 V Z m) (a : V' ⊆ V) (b : Z' ⊆ Z) (c : m ≤ m') : aux_decl_267 V' Z' m' := fun f hf =>
  (complex_sum_ne_zero_of_card_lem h (fun _ : Unit => f) (fun _ t => a (hf t)) (by simpa using Nat.lt_succ_of_le c)).imp fun _ x =>
    ⟨x.1, fun y m => x.2 () y (b m)⟩
theorem aux_le_lem_4908 (h : aux_sym_1561 V Z m) (h' : aux_decl_267 V Z m') : m ≤ m' := by_contra fun c =>
  let ⟨f, a, b⟩ := h
  let ⟨s, s0, e⟩ := complex_sum_ne_zero_of_card_lem h' (fun _ : Unit => f) (fun _ => a) (by simpa using c)
  s0 (b s (e ()))
theorem aux_iff_lem_658 : aux_sym_9078.F.aux_sym_223 X V Z ↔ Z ⊆ X ∧ ∀ y ∈ X, y ∉ Z → ∃ f ∈ V, (∀ x ∈ Z, f x = 0) ∧ f y ≠ 0 := by
  refine ⟨?_, fun h => ⟨{f ∈ V | ∀ x ∈ Z, f x = 0}, fun _ a => a.1, Set.ext fun y => ⟨fun a => ⟨h.1 a, fun f b => b.2 y a⟩,
    fun a => by_contra fun n => let ⟨f, b, c, d⟩ := h.2 y a.1 n; d (a.2 f ⟨b, c⟩)⟩⟩⟩
  rintro ⟨T, t, rfl⟩
  refine ⟨fun _ a => a.1, fun y m n => by_contra fun c => n ⟨m, fun f a => by_contra fun d => c ⟨f, t a, fun x b => b.2 f a, d⟩⟩⟩
theorem aux_sym_43 {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {P : MvPolynomial ι K} (h : P.IsHomogeneous k) (c : R)
    (u : ι → R) : aeval (c • u) P = c ^ k * aeval u P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem sc₂ {R : Type} [CommRing R] [Algebra ℂ R] {P : Polynomial (MvPolynomial ι ℂ)}
    (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (c : R) (u : ι → R) (a : R) :
    P.eval₂ (aeval (c • u)).toRingHom (c ^ k * a) = c ^ (P.natDegree * k) * P.eval₂ (aeval u).toRingHom a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m s => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 s))
  refine (congrArg (· * _) (aux_sym_43 (h m) c u)).trans ?_
  change _ = _ * (aeval u (P.coeff m) * _)
  rw [e, Nat.add_sub_cancel_left]
  ring

section
variable (G : AuxStruct114 𝓕)
def aux_sym_60 (k : ℕ) : Submodule ℂ (A → ℂ) :=
  ⟨⟨⟨𝓕 k, fun a b => G.add k _ a _ b⟩, G.zero k⟩, fun c _ h => zero_add k ▸ G.mul 0 k _ (G.aux_sym_2745 c) _ h⟩
include G
theorem mul (h : f ∈ 𝓕 j) (h' : g ∈ 𝓕 k) (e : j + k = m) : (fun y => f y * g y) ∈ 𝓕 m := e ▸ G.mul _ _ _ h _ h'
theorem aux_decl_100 (s : Finset ι) {f : ι → A → ℂ} {w : ι → ℕ} (h : ∀ i ∈ s, f i ∈ 𝓕 (w i)) :
    (fun y => ∏ i ∈ s, f i y) ∈ 𝓕 (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact G.aux_sym_2745 1
  | insert i s n ih =>
    simp only [Finset.prod_insert n, Finset.sum_insert n]
    exact mul G (h i (Finset.mem_insert_self _ _)) (ih fun j a => h j (Finset.mem_insert_of_mem a)) rfl
theorem aux_sym_9569 (h : f ∈ 𝓕 w) (n : ℕ) : (fun y => f y ^ n) ∈ 𝓕 (w * n) := by
  simpa [mul_comm n] using aux_decl_100 G (Finset.range n) fun _ _ => h
theorem aux_sym_113 (s : Finset ι) (a : ι → ℂ) {f : ι → A → ℂ} (h : ∀ i ∈ s, f i ∈ 𝓕 k) : (fun y => ∑ i ∈ s, a i * f i y) ∈ 𝓕 k :=
  Set.mem_of_eq_of_mem (funext fun y => (Finset.sum_apply y s fun i => a i • f i).symm)
    ((aux_sym_60 G k).sum_mem fun i m => (aux_sym_60 G k).smul_mem (a i) (h i m))
theorem det [Fintype ι] [DecidableEq ι] {f : ι → ι → A → ℂ} (h : ∀ i j, f i j ∈ 𝓕 k) :
    (fun y => (Matrix.of fun i j => f i j y).det) ∈ 𝓕 (∑ _ : ι, k) :=
  Set.mem_of_eq_of_mem (funext fun y => Matrix.det_apply' _) (aux_sym_113 G _ _ fun σ _ => aux_decl_100 G _ fun i _ => h (σ i) i)
theorem aux_decl_80 {π : A → ι → ℂ} (h : ∀ i, (π · i) ∈ 𝓕 w) {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) :
    (fun y => eval (π y) P) ∈ 𝓕 (w * k) :=
  Set.mem_of_eq_of_mem (funext fun y => eval_eq _ _) (aux_sym_113 G _ _ fun d a => by
    have := aux_decl_100 G d.support fun i _ => aux_sym_9569 G (h i) (d i)
    rwa [← Finset.mul_sum, show ∑ i ∈ d.support, d i = k by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.1 a)] at this)
theorem aux_sym_6613 {π : A → ι → ℂ} (h : ∀ i, (π · i) ∈ 𝓕 w) (c : ι) (P : MvPolynomial ι ℂ) : ∃ N, ∃ f ∈ 𝓕 (w * N),
    ∀ y, π y c ≠ 0 → f y = π y c ^ N * eval (aux_sym_9078.F.aux_sym_138 π c y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, _, G.aux_sym_2745 a, fun y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, f, a, b⟩ := hp
    obtain ⟨N', f', a', b'⟩ := hq
    exact ⟨N + N', _, G.add _ _ (mul G a (aux_sym_9569 G (h c) N') (mul_add _ _ _).symm) _ (mul G (aux_sym_9569 G (h c) N) a' (mul_add _ _ _).symm),
      fun y n => by rw [Pi.add_apply, b y n, b' y n, map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨N, f, a, b⟩ := hp
    exact ⟨N + 1, _, mul G a (h i) rfl, fun y n => by
      rw [b y n, map_mul, eval_X, aux_sym_9078.F.aux_sym_138, pow_succ, mul_mul_mul_comm, mul_div_cancel₀ _ n]⟩
theorem aux_lem_117 {𝒞 : Set (Set A)} (h : 𝒞.Finite) {y : A} (a : ∀ W ∈ 𝒞, ∃ j, ∃ f ∈ 𝓕 j, (∀ x ∈ W, f x = 0) ∧ f y ≠ 0) :
    ∃ j, ∃ f ∈ 𝓕 j, (∀ x ∈ ⋃₀ 𝒞, f x = 0) ∧ f y ≠ 0 := by
  choose! j f a b c using a
  exact ⟨_, _, aux_decl_100 G h.toFinset fun W m => a W (h.mem_toFinset.1 m), fun x ⟨W, m, n⟩ => Finset.prod_eq_zero
    (h.mem_toFinset.2 m) (b W m x n), Finset.prod_ne_zero_iff.2 fun W m => c W (h.mem_toFinset.1 m)⟩
theorem aux_lem_8963 (i : AuxNs4805 𝓕 Z) (aux_sym_6643 : 0 < w) (h : aux_decl_267 (𝓕 (w * k)) Z m) : aux_decl_267 (𝓕 k) Z m := fun f hf => by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_6643.ne'
  obtain ⟨a, a0, e⟩ := h (fun t y => f t y * f 0 y ^ w) fun t => mul G (hf t) (aux_sym_9569 G (hf 0) w) (by ring)
  refine (i.2 _ _ _ (aux_sym_113 G Finset.univ a fun t _ => hf t) _ (aux_sym_9569 G (hf 0) w) fun y m => ?_).elim (fun x => ⟨a, a0, x⟩)
    fun x => ⟨Pi.single 0 1, by simp, fun y m => ?_⟩
  · simpa only [Finset.sum_mul, mul_assoc] using e y m
  · simp [Pi.single_apply, eq_zero_of_pow_eq_zero (x y m)]
end

theorem mvpoly_complex_eq_zero_of_poly_lem_3 {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] {n K : ℕ} (z : ι → R) (θ : Fin n → R) (aux_sym_6643 : 0 < w) (K0 : 0 < K)
    (h : ∀ j (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous j → aeval θ P = 0 → P = 0)
    (a : ∀ j, ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧ (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * K)) ∧
      P.eval₂ (aeval z).toRingHom (θ j ^ w) = 0) :
    ∃ I : Fin n → ι, ∀ j (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous j → aeval (z ∘ I) P = 0 → P = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : R →ₐ[ℂ] Polynomial R, ∀ r, c r = Polynomial.C r := ⟨Polynomial.CAlgHom, fun _ => rfl⟩
  have e : ∀ {σ : Type} (u : σ → R) (P : MvPolynomial σ ℂ), aeval (c ∘ u) P = c (aeval u P) := fun u P =>
    (comp_aeval_apply u c P).symm
  have aux_sym_7635 : AlgebraicIndependent ℂ ((Polynomial.X ^ K : Polynomial R) • c ∘ θ) := algebraicIndependent_iff.2 fun P s => by
    rw [← P.sum_homogeneousComponent, map_sum] at s
    simp only [aux_sym_43 (homogeneousComponent_isHomogeneous _ P), e, hc, ← pow_mul] at s
    refine P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun d m =>
      h d _ (homogeneousComponent_isHomogeneous _ P) ?_)
    have := congrArg (Polynomial.coeff · (K * d)) s
    simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, mul_right_inj' K0.ne', ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, if_pos m, Polynomial.coeff_zero] using this
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (Polynomial.X ^ w : Polynomial R) • c ∘ z := ⟨_, rfl⟩
  obtain ⟨J, aux_sym_5952⟩ := (AlgebraicIndependent.matroid ℂ (Polynomial R)).exists_isBasis' (Set.range Y)
  have le := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid ℂ (Polynomial R)) aux_sym_7635.to_subtype_range
    (Set.range_subset_iff.2 fun j => show _ ∈ (AlgebraicIndependent.matroid ℂ (Polynomial R)).closure (Set.range Y) by
      obtain ⟨P, p1, p2, aux_sym_838⟩ := a j
      rw [AlgebraicIndependent.matroid_closure_eq, Algebra.adjoin_range_eq_range_aeval]
      refine IsAlgebraic.of_pow aux_sym_6643 (IsIntegral.isAlgebraic ⟨P.map (aeval Y).rangeRestrict.toRingHom, p1.map _, ?_⟩)
      rw [Polynomial.eval₂_map]
      change P.eval₂ (aeval Y).toRingHom ((Polynomial.X ^ K * c (θ j)) ^ w) = 0
      rw [hY, mul_pow, pow_right_comm, sc₂ p2, ← map_pow, show (aeval (c ∘ z)).toRingHom =
        c.toRingHom.comp (aeval z).toRingHom from RingHom.ext (e z)]
      exact mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ P _ c.toRingHom _).symm.trans
        ((congrArg _ aux_sym_838).trans (map_zero _))))).trans_eq ((Matroid.eRk_closure_eq _ _).trans aux_sym_5952.encard_eq_eRk.symm)
  obtain ⟨s, s1, s2⟩ := (Set.finite_range _).exists_injOn_of_encard_le le
  choose I hI using fun j => aux_sym_5952.subset (s1 ⟨j, rfl⟩)
  have aux_sym_4725 : AlgebraicIndependent ℂ (Y ∘ I) := by
    rw [show Y ∘ I = _ from funext hI]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 aux_sym_5952.indep) (fun j => ⟨_, s1 ⟨j, rfl⟩⟩)
      fun a b x => aux_sym_7635.injective (s2 ⟨a, rfl⟩ ⟨b, rfl⟩ (congrArg Subtype.val x))
  refine ⟨I, fun j P p x => algebraicIndependent_iff.1 aux_sym_4725 P ?_⟩
  rw [hY]
  exact (aux_sym_43 p _ (c ∘ z ∘ I)).trans (by rw [e, x, map_zero, mul_zero])

end aux_sym_6671.aux_sym_2639.aux_sym_8648
