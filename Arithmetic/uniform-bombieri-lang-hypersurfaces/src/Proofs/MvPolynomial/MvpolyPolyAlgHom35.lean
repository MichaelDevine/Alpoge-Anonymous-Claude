import Proofs.MvPolynomial.MvpolyPolyAlgHom37
import Proofs.MvPolynomial.MvpolyPolyRingHomLe10

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_4970
open Set AuxNs924 MvPolynomial
attribute [local irreducible] aux_sym_9569
variable {K : Type} [Field K] {R x : ℕ}
theorem aux_lem_26662 {σ : Type} {P Q : MvPolynomial σ K} (p : AuxNs30 R P) (q : AuxNs30 R Q) (o : 2 ≤ R) : AuxNs30 (aux_sym_9569^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (aux_sym_2349 8 R)), fun m => by
    have g := (aux_lem_23133 (K := K) o).st
    rw [sub_eq_add_neg]
    exact ((g 1 _ (g 0 _ (p.2 m)).1).2.2 _ (g 0 _ (q.2 m)).2.1).1⟩
theorem aux_lem_17191 {σ : Type} [Fintype σ] {P : MvPolynomial σ K} (p : AuxNs30 R P) (o : 2 ≤ R) (i : σ) : AuxNs30 (aux_sym_9569^[4] R) (pderiv i P) :=
  ⟨(mvpoly_le_lem_68 i P).trans (p.1.trans (aux_sym_2349 4 R)), fun m => by
    rw [coeff_pderiv]
    by_cases h : m + Finsupp.single i 1 ∈ P.support
    · have := aux_lem_171 p.1 h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact aux_lem_24486 (p.2 _) (by simpa using aux_lem_17504 (K := K) (c := m i + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega : 1 ≤ R)) o
    · rw [notMem_support_iff.1 h, zero_mul]; exact aux_sym_738 ((by omega : 1 ≤ R).trans (aux_sym_2349 4 R))⟩
theorem aux_sym_611 {a b : ℕ} (p : a ≤ x) (q : b ≤ x) : a * b ≤ aux_sym_9569 x := (Nat.mul_le_mul (by omega) (by omega)).trans (aux_le_lem_4 x)
variable {T : aux_sym_4578 K} {α β : Type} [AuxNs165 K α] [AuxNs165 K β] {w : T.W} (a : α)
def aux_sym_7644 (R : ℕ) (a : α) : Set (Polynomial K) := aux_sym_251 (AuxNs165.e a) '' {P | AuxNs30 R P}
theorem eval_eq_of_mvpoly_lem_8 (P : MvPolynomial (AuxNs165.ι K (α × K)) K) (t : K) : (aux_sym_251 (AuxNs165.e a) P).eval t = aux_sym_4729.ev (a, t) P :=
  (aux_lem_33271 _ P t).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
variable {a} in
theorem aux_subset_lem_40 {R' : ℕ} (l : R ≤ R') : aux_sym_676 (K := K) (aux_sym_7644 R a) ⊆ aux_sym_676 (aux_sym_7644 R' a) := fun _ ⟨f, ⟨P, p, e⟩, h⟩ => ⟨f, ⟨P, aux_sym_2248 p l, e⟩, h⟩
variable [CharZero K]
theorem aux_lem_9572 {b : β} (h : ∀ j, AuxNs165.e (K := K) b j ∈ aux_sym_676 (aux_sym_7644 R a)) : aux_sym_9152 K R a b := fun j => by
  obtain ⟨_, ⟨P, p, rfl⟩, o, e⟩ := h j
  exact ⟨P, p, eval_eq_of_mvpoly_lem_8 a P _ ▸ e, (not_forall.1 (mt (Polynomial.zero_of_eval_zero _) o)).imp fun t n => eval_eq_of_mvpoly_lem_8 a P t ▸ n⟩
theorem aux_le_lem_8177 (R : ℕ) : {z : K | aux_sym_1701 R z}.ncard ≤ aux_sym_9569^[3] R := by
  have f := aux_sym_123.fin (d := R) (finite_Icc (-R : ℤ) R)
  have t := poly_le_lem_56 (f.image (Polynomial.map (algebraMap ℤ K)))
  have := aux_le_lem_4 R
  have s : {z : K | aux_sym_1701 R z} ⊆ aux_sym_676 (Polynomial.map (algebraMap ℤ K) '' aux_sym_123 R (Icc (-R : ℤ) R)) := fun z ⟨P, o, d, c, e⟩ =>
    ⟨_, ⟨P, ⟨d, fun i => abs_le.1 (c i)⟩, rfl⟩, (Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int).2 o,
      (Polynomial.eval_map_algebraMap P z).trans e⟩
  refine (ncard_le_ncard s t.1).trans ((t.2 R (by
      rintro _ ⟨P, p, rfl⟩; exact Polynomial.natDegree_map_le.trans p.1)).trans (aux_sym_611 ((ncard_image_le f).trans
        ((aux_le_lem_3779 (finite_Icc _ _) R).trans (aux_sym_32 (x := aux_sym_9569 R) ?_ (by nlinarith)))) (aux_sym_2349 2 R)))
  rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  have : 2 * R ≤ aux_sym_9569 R := by nlinarith
  omega
theorem aux_le_lem_5608 (c : aux_decl_368 K α ≤ R) : (aux_sym_7644 (K := K) R a).Finite ∧ (aux_sym_676 (K := K) (aux_sym_7644 R a)).ncard ≤ aux_sym_9569^[5] R := by
  obtain ⟨f, n⟩ := aux_lem_1816 (σ := AuxNs165.ι K α ⊕ Unit) (aux_lem_8175 (K := K) R) R
  exact ⟨f.image _, ((poly_le_lem_56 (f.image _)).2 R (by rintro _ ⟨P, p, rfl⟩; exact (aux_sym_7582 _ P).trans p.1)).trans (aux_sym_611
    ((ncard_image_le f).trans (n.trans (aux_sym_32 ((aux_le_lem_8177 R).trans (Nat.le_add_right _ 2)) ((aux_sym_32 (x := R) (by omega)
      (by rw [Fintype.card_sum]; exact add_le_add c (by simp))).trans ((aux_sym_2349 2 _).trans (Nat.le_add_right _ 2)))))) (aux_sym_2349 4 R))⟩
theorem aux_sym_62 (o : One (T.r w)) (l : 45 ≤ x) (c : aux_decl_368 K α < x) (z : K) :
    (z ∈ aux_sym_676 (aux_sym_7644 (ack 4 (ack 4 x)) a) ∨ ¬ {z' | Eqv T x w (a, z) w (a, z')}.Countable) ∧
      ∃ z' ∈ aux_sym_676 (aux_sym_7644 (ack 4 (ack 4 x)) a), Eqv T x w (a, z) w (a, z') := by
  have e : aux_sym_9569^[8] (aux_sym_9569^[8] (aux_sym_9569^[8] x)) ≤ ack 4 (ack 4 x) := (aux_le_lem_1168 24 x).trans (ack_mono_right 4 (le_trans (by omega) (aux_decl_362 le_rfl)))
  have y := aux_sym_2349 8 x
  by_cases h : z ∈ aux_sym_676 (aux_sym_7644 (aux_sym_9569^[8] x) a)
  · exact have := aux_subset_lem_40 ((aux_sym_2349 8 _).trans ((aux_sym_2349 8 _).trans e)) h; ⟨.inl this, z, this, fun _ _ _ _ => .rfl⟩
  obtain ⟨f, n⟩ := aux_le_lem_5608 a (c.le.trans y)
  obtain ⟨Y, aux_sym_2778, y2, z', h_step_28263, aux_sym_9215⟩ := o.aux_sym_10411 _ f z h
  have t : Y ⊆ {z' | Eqv T x w (a, z) w (a, z')} := fun z' m P Q p q => by
    have := aux_sym_2778 z' m _ ⟨_, aux_lem_26662 p q (by omega), rfl⟩
    rwa [eval_eq_of_mvpoly_lem_8, eval_eq_of_mvpoly_lem_8, aux_sym_4729.ev, aux_sym_4729.ev, map_sub, map_sub, ← o.sub, ← o.sub] at this
  refine ⟨.inr (mt (·.mono t) y2), z', aux_subset_lem_40 e ?_, t h_step_28263⟩
  generalize aux_sym_9569^[8] x = s at *
  have u := aux_sym_2349 8 s
  obtain ⟨m, b, rfl⟩ | ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, _, b, d⟩ := aux_sym_9215
  · have := (b.trans n).trans (aux_lem_25700 (show 5 ≤ 8 by omega) s)
    exact ⟨Polynomial.X - .C (m : K), ⟨_, aux_lem_26662 (R := aux_sym_9569^[8] s) (aux_sym_10128 (by omega) (.inr ())) (mvpoly_lem_295 (aux_lem_17504 (c := m)
      (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp [aux_sym_251]⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have r := aux_lem_8308 (σ := AuxNs165.ι K α ⊕ Unit) (by rw [Fintype.card_sum, Fintype.card_unit]; exact c.trans_le y) p q (by omega)
  refine ⟨_, ?_, d⟩
  obtain rfl | rfl := b
  · exact ⟨_, aux_sym_2248 (aux_lem_17191 r (by omega) _) (aux_lem_25700 (show 4 ≤ 8 by omega) (aux_sym_9569^[8] s)), by rw [mvpoly_eq_lem_166, map_mul]⟩
  · exact ⟨_, aux_lem_26662 (R := aux_sym_9569^[8] s) r (mvpoly_lem_295 (aux_lem_17504 (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp⟩
end aux_sym_4729.aux_sym_4970
