import Proofs.MvPolynomial.MvpolyPolyMatrix253
import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.MvPolynomial.MvpolyComplexDerivEq3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7188.aux_sym_8736
open Matrix MvPolynomial aux_sym_6671.aux_sym_7188.K
open W (aux_sym_1830 AuxNs79 AuxNs2084 aux_decl_190 aux_decl_266 aux_decl_357)
open aux_sym_6671.aux_sym_2639.aux_sym_4937 (aux_eq_lem_10476)
variable {D : AuxStruct54} {M w d d' : ℕ} {S : Set (aux_sym_3583 D.n ℝ)} {t f g : aux_sym_3583 D.n ℝ → ℂ} {B B' V : ℝ}

variable (M w d S t f B) in
def AuxNs367 : Prop := D.AuxStruct153 M (w * d) f ∧ ∀ y ∈ S, aux_sym_1830 B (t y ^ d * f y)
theorem AuxNs367.mono (h : AuxNs367 M w d S t f B) (l : B ≤ B') : AuxNs367 M w d S t f B' := ⟨h.1, fun y m => W.aux_sym_3091.mono (h.2 y m) l⟩
theorem AuxNs367.aux_sym_191 (h : AuxNs367 M w d S t f B) : AuxNs367 M w d S t (fun y => (-1) ^ 1 * f y) B :=
  ⟨of_complex_lem_757 _ h.1, fun y m => by rw [mul_left_comm]; exact W.aux_sym_3091.aux_sym_6061 (h.2 y m) 1⟩
theorem AuxNs367.aux_decl_100 {ι : Type} [Fintype ι] {F : ι → aux_sym_3583 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i, AuxNs367 M w (a i) S t (F i) B) :
    AuxNs367 M w (∑ i, a i) S t (fun y => ∏ i, F i y) (Fintype.card ι * B) :=
  ⟨by rw [Finset.mul_sum]; exact of_complex_lem_914 _ fun i _ => (h i).1, fun y m => by
    have := W.aux_sym_3091.aux_decl_100 Finset.univ _ (fun _ => B) fun i _ => (h i).2 y m
    rwa [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this⟩
theorem AuxNs367.pow (h : AuxNs367 M w d S t f B) (n : ℕ) : AuxNs367 M w (n * d) S t (fun y => f y ^ n) (n * B) :=
  ⟨by rw [mul_left_comm]; exact aux_sym_7250 h.1 n, fun y m => by rw [pow_mul', ← mul_pow]; exact W.aux_sym_3091.pow (h.2 y m) n⟩
theorem AuxNs367.det {n : ℕ} {F : Fin n → Fin n → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i j, AuxNs367 M w d S t (F i j) B) :
    AuxNs367 M w (n * d) S t (fun y => (of fun i j => F i j y).det) (n * (B + n)) := by
  refine ⟨?_, fun y m => ?_⟩
  · simp only [det_apply', of_apply]
    refine sum_of_finset_lem_4 _ fun σ _ => of_complex_lem_757 _ ?_
    have := of_complex_lem_914 Finset.univ fun i _ => (h (σ i) i).1
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm] at this
  · have := W.aux_sym_3091.det (t y ^ d • of fun i j => F i j y) fun i j => (h i j).2 y m
    rwa [det_smul, Fintype.card_fin, ← pow_mul'] at this
variable {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ}
variable (β f) in
def aux_sym_3864 (y : aux_sym_3583 D.n ℝ) : Fin (aux_decl_190 D + 1) → ℂ := Fin.cons (f y) fun i => aux_decl_266 D (β i) f y
variable (c : AuxStruct245 D β cd) {r Δ Q Z n : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (E : AuxNs79 D M w z Δ) (aux_sym_3644 : AuxNs2084 D M Q S)
  (ht : ∀ y ∈ S, t y ≠ 0 ∧ ∀ i, aux_sym_1830 V (t y * z y i)) {Δ' : ℕ} (hΔ : Δ * M ^ D.n ^ 2 * w ^ aux_decl_190 D ≤ Δ')
  (aux_sym_5944 : (aux_decl_190 D + 1) * (Δ' * (aux_decl_190 D + 1) ^ aux_decl_190 D * 1) ≤ Z) (hQ : w * Z ≤ Q) (aux_sym_1421 : Z ≤ V) (en : aux_decl_190 D ≤ n)
  {I : Fin (aux_decl_190 D + 1) → Fin r} (hI : aux_decl_357 D β (fun x => z x ∘ I) D.y₀ ≠ 0)
include c E aux_sym_3644 ht hΔ aux_sym_5944 hQ aux_sym_1421 en hI
omit hI in
theorem sum_lem_72 {v : aux_sym_3583 D.n ℝ → Option (Fin (aux_decl_190 D + 1)) → ℂ} (aux_sym_6865 : ∀ o, D.AuxStruct153 M (w * 1) (v · o)) (aux_sym_6589 : ∀ y ∈ S, ∀ o, aux_sym_1830 V (t y * v y o))
    (hI : aux_decl_357 D β (fun x i => v x (some i)) D.y₀ ≠ 0) (hw : D.aux_sym_8435 (aux_decl_357 D β fun x i => v x (some i))) : ∃ d ≤ Z,
    ∃ p : Option (Fin (aux_decl_190 D + 1)) → aux_sym_3583 D.n ℝ → ℂ, (∀ o, AuxNs367 M w d S t (p o) (aux_sym_8407 (n + 2) V)) ∧ (∃ y ∈ D.X, p none y ≠ 0) ∧
      ∀ y ∈ D.X, p none y • aux_sym_3864 (v · none) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • aux_sym_3864 (v · (some i)) β y := by
  classical
  obtain ⟨-, M0, -, aux_sym_6643, -⟩ := E.pos
  have m0 := aux_sym_10665.P.aux_sym_4150 (D := D)
  have aux_sym_10448 := c.aux_sym_10448 E M0 aux_sym_6643 (wt := 1) (u := v) aux_sym_6865 aux_sym_3644 hQ (B := V) (fun y m => ⟨t y, (ht y m).1, fun o => by
    rw [Pi.one_apply, pow_one]; exact aux_sym_6589 y m o⟩) hΔ
  have e1 : (fun o : Option (Fin (aux_decl_190 D + 1)) => o.elim 1 fun _ => 1) = (1 : Option (Fin (aux_decl_190 D + 1)) → ℕ) := _root_.funext fun o => by cases o <;> rfl
  obtain ⟨F₀, a1, a2, -, a3⟩ := W.AuxNs3346.aux_decl_297 aux_sym_10448.deg 1 X fun o => by rw [congrFun e1 o]; exact isWeightedHomogeneous_X ℂ 1 o
  rw [e1] at a2
  rw [aeval_X_left_apply] at a3
  have ex : ∃ δ, δ ≤ Z ∧ ∃ F : MvPolynomial (Option (Fin (aux_decl_190 D + 1))) ℂ, F ≠ 0 ∧ F.IsHomogeneous δ ∧
      ∀ y ∈ D.X, eval (v y) F = 0 := ⟨_, aux_sym_5944, F₀, a1, a2, fun y hy => Polynomial.C_eq_zero.1
        ((mul_eq_zero.1 ((W.AuxNs3346.poly_eq_of_mvpoly_lem_9 D.X 1 v a2 ⟨y, hy⟩).symm.trans (congrFun a3 ⟨y, hy⟩))).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))⟩
  obtain ⟨aux_sym_5989, F, h_step_50005, aux_sym_6691, h_step_37139⟩ := Nat.find_spec ex
  have aux_sym_6281 := fun δ => Nat.find_min ex (m := δ)
  generalize Nat.find ex = δ at aux_sym_5989 aux_sym_6691 aux_sym_6281
  obtain ⟨G, aux_sym_6713, g1, g2⟩ := mvpoly_complex_ne_zero_of_card_lem_3 (S := S) (x := fun y => t y • v y) (s := n + 2)
    aux_sym_6589 h_step_50005 aux_sym_6691 (fun y m => by rw [aux_eq_lem_10476 aux_sym_6691, h_step_37139 y (aux_sym_3644.1 m), mul_zero]) ((Nat.cast_le.2 aux_sym_5989).trans aux_sym_1421)
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have aux_sym_8244 := aux_sym_3644.2 _ ((Nat.mul_le_mul_left w aux_sym_5989).trans hQ) _ (eval_of_mvpoly_complex_lem (wt := 1) (u := v) aux_sym_6865 g1) fun y m =>
    (mul_eq_zero.1 ((aux_eq_lem_10476 g1 (t y) (v y)).symm.trans (g2 y m).1)).resolve_left (pow_ne_zero _ (ht y m).1)
  have aux_sym_6313 := fun o => eval_of_mvpoly_complex_lem (wt := 1) (u := v) aux_sym_6865 (g1.pderiv (i := o))
  have aux_sym_538 := g1.sum_X_mul_pderiv
  have k : ∀ y ∈ D.X, eval (v y) (pderiv none G) • aux_sym_3864 (v · none) β y =
      ∑ i, ((-1) ^ 1 * eval (v y) (pderiv (some i) G)) • aux_sym_3864 (v · (some i)) β y := fun y hy => by
    simp only [pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero]
    refine (Fintype.sum_option fun o => eval (v y) (pderiv o G) • aux_sym_3864 (v · o) β y).symm.trans
      (_root_.funext fun a => (Finset.sum_apply _ _ _).trans (Fin.cases ?_ (fun a => ?_) a))
    · have := congrArg (eval (v y)) aux_sym_538
      rw [map_nsmul, aux_sym_8244 y hy, smul_zero, map_sum] at this
      exact (Finset.sum_congr rfl fun o _ => by rw [map_mul, eval_X]; exact mul_comm _ _).trans this
    · exact (c.mvpoly_eval_eq_of_complex_lem_17 (u := v) (fun o => (aux_sym_6865 o).1.1) G hy a).symm.trans ((c.aux_eq_lem_3894 (f := fun x => eval (v x) G) (g := fun _ => 0) aux_sym_8244 hy a).trans
        (deriv_const (0 : ℂ) (0 : ℂ)))
  refine ⟨δ - 1, tsub_le_self.trans aux_sym_5989, fun o y => eval (v y) (pderiv o G), fun o => ⟨aux_sym_6313 o, fun y m => by
    rw [← aux_eq_lem_10476 g1.pderiv]; exact (g2 y m).2 o⟩, by_contra fun z0 => ?_, k⟩
  have d0 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨a, rfl⟩ : ∃ a, G = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 g1)⟩
    exact aux_sym_6713 (by rw [(eval_C a).symm.trans (aux_sym_8244 _ m0), map_zero])
  have aux_sym_7014 : ∀ y ∈ D.X, eval (v y) (pderiv none G) = 0 := fun y hy => by_contra fun n => z0 ⟨y, hy, n⟩
  refine aux_sym_6713 ((smul_eq_zero.1 (aux_sym_538.symm.trans (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (by_contra fun n =>
    aux_sym_6281 (δ - 1) (by omega) ⟨tsub_le_self.trans aux_sym_5989, _, n, g1.pderiv, ?_⟩)))).resolve_left d0)
  obtain _ | i := o
  · exact aux_sym_7014
  refine (c.aux_sym_10829 (aux_sym_6313 _).1.1 hw fun y hy => mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => ?_)).resolve_right fun q => hI (q _ m0)
  have := k y hy
  rw [aux_sym_7014 y hy, zero_smul] at this
  exact (mul_eq_zero.1 (congrFun (eq_zero_of_vecMul_eq_zero (M := of fun i => aux_sym_3864 (v · (some i)) β y)
    (v := fun i => (-1) ^ 1 * eval (v y) (pderiv (some i) G)) n ((vecMul_eq_sum _ _).trans this.symm)) i)).resolve_left (by simp)

theorem row (hw : D.aux_sym_8435 (aux_decl_357 D β fun x => z x ∘ I)) (j : Fin r) : ∃ d ≤ Z, ∃ p : Option (Fin (aux_decl_190 D + 1)) → aux_sym_3583 D.n ℝ → ℂ, (∀ o, AuxNs367 M w d S t (p o) (aux_sym_8407 (n + 2) V)) ∧
    (∃ y ∈ D.X, p none y ≠ 0) ∧ ∀ y ∈ D.X, p none y • aux_sym_3864 (z · j) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • aux_sym_3864 (z · (I i)) β y :=
  sum_lem_72 c E aux_sym_3644 ht hΔ aux_sym_5944 hQ aux_sym_1421 en (v := fun y o => z y (o.elim j I)) (fun o => by rw [mul_one]; exact E.aux_sym_4243 _) (fun y m _ => (ht y m).2 _) hI hw

theorem aux_sym_187 (rZ : r ≤ Z) (eZ : aux_decl_190 D + 1 ≤ Z) (hw : ∀ J, D.aux_sym_8435 (aux_decl_357 D β fun x => z x ∘ J)) : ∃ d ≤ Z * (Z * Z),
    ∃ G : (Fin (aux_decl_190 D + 1) → Fin r) → aux_sym_3583 D.n ℝ → ℂ, (∀ J, AuxNs367 M w d S t (G J) (V * (V * aux_sym_8407 (n + 2) V + V))) ∧ (∃ y ∈ D.X, G I y ≠ 0) ∧
      ∀ J J', ∀ y ∈ D.X, G J y * aux_decl_357 D β (fun x => z x ∘ J') y = G J' y * aux_decl_357 D β (fun x => z x ∘ J) y := by
  classical
  choose d aux_sym_5989 p p1 p2 aux_sym_838 using row c E aux_sym_3644 ht hΔ aux_sym_5944 hQ aux_sym_1421 en hI (hw I)
  have aux_sym_1489 : 0 ≤ V := Z.cast_nonneg.trans aux_sym_1421
  have aux_sym_3389 : 0 ≤ aux_sym_8407 (n + 2) V := by unfold aux_sym_8407; positivity
  have aux_sym_10544 : ((aux_decl_190 D + 1 : ℕ) : ℝ) ≤ V := (Nat.cast_le.2 eZ).trans aux_sym_1421
  obtain ⟨A, a1, a2⟩ : ∃ A : Fin r → Fin (aux_decl_190 D + 1) → aux_sym_3583 D.n ℝ → ℂ, (∀ j i, AuxNs367 M w (∑ j, d j) S t (A j i) (V * aux_sym_8407 (n + 2) V)) ∧
      ∀ y ∈ D.X, ∀ j, (∏ j, p j none y) • aux_sym_3864 (z · j) β y = ∑ i, A j i y • aux_sym_3864 (z · (I i)) β y := by
    refine ⟨fun j i y => ∏ l, (if l = j then fun y => (-1) ^ 1 * p l (some i) y else p l none) y, fun j i => (AuxNs367.aux_decl_100 fun l => by
      split_ifs; exacts [(p1 l _).aux_sym_191, p1 l _]).mono (mul_le_mul_of_nonneg_right (by
        rw [Fintype.card_fin]; exact (Nat.cast_le.2 rZ).trans aux_sym_1421) aux_sym_3389), fun y hy j => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, aux_sym_838 j y hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), if_pos rfl, smul_smul]
    exact congrArg (fun u => (u * _) • _) (Finset.prod_congr rfl fun l h => by rw [if_neg (Finset.ne_of_mem_erase h)])
  have aux_sym_6872 := fun J : Fin (aux_decl_190 D + 1) → Fin r => AuxNs367.det fun a i => a1 (J a) i
  have k : ∀ J : Fin (aux_decl_190 D + 1) → Fin r, ∀ y ∈ D.X, (∏ j, p j none y) ^ (aux_decl_190 D + 1) * aux_decl_357 D β (fun x => z x ∘ J) y =
      (of fun a i => A (J a) i y).det * aux_decl_357 D β (fun x => z x ∘ I) y := fun J y hy => by
    have : (∏ j, p j none y) • (of fun a => aux_sym_3864 (z · (J a)) β y) = (of fun a i => A (J a) i y) * of fun i => aux_sym_3864 (z · (I i)) β y :=
      Matrix.ext fun a b => (congrFun (a2 y hy (J a)) b).trans (Finset.sum_apply _ _ _)
    have := congrArg det this
    rwa [det_smul, det_mul, Fintype.card_fin] at this
  refine ⟨_, Nat.mul_le_mul eZ ((Finset.sum_le_card_nsmul _ _ Z fun j _ => aux_sym_5989 j).trans (by
    rw [Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right Z rZ)), _, fun J => (aux_sym_6872 J).mono (by gcongr), ?_,
      fun J J' y hy => sub_eq_zero.1 ((c.aux_sym_10829 (f := fun y => (of fun a i => A (J a) i y).det * aux_decl_357 D β (fun x => z x ∘ J') y -
        (of fun a i => A (J' a) i y).det * aux_decl_357 D β (fun x => z x ∘ J) y) ((aux_decl_241 D).sub_mem ((aux_decl_241 D).mul_mem (aux_sym_6872 J).1.1.1 (hw J'))
          ((aux_decl_241 D).mul_mem (aux_sym_6872 J').1.1.1 (hw J))) (hw I) fun y hy => by
            linear_combination aux_decl_357 D β (fun x => z x ∘ J) y * k J' y hy - aux_decl_357 D β (fun x => z x ∘ J') y * k J y hy).resolve_right
              (fun q => hI (q _ aux_sym_10665.P.aux_sym_4150)) y hy)⟩
  obtain ⟨y, hy, v⟩ := c.aux_sym_9042 (fun o : Option (Fin r) => o.elim (aux_decl_357 D β fun x => z x ∘ I) fun j => p j none) fun o => by
    cases o; exacts [hw I, (p1 _ _).1.1.1]
  exact ⟨y, hy, left_ne_zero_of_mul ((k I y hy).symm.trans_ne (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ q =>
    let ⟨x, hx, n⟩ := p2 j; n (v (some j) q x hx))) fun q => hI (v none q _ aux_sym_10665.P.aux_sym_4150)))⟩

end aux_sym_6671.aux_sym_7188.aux_sym_8736
