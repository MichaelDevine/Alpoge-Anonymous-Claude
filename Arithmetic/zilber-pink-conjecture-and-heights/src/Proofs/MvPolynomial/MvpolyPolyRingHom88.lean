import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly151
import Proofs.MvPolynomial.MvpolyPolyIdeal51
import Proofs.MvPolynomial.MvpolySubmoduleLe2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4729.AuxNs2420
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H aux_sym_6671.H.AuxNs6496
open aux_sym_3620 hiding aux_sym_2248
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800 aux_sym_5629 mvpoly_aeval_eq_lem_44 mem_of_mvpoly_lem_2

theorem aux_lem_1324 {j X a : ℕ} (h : Le j X a) : Le (j + 5) X (aux_sym_638 a) :=
  (Le.pow (j := j + 3) ((h.add (Le.aux_lem_283 (a := 2) (by decide))).mono (by omega)) (Le.aux_lem_283 (a := 3) (by decide))).aux_sym_224 (by
    unfold aux_sym_638; nlinarith [Nat.zero_le a, Nat.zero_le (a * a)])
theorem aux_decl_150 {X a : ℕ} (hX : aux_sym_3620.aux_sym_6058 X) (h : Le 99 X a := by
    repeat' first
      | exact aux_sym_3620.Le.aux_decl_256 le_rfl | exact aux_sym_3620.Le.aux_decl_256 (by assumption) | exact aux_sym_3620.Le.aux_lem_283 (by decide)
      | with_reducible apply aux_sym_4729.AuxNs2420.aux_lem_1324 | with_reducible apply aux_sym_3620.Le.pow | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.add | with_reducible apply aux_sym_3620.Le.aux_lem_357 | exact aux_sym_3620.Le.aux_decl_256 (by omega)) : a ≤ E 1 X :=
  aux_sym_10407 hX h
theorem aux_sym_10896 : aux_sym_9478 := fun j R _ h => (aux_le_lem_7764 (lt_ack_right 5 R).le j).trans (ack_le_ack (Nat.le_succ 5) (h.trans
  ((aux_le_lem_7764 (lt_ack_right 5 R).le 1).trans ((ack_succ_right_le_ack_succ_left 5 (R + 1)).trans (ack_mono_right 6 (lt_ack_right 6 R))))))
theorem aux_le_lem_2368 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) k R
theorem aux_eq_lem_6854 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_sym_1136 {X : ℕ} (h : aux_sym_3620.aux_sym_6058 X) : 9 ≤ X := le_trans (by norm_num) h

def aux_sym_360 (j X : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j X c ∧ aux_sym_1315 c f
namespace aux_sym_360
variable {j j' X a : ℕ} {f f' : ℕ → ℕ}
theorem const (a : ℕ) (h : a ≤ X := by omega) : aux_sym_360 0 X fun _ => a := ⟨a, .aux_decl_256 h, .const a⟩
theorem aux_decl_6 : aux_sym_360 0 X fun P => P := ⟨1, .aux_sym_373, .aux_decl_6⟩
theorem mul (h : aux_sym_360 j X f) (h' : aux_sym_360 j' X f') : aux_sym_360 (max j j' + 1) X fun P => f P * f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, (a.mono (le_max_left _ _)).add (c.mono (le_max_right _ _)), b.mul d⟩
theorem add (h : aux_sym_360 j X f) (h' : aux_sym_360 j' X f') : aux_sym_360 (max j j' + 1) X fun P => f P + f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, ((a.mono (le_max_left _ _)).max (c.mono (le_max_right _ _))).add .aux_sym_373, b.add d⟩
theorem pow (h : aux_sym_360 j X f) (n : ℕ) (l : n ≤ X := by omega) : aux_sym_360 (j + 1) X fun P => f P ^ n :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul (.aux_decl_256 l), b.pow n⟩
theorem aux_sym_638 (h : aux_sym_360 j X f) : aux_sym_360 (j + 2) X fun P => aux_sym_787.aux_sym_638 (f P) :=
  let ⟨_, a, b⟩ := h
  ⟨_, ((a.max (.aux_lem_283 (a := 2) (by decide))).add .aux_sym_373).mul (.aux_lem_283 (a := 3) (by decide)), fun P l => le_trans
    (by unfold aux_sym_787.aux_sym_638; nlinarith [Nat.zero_le (f P), Nat.zero_le (f P * f P)]) (((b.add (.const 2)).pow 3) P l)⟩
theorem ex (h : aux_sym_360 j X f) (hX : aux_sym_3620.aux_sym_6058 X) (l : j ≤ 99 := by decide) : ∀ P, 2 ≤ P → f P ≤ P ^ E 1 X := fun P p =>
  let ⟨_, a, b⟩ := h; (b P p).trans (Nat.pow_le_pow_right (by omega) (aux_sym_10407 hX (a.mono l)))
end aux_sym_360

variable {σ τ K L : Type} [Field K] [Field L] {T : σ → L} {a b : L} {X Y : ℕ} {f : MvPolynomial σ ℤ}
theorem mvpoly_lem_195 : aux_sym_787.AuxNs30 (0 : MvPolynomial σ ℤ) Y := by simpa using mvpoly_lem_190 (τ := σ) (Nat.zero_le _)
theorem mvpoly_lem_253 : aux_sym_787.AuxNs30 (1 : MvPolynomial σ ℤ) Y := by simpa using mvpoly_lem_190 (τ := σ) (n := 1) Nat.one_le_two_pow
theorem aux_lem_6345 {c : ℤ} (h : c.natAbs ≤ Y) : aux_sym_787.AuxNs30 (C c : MvPolynomial σ ℤ) Y := (aux_sym_4958.C c).mono (Nat.zero_le _) (by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h.trans Nat.lt_two_pow_self.le)
theorem sum_of_card_lem_2 {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, aux_sym_787.AuxNs30 (f i) Y) (c : s.card ≤ 2 ^ X) :
    aux_sym_787.AuxNs30 (∑ i ∈ s, f i) (X + Y) := fun t ρ u v => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i m => h i m t ρ u v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add 2, mul_assoc]
  exact mul_le_mul (aux_le_lem_4689 c) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left _ _)) (by positivity))
    (by positivity) (by positivity)
theorem prod_mem_lem_28 {ι : Type} {f : ι → MvPolynomial σ ℤ} (s : Finset ι) (h : ∀ i ∈ s, aux_sym_787.AuxNs30 (f i) Y) :
    aux_sym_787.AuxNs30 (∏ i ∈ s, f i) (s.card * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_253 (σ := σ) (Y := 0)
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.card_insert_of_notMem m, Nat.succ_mul, add_comm]
    exact aux_lem_8308 (h i (Finset.mem_insert_self _ _)) (ih fun j n => h j (Finset.mem_insert_of_mem n))
theorem aux_lem_27216 (e : σ → τ) (h : aux_sym_787.AuxNs30 f Y) : aux_sym_787.AuxNs30 (rename e f) Y := fun t ρ u v => aeval_rename e t f ▸ h _ ρ u fun _ => v _
theorem aux_lem_2140 {p q : Polynomial (MvPolynomial σ ℤ)} (h : mvpolyPolyCoeffDef_5 p X) (h' : mvpolyPolyCoeffDef_5 q Y) : mvpolyPolyCoeffDef_5 (p * q) (2 * (X + Y)) := by
  have d := Polynomial.natDegree_mul_le.trans (add_le_add h.2.1 h'.2.1)
  refine ⟨h.1.mul h'.1, by omega, fun k => ?_⟩
  obtain l | l := lt_or_ge (X + Y) k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact mvpoly_lem_195
  · rw [Polynomial.coeff_mul, two_mul]
    exact sum_of_card_lem_2 (fun i _ => aux_lem_8308 (h.2.2 _) (h'.2.2 _)) (by
      rw [Finset.Nat.card_antidiagonal]; exact (Nat.succ_le_succ l).trans Nat.lt_two_pow_self)
theorem aux_sym_10453.mono (h : aux_sym_10453 T a X) (l : X ≤ Y) : aux_sym_10453 T a Y := h.imp fun _ h => ⟨aux_lem_9130 h.1 l, h.2⟩
theorem aux_sym_10453.up (h : aux_sym_10453 T a X) (k : ℕ) : aux_sym_10453 T a (E k X) := h.mono (aux_le_lem_6896 k X)
theorem aux_sym_10453.aux_decl_318 (h : aux_sym_10453 T a X) : a ∈ aux_decl_700 T := let ⟨p, u, e⟩ := h; aux_iff_lem_1957.2 ⟨p, u.1, e⟩
theorem aeval_lem_75 (hX : aux_sym_3620.aux_sym_6058 X) (h : aux_sym_787.AuxNs30 f X) : aux_sym_10453 T (aeval T f) X := ⟨Polynomial.X - Polynomial.C f, ⟨Polynomial.monic_X_sub_C f,
  (Polynomial.natDegree_X_sub_C f).le.trans (by have := aux_sym_1136 hX; omega), fun k => by
    rcases k with _ | _ | k
    · intro t ρ u v; simpa using h t ρ u v
    · simpa using mvpoly_lem_253 (σ := σ) (Y := X)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_lem_195 (σ := σ) (Y := X)⟩, by simp [aux_sym_1037]⟩
theorem aux_lem_9651 (hX : aux_sym_3620.aux_sym_6058 X) (i : σ) : aux_sym_10453 T (T i) X := by
  simpa using aeval_lem_75 (T := T) hX (aux_sym_2248 (aux_sym_10128 i) (by have := aux_sym_1136 hX; omega))
theorem aux_lem_19612 (hX : aux_sym_3620.aux_sym_6058 X) : aux_sym_10453 T 0 X := by simpa using aeval_lem_75 (T := T) hX mvpoly_lem_195
theorem aux_lem_33357 (hX : aux_sym_3620.aux_sym_6058 X) {n : ℕ} (h : n ≤ X) : aux_sym_10453 T n X := by simpa using aeval_lem_75 (T := T) hX (aux_lem_6345 (c := n) h)
theorem aux_sym_10453.aux_sym_9758 {T' : τ → L} (h : aux_sym_10453 T a X) (e : σ → τ) (r : ∀ i, T' (e i) = T i) : aux_sym_10453 T' a X := by
  obtain ⟨p, u, z⟩ := h
  refine ⟨p.map (rename e).toRingHom, ⟨u.1.map _, Polynomial.natDegree_map_le.trans u.2.1, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]; exact aux_lem_27216 e (u.2.2 k)
  · rw [Polynomial.eval₂_map, ← z]; congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aux_sym_1037, r]
theorem lead (hX : aux_sym_3620.aux_sym_6058 X) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ X) (h : ∀ k, aux_sym_787.AuxNs30 (q.coeff k) X)
    (e : q.eval₂ (aux_sym_1037 T) a = 0) : aux_sym_10453 T (aux_sym_1037 T q.leadingCoeff * a) (E 1 X) := by
  obtain z | z := Nat.eq_zero_or_pos q.natDegree
  · rw [Polynomial.eq_C_of_natDegree_eq_zero z, Polynomial.eval₂_C] at e
    rw [Polynomial.leadingCoeff, z, e, zero_mul]; exact aux_lem_19612 (hX.E 1)
  refine ⟨q.integralNormalization, ⟨Polynomial.monic_integralNormalization (Polynomial.ne_zero_of_natDegree_gt z),
    (Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_integralNormalization).le.trans (d.trans (aux_le_lem_6896 1 X)), fun k => ?_⟩,
    by rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul z, e, mul_zero]⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  exacts [mvpoly_lem_253, aux_sym_2248 (aux_lem_8308 (h k) (aux_lem_19969 (h _) _)) (aux_decl_150 hX)]
theorem aux_sym_676 {p : Polynomial (MvPolynomial σ ℤ)} (h : mvpolyPolyCoeffDef_5 p X) (T : σ → L) :
    ∃ R : Finset L, R.card ≤ X ∧ ∀ b, b ∈ R ↔ p.eval₂ (aux_sym_1037 T) b = 0 := by
  classical
  exact ⟨(p.map (aux_sym_1037 T)).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans h.2.1)), fun b => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.1.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]⟩
theorem card_eval_eq_zero_of_finset_lem (s : Finset L) (h : ∀ a ∈ s, aux_sym_10453 T a X) : ∃ p, mvpolyPolyCoeffDef_5 p (4 ^ s.card * X) ∧ ∀ a ∈ s, p.eval₂ (aux_sym_1037 T) a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨Polynomial.monic_one, by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs; exacts [mvpoly_lem_253, mvpoly_lem_195]⟩, by simp⟩
  | insert a s m ih =>
    obtain ⟨p, u, e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, v, z⟩ := ih fun b n => h b (Finset.mem_insert_of_mem n)
    refine ⟨p * q, aux_lem_9130 (aux_lem_2140 u v) ?_, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [Polynomial.eval₂_mul, e, zero_mul],
      fun b n => by rw [Polynomial.eval₂_mul, z b n, mul_zero]⟩⟩
    rw [Finset.card_insert_of_notMem m, pow_succ]
    nlinarith [Nat.le_mul_of_pos_left X (pow_pos four_pos s.card)]

variable [Fintype σ] [CharZero K] [IsAlgClosed K] [CharZero L] [IsAlgClosed L]
theorem eval_eq_zero_of_mvpoly_poly_lem {x : σ → K} (hx : IsTranscendenceBasis ℚ x) (φ : aux_sym_4464 x →+* L) {w : τ → K} (hw : ∀ i, w i ∈ aux_sym_4464 x)
    {p : Polynomial (MvPolynomial τ ℤ)} (aux_sym_1403 : p.Monic) (e : p.eval₂ (aux_sym_1037 fun i => val φ (w i)) a = 0) :
    ∃ b ∈ aux_sym_4464 x, p.eval₂ (aux_sym_1037 w) b = 0 ∧ val φ b = a := by
  obtain ⟨b, h1, h2, h3⟩ := (AuxNs4558.aux_sym_284 σ K x hx L).2 φ (p.map (aux_sym_1037 w)) a (aux_sym_1403.map _) (coeff_mem_lem_57 _ hw p) (Eq.trans (by
    rw [aux_sym_1403.natDegree_map, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; exact congrArg (· * _) (aux_sym_10227 φ hw _)) e)
  exact ⟨b, h1, (Polynomial.eval_map _ _).symm.trans h2, h3⟩
theorem aux_lem_5333 (hT : IsTranscendenceBasis ℚ T) (h : aux_sym_1830 T a Y) (d : aux_sym_377 T a ≤ Y) : aux_sym_10453 T a ((Y + 1) * Y) := by
  obtain ⟨p, aux_sym_1403, n, e, c⟩ := AuxNs366.aux_lem_226 σ L T hT a h.1
  exact ⟨p, ⟨aux_sym_1403, n.le.trans (d.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), fun k => (c Y _ (aux_le_lem_8195 _) h k).mono
    (Nat.mul_le_mul_right _ (by omega)) (by rw [← pow_succ', ← pow_mul]; exact aux_le_lem_115 (Nat.mul_le_mul_left _ d))⟩,
    by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
theorem aux_sym_1110 : auxDef_768 := by
  intro σ τ L _ _ _ _ _ T w a X ν hX c h_step_5294 hν hw ⟨q, hq, e⟩
  replace hX : aux_sym_3620.aux_sym_6058 X := hX
  classical
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : σ → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := aux_lem_15288 ℚ (Fintype.card σ)
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, _, by
      convert (isTranscendenceBasis_equiv (Fintype.equivFin σ)).2 hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (AuxNs4558.aux_sym_284 σ K x hx L).1 T
  choose p hp aux_sym_2 using hw
  choose u u1 aux_sym_8753 aux_sym_10939 using fun i => eval_eq_zero_of_mvpoly_poly_lem hx φ (aux_sym_1568 x) (hp i).1 (a := ν * w i) (by rw [_root_.funext hφ]; exact aux_sym_2 i)
  have nu : ∀ i, (ν : K) * (u i / ν) = u i := fun i => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h_step_5294.ne')
  have aux_sym_7043 : ∀ i, u i / ν ∈ aux_sym_4464 x := fun i => aux_mem_lem_304 h_step_5294 (by rw [nu]; exact u1 i)
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := eval_eq_zero_of_mvpoly_poly_lem hx φ aux_sym_7043 hq.1 (a := a) (by
    rwa [show (fun i => val φ (u i / ν)) = w from _root_.funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 h_step_5294.ne') (by
      rw [← aux_sym_10939 i, ← aux_eq_lem_4 φ, ← aux_lem_585 φ (natCast_mem _ _) (aux_sym_7043 i), nu])])
  have z := of_eval_lem hx (aux_lem_9130 hq (aux_le_lem_2198 X)) h_step_5294 ((hν.trans (aux_le_lem_2198 X)).trans Nat.lt_two_pow_self.le) (fun i => by
    rw [nu]
    simpa using of_eval_lem hx (hp i) one_pos Nat.one_le_two_pow (fun i => by
      simpa using (aux_sym_9078.aux_sym_3096.aux_sym_4240.aux_sym_353 i).mono (show 1 ≤ X by omega) (aux_le_lem_8195 X)) (aux_sym_8753 i)) aux_sym_6691
  choose S s1 s2 using fun i => aux_sym_676 (hp i) x
  obtain ⟨R, r1, r2⟩ := aux_sym_1032 (T := x) (w := fun i => u i / ν) (W := (Finset.univ.biUnion S).image (· / ν)) (fun g i =>
    Finset.mem_image.2 ⟨g (u i), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (s2 i _).2 (by
      have := U.eval_eq_of_mvpoly_poly_lem (g : K →+* K) (p := p i) (u := x) (a := u i)
      rwa [aux_sym_8753, map_zero, show (fun i => (g : K →+* K) (x i)) = x from _root_.funext fun i => g.commutes ⟨_, aux_sym_2301 x i⟩] at this)⟩,
      by simp⟩) hq
  have d := (card_le_of_alg_hom_finset_lem_2 hx (a := ν ^ aux_sym_638 X * b) (R := R.image (ν ^ aux_sym_638 X * ·)) fun g => Finset.mem_image.2 ⟨_, r2 g b aux_sym_6691, by simp⟩).trans
    (Finset.card_image_le.trans (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans
      (Finset.card_biUnion_le_card_mul _ _ X fun i _ => s1 i)) _))))
  rw [Finset.card_univ] at d
  obtain ⟨P, p1, p2⟩ := (aux_lem_5333 hx (aux_lem_22566 z (Nat.le_add_right _ _)) (d.trans (Nat.le_add_left _ _))).mono (aux_decl_150 hX)
  have := AuxNs991.aux_lem_18375 φ (aux_sym_1568 x) (aux_mem_lem_2043 z.1) p2
  rw [_root_.funext hφ, aux_lem_585 φ (pow_mem (natCast_mem _ _) _) aux_sym_8407, aux_lem_531 φ (natCast_mem _ _), aux_eq_lem_4, aux_sym_5404] at this
  exact ⟨P, p1, this⟩
section
variable (hX : aux_sym_3620.aux_sym_6058 X)
include hX
theorem aux_sym_10453.aux_sym_79 [Fintype τ] {w : τ → L} (h : aux_sym_10453 w a X) (c : Fintype.card τ ≤ X) (hw : ∀ i, aux_sym_10453 T (w i) X) : aux_sym_10453 T a (E 1 X) := by
  simpa using aux_sym_1110 σ τ L T w a X 1 hX c one_pos (by have := aux_sym_1136 hX; omega) (by simpa using hw) h
theorem aux_sym_105 (h : aux_sym_10453 T a X) (h' : aux_sym_10453 T b X) {f : MvPolynomial Bool ℤ} (p : aux_sym_787.AuxNs30 f X) : aux_sym_10453 T (aeval (cond · a b) f) (E 1 X) :=
  (aeval_lem_75 hX p).aux_sym_79 hX (by have := aux_sym_1136 hX; rw [Fintype.card_bool]; omega) (Bool.forall_bool.2 ⟨h', h⟩)
theorem aux_sym_10453.mul (h : aux_sym_10453 T a X) (h' : aux_sym_10453 T b X) : aux_sym_10453 T (a * b) (E 1 X) := by
  simpa using aux_sym_105 hX h h' (aux_sym_2248 (aux_lem_8308 (aux_sym_10128 true) (aux_sym_10128 false)) (by have := aux_sym_1136 hX; omega))
theorem aux_sym_10453.aux_sym_60 (h : aux_sym_10453 T a X) (h' : aux_sym_10453 T b X) : aux_sym_10453 T (a - b) (E 1 X) := by
  simpa using aux_sym_105 hX h h' (aux_sym_2248 (aux_lem_26662 (aux_sym_10128 true) (aux_sym_10128 false)) (by have := aux_sym_1136 hX; omega))
theorem aux_sym_10453.aux_sym_378 (h : aux_sym_10453 T a X) (h' : aux_sym_10453 T b X) (c d : ℤ) (u : c.natAbs ≤ X) (v : d.natAbs ≤ X) : aux_sym_10453 T (c * a - d * b) (E 1 (E 1 X)) := by
  simpa using aux_sym_105 (hX.E 1) (h.up 1) (h'.up 1) (aux_sym_2248 (aux_lem_26662 (aux_lem_8308 (aux_lem_6345 u) (aux_sym_10128 true)) (aux_lem_8308 (aux_lem_6345 v) (aux_sym_10128 false))) (aux_decl_150 hX))
theorem aux_sym_148 (s : Finset L) (c : s.card ≤ X) (h : ∀ a ∈ s, aux_sym_10453 T a X) :
    ∃ F, F ≠ 0 ∧ aux_sym_787.AuxNs30 F (E 1 X) ∧ ∀ a ∈ s, aux_sym_10453 T (aux_sym_1037 T F / a) (E 1 (E 1 X)) := by
  classical
  choose! F aux_sym_849 aux_sym_5369 aux_sym_4354 using fun a (m : a ∈ s) => show ∃ F, F ≠ 0 ∧ aux_sym_787.AuxNs30 F X ∧ aux_sym_10453 T (aux_sym_1037 T F / a) (E 1 X) by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, mvpoly_lem_253, by rw [div_zero]; exact aux_lem_19612 (hX.E 1)⟩
    obtain ⟨p, u, e⟩ := h a m
    have := invertibleOfNonzero a0
    have v : ∀ k, aux_sym_787.AuxNs30 (p.reverse.coeff k) X := fun k => by rw [Polynomial.coeff_reverse]; exact u.2.2 _
    exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 (Polynomial.reverse_eq_zero.not.2 u.1.ne_zero), v _, by
      rw [div_eq_mul_inv, ← invOf_eq_inv]
      exact lead hX ((Polynomial.reverse_natDegree_le p).trans u.2.1) v ((Polynomial.eval₂_reverse_eq_zero_iff _ a p).2 e)⟩
  refine ⟨∏ a ∈ s, F a, Finset.prod_ne_zero_iff.2 aux_sym_849, aux_sym_2248 (prod_mem_lem_28 s aux_sym_5369) (aux_decl_150 hX), fun a m => ?_⟩
  have := (Finset.card_erase_le (a := a)).trans c
  rw [← Finset.mul_prod_erase s F m, map_mul, mul_div_right_comm]
  exact (aux_sym_4354 a m).mul (hX.E 1) (aeval_lem_75 (hX.E 1) (aux_sym_2248 (prod_mem_lem_28 _ fun b n => aux_sym_5369 b (Finset.mem_of_mem_erase n)) (aux_decl_150 hX)))
theorem eval_eq_zero_of_card_lem {ι : Type} [Fintype ι] {a : ι → L} (c : Fintype.card ι ≤ X) (h : ∀ i, aux_sym_10453 T (a i) X) :
    ∃ p, mvpolyPolyCoeffDef_5 p (E 1 X) ∧ ∀ i, p.eval₂ (aux_sym_1037 T) (a i) = 0 := by
  classical
  obtain ⟨p, u, e⟩ := card_eval_eq_zero_of_finset_lem (Finset.univ.image a) (Finset.forall_mem_image.2 fun i _ => h i)
  have := (Finset.card_image_le (s := Finset.univ) (f := a)).trans c
  exact ⟨p, aux_lem_9130 u (aux_decl_150 hX), fun i => e _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
end
theorem aux_sym_2804 : AuxNs6120 := fun _ _ _ _ _ _ _ _ hX => ⟨fun _ _ => lead hX, fun s c h =>
  ⟨(card_eval_eq_zero_of_finset_lem s h).imp fun _ u => ⟨aux_lem_9130 u.1 (aux_decl_150 hX), u.2⟩, aux_sym_148 hX s c h⟩⟩

end aux_sym_4729.AuxNs2420
