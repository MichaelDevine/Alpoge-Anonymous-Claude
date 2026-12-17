import Proofs.Derivation.DerivationMvpolyAlgHom2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank7
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs MvPolynomial AuxNs604
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def aux_sym_207 (K : Type) [Field K] (de B : ℕ) : Prop :=
  ∀ (f : AuxNs2124 K de) (T : Finset (Option K)), (∀ x ∈ T, optionDef_91 f x) → T.card ≤ B
omit [NumberField K] in
theorem aux_sym_860 {de B : ℕ} (pp : aux_sym_207 K de B) (f : AuxNs2124 K de) {A : Set (Option K)} (hA : A.Finite)
    (h : ∀ x ∈ A, ∃ x' ∈ A, ∃ c : K, f.aux_sym_47 (aux_sym_8458 x) = c • aux_sym_8458 x') (V : Finset (aux_sym_7932 K))
    (hV : ∀ c ∈ V, ∃ a, some a ∈ A ∧ algebraMap K _ a = c) : V.card ≤ B := by
  classical
  choose! g g1 c g2 using h
  have c0 : ∀ x ∈ A, c x ≠ 0 := fun x hx e => by
    have h1 := g2 x hx
    rw [e, zero_smul] at h1
    have h2 : ∀ F, eval (aux_sym_8458 x) F = 0 → aeval (up (aux_sym_8458 x)) F = 0 := fun F s =>
      (aeval_eq_of_mvpoly_alg_hom_lem_9 (Algebra.ofId K (aux_sym_7932 K)) _ F).symm.trans ((map_eq_zero _).2 s)
    refine (f.aux_sym_5360 (up (aux_sym_8458 x)) fun s => ?_).elim (· (h2 _ (congrFun h1 0))) (· (h2 _ (congrFun h1 1)))
    rcases x with _ | x
    exacts [one_ne_zero ((map_eq_zero _).1 (congrFun s 0)), one_ne_zero ((map_eq_zero _).1 (congrFun s 1))]
  have it : ∀ x ∈ A, ∀ n, g^[n] x ∈ A ∧ ∃ s : K, s ≠ 0 ∧ f.aux_sym_47^[n] (aux_sym_8458 x) = s • aux_sym_8458 (g^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact ⟨hx, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a, s, s0, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨g1 _ a, s ^ de * c _, mul_ne_zero (pow_ne_zero _ s0) (c0 _ a), ?_⟩
      rw [mul_smul, ← g2 _ a]
      exact _root_.funext (Fin.forall_fin_two.2 ⟨aeval_eq_lem_68 f.fld_1286 s _, aeval_eq_lem_68 f.fld_449 s _⟩)
  choose! a a1 a2 using hV
  rw [← Finset.card_image_of_injOn (f := fun c => some (a c)) (s := V) fun c hc c' hc' e => by
    rw [← a2 c hc, Option.some.inj e, a2 c' hc']]
  refine pp f _ fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨m, n, lt, e⟩ := hA.exists_lt_map_eq_of_forall_mem fun n => (it _ (a1 b hb) n).1
  obtain ⟨s, s0, e1⟩ := (it _ (a1 b hb) m).2
  obtain ⟨t, t0, e2⟩ := (it _ (a1 b hb) n).2
  exact ⟨m, n, lt, t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [e1, e2, e, mul_smul, inv_smul_smul₀ s0]⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
theorem aux_exists_lem_536 (P : aux_sym_3628 k 2) (O : aux_sym_9762 k P.Φ) : ∃ x, aux_sym_567 O x :=
  let ⟨_, h⟩ := exists_of_finset_lem_2 {O}
  (aux_sym_308 P (Finset.notMem_singleton.1 h)).imp fun _ e => e.1
theorem aux_eq_lem_10799 (P : aux_sym_3628 k 2) (O : aux_sym_9762 k P.Φ) (l : ℕ) (h : 1 - (l : ℤ) < aux_sym_4076 k P.Φ) : ∃ a, aux_sym_8954 O a ∧ O.aux_sym_61 a = -l :=
  let ⟨_, hx⟩ := aux_exists_lem_536 P O
  by_contra fun n => (aux_sym_10411 hx fun a _ r e => n ⟨a, r, e⟩).not_gt h
def aux_sym_1491 (P : aux_sym_3628 k 2) : Prop := ∀ (O : aux_sym_9762 k P.Φ) a, aux_sym_8954 O a → O.aux_sym_61 a ≠ -1
theorem aux_eq_lem_14586 {P : aux_sym_3628 k 2} (h : ¬ aux_sym_1491 P) : aux_sym_4076 k P.Φ = 2 := by
  by_contra n
  exact h fun O a r e => n (aux_eq_lem_16386 ⟨r, by omega, fun _ _ _ => by omega⟩ e)
theorem aux_eq_lem_8455 {P : aux_sym_3628 k 2} (h : ¬ aux_sym_1491 P) (O : aux_sym_9762 k P.Φ) : ∃ x, aux_sym_567 O x ∧ O.aux_sym_61 x = -1 :=
  let ⟨a, r, e⟩ := aux_eq_lem_10799 P O 1 (by rw [aux_eq_lem_14586 h]; norm_num)
  ⟨a, ⟨r, by omega, fun _ _ _ => by omega⟩, e⟩
theorem aux_eq_zero_lem_1637 {P : aux_sym_3628 k 2} (h : ¬ aux_sym_1491 P) {v₀ v₁ : aux_sym_9762 k P.Φ} (ne : v₀ ≠ v₁) : ∃ u, aux_sym_567 v₁ u ∧ v₁.aux_sym_61 u = -1 ∧
    v₀.aux_sym_61 u = 1 ∧ ∀ v, v ≠ v₀ → v ≠ v₁ → v.aux_sym_61 u = 0 := by
  classical
  obtain ⟨x, h1, h2⟩ := aux_eq_lem_8455 h v₁
  obtain ⟨c, hc⟩ := v₀.aux_lem_9818 (h1.reg _ ne)
  obtain ⟨a1, a2, a0⟩ := h1.aux_sym_60 c
  obtain ⟨T, t1, t2⟩ := finset_sum_lem_13 (k := k) (x - algebraMap k _ c)
  rw [v₀.aux_iff_lem_29 a0] at hc
  rw [a1.reg.aux_lem_15331, a2, h2] at t2
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v₀).2 hc)
  refine ⟨_, a1, a2.trans h2, by omega, fun v b b' => ((aux_lem_1161 v le_rfl).1 (a1.reg v b')).eq_or_lt.elim Eq.symm fun l => ?_⟩
  have := Finset.add_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 l) ((t1 v₀).2 hc) b
  omega
theorem aux_sym_5767 {P : aux_sym_3628 k 2} (n : aux_sym_1491 P) {O : aux_sym_9762 k P.Φ} {x y : P.Φ} {p q r : k} (hx : aux_sym_567 O x) (h2 : O.aux_sym_61 x = -2)
    (h3 : O.aux_sym_61 y = -3) (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (a : k)
    (aux_sym_7014 : a ^ 3 + p * a ^ 2 + q * a + r = 0) : 3 * a ^ 2 + 2 * p * a + q ≠ 0 := fun aux_sym_619 => by
  have aux_sym_3129 : y ≠ 0 := fun e => by simp [e] at h3
  have aux_sym_10725 := congrArg (algebraMap k P.Φ) aux_sym_7014
  have aux_sym_8426 := congrArg (algebraMap k P.Φ) aux_sym_619
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at aux_sym_10725 aux_sym_8426
  obtain ⟨-, aux_sym_5471, aux_sym_2679⟩ := hx.aux_sym_60 a
  have id : (y / (x - algebraMap k P.Φ a)) ^ 2 = x - algebraMap k P.Φ (-p - 2 * a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 aux_sym_2679)]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination e + aux_sym_10725 + (x - algebraMap k P.Φ a) * aux_sym_8426
  refine n O (y / (x - algebraMap k P.Φ a)) (fun u hu => (aux_lem_1161 u le_rfl).2 ?_) (by rw [O.aux_eq_lem_10546 aux_sym_3129 aux_sym_2679]; omega)
  have := (aux_lem_1161 u le_rfl).1 ((hx.aux_sym_60 (-p - 2 * a)).1.reg u hu)
  rw [← id, u.aux_lem_108] at this
  omega
theorem aux_lem_24965 {Φ : Type} [Field Φ] [Algebra k Φ] [AuxNs699 k Φ] {a b : Φ} (O : aux_sym_9762 k Φ) (a0 : a ≠ 0) (aux_sym_3389 : b ≠ 0)
    (h : ∀ v, v ≠ O → v.aux_sym_61 a = v.aux_sym_61 b) : ∃ c : k, c ≠ 0 ∧ a = algebraMap k Φ c * b := by
  have h1 : aux_sym_8954 O (a / b) := fun v aux_sym_6589 => (aux_lem_1161 v le_rfl).2 (by rw [v.aux_eq_lem_10546 a0 aux_sym_3389, h v aux_sym_6589, sub_self])
  have h2 := aux_sym_8954.le (O := O) (a := b / a) fun v aux_sym_6589 => (aux_lem_1161 v le_rfl).2 (by rw [v.aux_eq_lem_10546 aux_sym_3389 a0, h v aux_sym_6589, sub_self])
  obtain ⟨c, e⟩ := h1.const (by rw [O.aux_eq_lem_10546 aux_sym_3389 a0] at h2; rw [O.aux_eq_lem_10546 a0 aux_sym_3389]; omega)
  exact ⟨c, fun s => div_ne_zero a0 aux_sym_3389 (by rw [e, s, map_zero]), by rw [← e, div_mul_cancel₀ _ aux_sym_3389]⟩
end

variable {P P' : aux_sym_3628 (aux_sym_7932 K) 2} {f : AuxNs.aux_sym_328 (aux_sym_7932 K) 2}
theorem aux_sym_34.aux_decl_305 {O : aux_sym_9762 (aux_sym_7932 K) P.Φ} (hO : aux_sym_34 P O) {σ : aux_sym_7932 K ≃ₐ[K] aux_sym_7932 K} {τ : P.Φ →+* P.Φ} (t : aux_sym_6157 P σ τ) {y : P.Φ}
    (h : aux_sym_8954 O y) : aux_sym_8954 O (τ y) := fun v aux_sym_6589 => h (t.aux_sym_68 v) fun e => aux_sym_6589 (aux_sym_9762.aux_eq_lem_154 fun u hu => by
  obtain ⟨u, rfl⟩ := t.aux_lem_245 u
  rw [hO.aux_decl_218 t, ← e]
  exact hu)

theorem eq_zero_of_alg_hom_lem_18 (d : aux_sym_7622 P') (n' : aux_sym_1491 P') {O : aux_sym_9762 (aux_sym_7932 K) P'.Φ} {x y : P'.Φ} {p q r : aux_sym_7932 K} (aux_sym_2492 : aux_sym_34 P' O)
    (hx : AuxNs165 P' O x) (h2 : O.aux_sym_61 x = -2) (hy : aux_sym_8954 O y) (h3 : O.aux_sym_61 y = -3)
    (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (σ : aux_sym_7932 K ≃ₐ[K] aux_sym_7932 K) :
    σ p - p = 0 ∧ σ q - q = 0 ∧ σ r - r = 0 := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have aux_sym_3129 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨τ, t⟩ := d σ
  have e' := congrArg τ e
  simp only [map_add, map_mul, map_pow, t.1, hx.2 σ τ t] at e'
  have aux_sym_5336 : (τ y - y) * (τ y + y) = algebraMap _ _ (σ p - p) * x ^ 2 + ((σ q - q) • x + algebraMap _ _ (σ r - r)) := by
    simp only [Algebra.smul_def, map_sub]
    linear_combination e' - e
  generalize σ p - p = p', σ q - q = q', σ r - r = r' at aux_sym_5336
  have aux_sym_5555 : O.aux_sym_10637 (q' • x + algebraMap _ _ r') (-2) := ((h2 ▸ O.aux_lem_9524 x).smul q').add ((O.aux_sym_1816 r').mono (by omega))
  have aux_sym_3657 : p' ≠ 0 → O.aux_sym_61 ((τ y - y) * (τ y + y)) = -4 := fun s => by
    have s1 := O.aux_lem_136 ((map_ne_zero (algebraMap _ P'.Φ)).2 s) (pow_ne_zero 2 x0)
    rw [O.alg_hom_eq_zero_lem_20, O.aux_lem_108, h2] at s1
    rw [aux_sym_5336, (aux_ne_zero_lem_861 (mul_ne_zero ((map_ne_zero _).2 s) (pow_ne_zero 2 x0)) (aux_sym_5555.mono (by omega))).2]
    omega
  have aux_sym_9236 : (τ y - y) * (τ y + y) = 0 := by_contra fun s => by
    have r1 : aux_sym_8954 O (τ y - y) := fun v aux_sym_6589 => (aux_sym_2492.aux_decl_305 t hy v aux_sym_6589).aux_sym_60 (hy v aux_sym_6589)
    have r2 : aux_sym_8954 O (τ y + y) := fun v aux_sym_6589 => (aux_sym_2492.aux_decl_305 t hy v aux_sym_6589).add (hy v aux_sym_6589)
    have aux_sym_6713 : O.aux_sym_10637 y (-3) := h3 ▸ O.aux_lem_9524 y
    have g1 := (aux_lem_1161 O (by omega)).1 (((aux_sym_2492.aux_decl_218 t _ _).2 aux_sym_6713).aux_sym_60 aux_sym_6713)
    have g2 := (aux_lem_1161 O (by omega)).1 (((aux_sym_2492.aux_decl_218 t _ _).2 aux_sym_6713).add aux_sym_6713)
    have aux_sym_8244 : ¬ (O.aux_sym_10637 (τ y - y) (-2) ∧ O.aux_sym_10637 (τ y + y) (-2)) := fun z => by
      have aux_sym_7014 := (z.2.aux_sym_60 z.1).smul (2 : aux_sym_7932 K)⁻¹
      rw [add_sub_sub_cancel, ← two_smul (aux_sym_7932 K), inv_smul_smul₀ two_ne_zero, O.aux_iff_lem_29 aux_sym_3129] at aux_sym_7014
      omega
    rw [aux_lem_1161 O (by omega), aux_lem_1161 O (by omega)] at aux_sym_8244
    have aux_sym_10718 := O.aux_lem_136 (left_ne_zero_of_mul s) (right_ne_zero_of_mul s)
    have := n' O _ r1
    have := n' O _ r2
    have := r1.le
    have := r2.le
    by_cases z : p' = 0
    · rw [z, map_zero, zero_mul, zero_add] at aux_sym_5336
      rw [← aux_sym_5336, O.aux_iff_lem_29 s] at aux_sym_5555
      omega
    · have := aux_sym_3657 z
      omega
  have aux_sym_4183 : p' = 0 := by_contra fun s => by simpa [aux_sym_9236] using aux_sym_3657 s
  rw [aux_sym_9236, aux_sym_4183, map_zero, zero_mul, zero_add] at aux_sym_5336
  have aux_sym_7150 : q' = 0 := by_contra fun s => by simpa [← aux_sym_5336] using (hx.1.aux_sym_3151 s r').1.neg
  exact ⟨aux_sym_4183, aux_sym_7150, by simpa [aux_sym_7150] using aux_sym_5336.symm⟩

theorem aux_eq_lem_5206 (p q r : K) (h : ∀ a : aux_sym_7932 K, a ^ 3 + algebraMap K _ p * a ^ 2 + algebraMap K _ q * a + algebraMap K _ r = 0 →
    3 * a ^ 2 + 2 * algebraMap K _ p * a + algebraMap K _ q ≠ 0) : ∃ ψ : AuxNs2124 K 4, ψ.aux_sym_47 ![1, 0] = ![1, 0] ∧
      ∀ a, ψ.aux_sym_47 ![a, 1] = ![(3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (p + 2 * a),
        4 * (a ^ 3 + p * a ^ 2 + q * a + r)] := by
  have hm := fun (c : K) (i j : ℕ) => ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)).C_mul c
  refine ⟨⟨_, _, (((hm 1 4 0).add (hm (-2 * q) 2 2)).add (hm (-8 * r) 1 3)).add (hm (q ^ 2 - 4 * p * r) 0 4),
    (((hm 4 3 1).add (hm (4 * p) 2 2)).add (hm (4 * q) 1 3)).add (hm (4 * r) 0 4), fun v v0 => ?_⟩,
    by simp [AuxNs2124.aux_sym_47], fun a => ?_⟩
  · by_contra z
    simp only [not_or, not_not, map_add, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, map_neg, map_sub, map_one] at z
    have v1 : v 1 ≠ 0 := fun s => v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [s] using z.1, s⟩))
    obtain ⟨a, ha⟩ : ∃ a, v 0 = a * v 1 := ⟨_, (div_mul_cancel₀ _ v1).symm⟩
    rw [ha] at z
    exact h a (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : aux_sym_7932 K) ≠ 0) (pow_ne_zero 4 v1)) (by linear_combination z.2))
      ((pow_eq_zero_iff two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 v1)
        (by linear_combination z.1 + (algebraMap K (aux_sym_7932 K) p + 2 * a) * z.2)))
  · simp only [AuxNs2124.aux_sym_47, map_add, map_mul (eval _), eval_C, map_pow (eval _), eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · congr 1
      ring

theorem card_le_of_finset_lem_12 {B : ℕ} (pp : aux_sym_207 K 4 B) (o : Over f P' P) (d : aux_sym_7622 P') (n' : aux_sym_1491 P') (n : aux_sym_1491 P)
    (hχ : 0 ≤ aux_sym_4076 (aux_sym_7932 K) P'.Φ) (w : aux_sym_9762 (aux_sym_7932 K) P.Φ) (S : Finset (aux_sym_9762 (aux_sym_7932 K) P'.Φ))
    (hS : ∀ v ∈ S, aux_sym_34 P' v ∧ aux_sym_81 o.φ v = w) : S.card ≤ 2 * (B + 1) + 1 := by
  classical
  by_contra aux_sym_7269
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨aux_sym_2492, rfl⟩ := hS O hO
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := O)
  obtain ⟨x₀, x1, aux_sym_9368⟩ := aux_eq_lem_10799 P' O 2 (by omega)
  obtain ⟨y₀, aux_sym_2778, y2⟩ := aux_eq_lem_10799 P' O 3 (by omega)
  obtain ⟨x, hx, aux_sym_9616⟩ := aux_lem_2543 aux_sym_2492 ⟨x1, by omega, fun a s s' => by have := n' O a s; omega⟩ aux_sym_9368.ge (S.erase O)
    (Finset.notMem_erase _ _) (by omega) fun v aux_sym_6589 => (hS v (Finset.mem_of_mem_erase aux_sym_6589)).1
  have h2 : O.aux_sym_61 x = -2 := by have := n' O x hx.1.reg; have := hx.1.neg; omega
  obtain ⟨y, p, q, r, hy, h3, e⟩ := aux_sym_5056 hx.1 h2 aux_sym_2778 y2
  have fx := eq_zero_of_alg_hom_lem_18 d n' aux_sym_2492 hx h2 hy h3 e
  obtain ⟨p, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) p).2 fun σ => sub_eq_zero.1 (fx σ).1
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) q).2 fun σ => sub_eq_zero.1 (fx σ).2.1
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).2 fun σ => sub_eq_zero.1 (fx σ).2.2
  obtain ⟨ψ, aux_sym_1323, aux_sym_1492⟩ := aux_eq_lem_5206 p q r (aux_sym_5767 n' hx.1 h2 h3 e)
  obtain ⟨z, hz⟩ := aux_exists_lem_536 P (aux_sym_81 o.φ O)
  obtain ⟨V, aux_sym_9435, aux_sym_5670⟩ := hx.1.aux_decl_413 aux_sym_9616 (S.erase O) (Finset.notMem_erase _ _)
    (n := B) (by omega)
  obtain ⟨A, hA, aux_sym_5055⟩ : ∃ A : Set K, (∀ a, a ∈ A ↔ ∃ v, aux_sym_81 o.φ v = aux_sym_81 o.φ O ∧ aux_sym_9184 v x (algebraMap K _ a)) ∧ A.Finite :=
    ⟨{a | ∃ v, aux_sym_81 o.φ v = aux_sym_81 o.φ O ∧ aux_sym_9184 v x (algebraMap K _ a)}, fun _ => Iff.rfl,
      ((aux_lem_6398 o.φ (aux_sym_81 o.φ O)).biUnion fun v _ => Set.Subsingleton.finite
        (s := {a : K | aux_sym_9184 v x (algebraMap K _ a)}) fun c a c' b => (algebraMap K (aux_sym_7932 K)).injective
          (aux_sym_9184.eq (v := v) (a := x) a b)).subset fun a ⟨v, s, t⟩ => Set.mem_iUnion₂.2 ⟨v, s, t⟩⟩
  refine aux_sym_9435.not_ge (aux_sym_860 pp ψ ((aux_sym_5055.image some).insert none) ?_ V fun c hc => ?_)
  · rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨none, .inl rfl, 1, aux_sym_1323.trans (one_smul _ _).symm⟩
    by_cases c0 : a ^ 3 + p * a ^ 2 + q * a + r = 0
    · exact ⟨none, .inl rfl, (3 * a ^ 2 + 2 * p * a + q) ^ 2, (aux_sym_1492 a).trans (by simp [c0, aux_sym_8458])⟩
    have aux_sym_10046 := mul_ne_zero (by norm_num : (4 : K) ≠ 0) c0
    obtain ⟨v, hv', ha'⟩ := (hA a).1 ha
    obtain ⟨h, Q, a', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_decl_394 n' hx.1 h2 hy h3 e ha' fun s => c0
      ((algebraMap K (aux_sym_7932 K)).injective (by simpa only [map_add, map_mul, map_pow, map_zero] using s))
    have aux_sym_9378 := eq_of_alg_hom_lem_254 o.φ aux_sym_5336 (z := z) (by rw [hv']; exact hz)
      (by have := n _ z hz.reg; have := hz.neg; rw [hv']; omega) hv'.symm aux_sym_3657 aux_sym_9236
    obtain ⟨b, hb⟩ : ∃ b, 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 :=
      ⟨(3 * a ^ 2 + 2 * p * a + q) ^ 2 / (4 * (a ^ 3 + p * a ^ 2 + q * a + r)) - 2 * a - p, by
        rw [sub_add_cancel, sub_add_cancel, mul_div_cancel₀ _ aux_sym_10046]⟩
    obtain rfl : a' = algebraMap K _ b := by
      have s := congrArg (algebraMap K (aux_sym_7932 K)) hb
      have s0 := (map_ne_zero (algebraMap K (aux_sym_7932 K))).2 aux_sym_10046
      simp only [map_add, map_mul, map_pow, map_ofNat] at s s0
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ s0 (aux_sym_7150.trans s.symm)))
    refine ⟨some b, .inr ⟨b, (hA b).2 ⟨Q, aux_sym_9378.trans hv', aux_sym_4183⟩, rfl⟩,
      4 * (a ^ 3 + p * a ^ 2 + q * a + r), (aux_sym_1492 a).trans ?_⟩
    rw [← hb]
    simp [aux_sym_8458]
    ring
  · obtain ⟨v, aux_sym_6589, s⟩ := aux_sym_5670 c hc
    obtain ⟨a, b⟩ := hS v (Finset.mem_of_mem_erase aux_sym_6589)
    obtain ⟨c, rfl⟩ := hx.val d a s
    exact ⟨c, .inr ⟨c, (hA c).2 ⟨v, b, s⟩, rfl⟩, rfl⟩

theorem card_le_of_alg_hom_finset_lem {B : ℕ} (pp : aux_sym_207 K 2 B) (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (aux_sym_7932 K)) F) (o : Over f P' P)
    (d' : aux_sym_7622 P') (d : aux_sym_7622 P) (n' : ¬ aux_sym_1491 P') (n : ¬ aux_sym_1491 P) {v₀ v₁ : aux_sym_9762 (aux_sym_7932 K) P'.Φ} (ne : v₀ ≠ v₁)
    (h₀ : ∀ v, aux_sym_81 o.φ v = aux_sym_81 o.φ v₀ → v = v₀) (h₁ : ∀ v, aux_sym_81 o.φ v = aux_sym_81 o.φ v₁ → v = v₁) (w : aux_sym_9762 (aux_sym_7932 K) P.Φ)
    (S : Finset (aux_sym_9762 (aux_sym_7932 K) P'.Φ)) (hS : ∀ v ∈ S, aux_sym_34 P' v ∧ aux_sym_81 o.φ v = w) :
    S.card ≤ 2 * B + 1 := by
  classical
  by_contra aux_sym_7269
  have off : ∀ {s}, (∀ v, aux_sym_81 o.φ v = aux_sym_81 o.φ s → v = s) → s ∉ S ∧ aux_sym_204 o.φ s = aux_sym_332 o.φ := fun {s} h =>
    ⟨fun hs => aux_sym_7269 ((Finset.card_le_one.2 fun a ha b hb => (h a ((hS a ha).2.trans (hS s hs).2.symm)).trans
      (h b ((hS b hb).2.trans (hS s hs).2.symm)).symm).trans (by omega)), by
      rw [← sum_lem_28 o.φ (aux_sym_81 o.φ s), Finset.sum_eq_single_of_mem s (aux_iff_lem_755.2 rfl)
        fun v aux_sym_6589 e => absurd (h v (aux_iff_lem_755.1 aux_sym_6589)) e]⟩
  have e2 : 2 ≤ aux_sym_332 o.φ := by
    have a := Finset.card_le_card (show S ⊆ aux_sym_124 o.φ w from fun v aux_sym_6589 => aux_iff_lem_755.2 (hS v aux_sym_6589).2)
    have b := Finset.card_nsmul_le_sum (aux_sym_124 o.φ w) (aux_sym_204 o.φ) 1 fun v _ => lt_of_alg_hom_lem_26 _ v
    rw [sum_lem_28, smul_eq_mul] at b
    omega
  have un : ∀ v, v ≠ v₀ → v ≠ v₁ → aux_sym_204 o.φ v = 1 := fun v a b => by
    have s := aux_sym_1956 o.φ {v, v₀, v₁}
    have := lt_of_alg_hom_lem_26 o.φ v
    rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair ne, (off h₀).2, (off h₁).2, aux_eq_lem_14586 n, aux_eq_lem_14586 n'] at s
    omega
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have n0 := fun v aux_sym_6589 => ne_of_mem_of_not_mem (a := v) aux_sym_6589 (off h₀).1
  have n1 := fun v aux_sym_6589 => ne_of_mem_of_not_mem (a := v) aux_sym_6589 (off h₁).1
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ : ∃ u, aux_sym_567 v₁ u ∧ v₁.aux_sym_61 u = -1 ∧ v₀.aux_sym_61 u = 1 ∧
      (∀ v, v ≠ v₀ → v ≠ v₁ → v.aux_sym_61 u = 0) ∧ aux_sym_9184 O u 1 := by
    obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_eq_zero_lem_1637 n' ne
    have u0 : u ≠ 0 := fun e => by simp [e] at aux_sym_8753
    obtain ⟨c, hc : aux_sym_9184 O u c⟩ := O.aux_lem_9818 (u1.reg O (n1 O hO))
    have c0 : c ≠ 0 := fun e => by
      rw [e, aux_lem_19101, O.aux_iff_lem_29 u0, u4 O (n0 O hO) (n1 O hO)] at hc
      omega
    have s : ∀ v : aux_sym_9762 (aux_sym_7932 K) P'.Φ, v.aux_sym_61 (algebraMap _ _ c⁻¹ * u) = v.aux_sym_61 u := fun v => by
      rw [v.aux_lem_136 ((map_ne_zero _).2 (inv_ne_zero c0)) u0, v.alg_hom_eq_zero_lem_20, zero_add]
    exact ⟨_, by simpa only [Algebra.smul_def, map_zero, add_zero] using (u1.aux_sym_3151 (inv_ne_zero c0) 0).1, (s _).trans aux_sym_8753,
      (s _).trans aux_sym_10939, fun v a b => (s v).trans (u4 v a b), inv_mul_cancel₀ c0 ▸ (aux_lem_23390 O c⁻¹).mul hc⟩
  have u0 : u ≠ 0 := fun e => by simp [e] at aux_sym_8753
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := aux_eq_zero_lem_1637 n fun e => ne (h₁ _ e)
  obtain ⟨c, c0, hc⟩ := aux_lem_24965 v₁ ((map_ne_zero o.φ).2 fun e => by simp [e] at aux_sym_619 : o.φ z ≠ 0)
    (pow_ne_zero (aux_sym_332 o.φ) u0) fun v b => by
      rw [aux_eq_lem_12350, v.aux_lem_108]
      by_cases a : v = v₀
      · rw [a, aux_sym_2634, aux_sym_10939, (off h₀).2]
      · rw [aux_sym_6603 _ (mt (h₀ v) a) (mt (h₁ v) b), u4 v a b, mul_zero, mul_zero]
  have aux_sym_638 : ∀ v ∈ S, ∀ ζ, aux_sym_9184 v u ζ → ζ ^ aux_sym_332 o.φ = 1 := fun v aux_sym_6589 ζ s => by
    have a := (aux_lem_23390 O c).mul (h_step_45198.pow (aux_sym_332 o.φ))
    rw [← hc, aux_sym_9184, ← o.φ.commutes, ← map_sub, iff_of_alg_hom_lem_34, (hS O hO).2, ← (hS v aux_sym_6589).2, ← iff_of_alg_hom_lem_34, map_sub,
      o.φ.commutes, hc, one_pow] at a
    exact mul_left_cancel₀ c0 (((aux_lem_23390 v c).mul (s.pow _)).eq a)
  have aux_sym_8265 : ∀ σ τ', aux_sym_6157 P' σ τ' → τ' u = u ∨ τ' u * u = 1 := fun σ τ' t' => by
    obtain ⟨τ, t⟩ := d σ
    have t0 := (map_ne_zero τ').2 u0
    have a : ∀ v, v ≠ v₀ → v ≠ v₁ → v.aux_sym_61 (τ' u) = 0 := fun v a b => by
      obtain ⟨s, hs⟩ := t.aux_lem_245 (aux_sym_81 o.φ v).aux_sym_4795
      have s1 : v.aux_sym_61 (τ' (o.φ s)) = _ := aux_eq_lem_12350 o.φ (t'.aux_sym_68 v) s
      rw [aux_lem_290 hf o t' t, hs, aux_eq_lem_12350, un v a b, aux_sym_9762.aux_eq_lem_12366] at s1
      have s2 : aux_sym_204 o.φ (t'.aux_sym_68 v) = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) s1.symm
      exact u4 (t'.aux_sym_68 v) (fun e => by rw [e, (off h₀).2] at s2; omega) fun e => by rw [e, (off h₁).2] at s2; omega
    have b : aux_sym_9184 O (τ' u) 1 := by
      have s := ((hS O hO).1.aux_decl_218 t' _ _).2 h_step_45198
      rwa [map_sub, t'.1, map_one σ] at s
    have one : ∀ {s s' : P'.Φ}, aux_sym_9184 O s 1 → aux_sym_9184 O s' 1 → v₀.aux_sym_61 s = v₀.aux_sym_61 s' →
        (∀ v, v ≠ v₀ → v ≠ v₁ → v.aux_sym_61 s = v.aux_sym_61 s') → s = s' := fun p p' q q' => by
      obtain ⟨c, -, e⟩ := aux_lem_24965 v₁ (p.aux_sym_303 one_ne_zero).1 (p'.aux_sym_303 one_ne_zero).1 fun v aux_sym_6589 =>
        (eq_or_ne v v₀).elim (fun e => e ▸ q) fun e => q' v e aux_sym_6589
      have := (e ▸ p).eq ((aux_lem_23390 O c).mul p')
      rw [e, ← mul_one c, ← this, map_one, one_mul]
    have e1 : aux_sym_9184 O 1 1 := by simp [aux_sym_9184]
    by_cases x₀ : t'.aux_sym_68 v₀ = v₀
    · exact .inl (one b h_step_45198 (congrArg (aux_sym_9762.aux_sym_61 · u) x₀) fun v p q => (a v p q).trans (u4 v p q).symm)
    by_cases x₁ : t'.aux_sym_68 v₀ = v₁
    · refine .inr (one (by simpa using b.mul h_step_45198) e1 ?_ fun v p q => by rw [v.aux_lem_136 t0 u0, a v p q, u4 v p q]; simp)
      rw [v₀.aux_lem_136 t0 u0, show v₀.aux_sym_61 (τ' u) = _ from congrArg (aux_sym_9762.aux_sym_61 · u) x₁, aux_sym_8753, aux_sym_10939]; simp
    · have s := one b e1 ((u4 _ x₀ x₁).trans v₀.aux_lem_603.symm) fun v p q => (a v p q).trans v.aux_lem_603.symm
      simp [(map_eq_one_iff τ' τ'.injective).1 s] at aux_sym_8753
  have hm := fun (c : K) (i : Fin 2) => (isHomogeneous_X_pow (R := K) i 2).C_mul c
  let ψ : AuxNs2124 K 2 := ⟨_, _, (hm 1 0).add (hm (-2) 1), hm 1 1, fun v v0 => by
    by_contra z
    rw [not_or, not_not, not_not] at z
    have v1 : v 1 = 0 := by simpa using z.2
    exact v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [v1] using z.1, v1⟩))⟩
  obtain ⟨V, aux_sym_9435, aux_sym_5670⟩ := u1.aux_decl_413 (m := 1) aux_sym_8753.ge S (off h₁).1 (n := 2 * B) (by omega)
  have z0 : ∀ {ζ : aux_sym_7932 K}, ζ ^ aux_sym_332 o.φ = 1 → ζ ≠ 0 := fun s e => by simp [e, zero_pow (lt_of_alg_hom_lem_17 o.φ).ne'] at s
  have aux_sym_1489 : ∀ ζ ∈ V, ζ ≠ 0 := fun ζ h => let ⟨v, a, b⟩ := aux_sym_5670 ζ h; z0 (aux_sym_638 v a ζ b)
  refine aux_sym_9435.not_ge ((Finset.card_le_mul_card_image (f := fun ζ => ζ + ζ⁻¹) V 2 fun b hb => ?_).trans
    (Nat.mul_le_mul_left 2 (aux_sym_860 pp ψ
      (A := some '' (algebraMap K (aux_sym_7932 K) ⁻¹' ((fun ζ => ζ + ζ⁻¹) '' {ζ | ζ ^ aux_sym_332 o.φ = 1})))
      (((((Polynomial.nthRootsFinset (aux_sym_332 o.φ) (1 : aux_sym_7932 K)).finite_toSet.subset fun ζ s =>
        (Polynomial.mem_nthRootsFinset (lt_of_alg_hom_lem_17 o.φ) 1).2 s).image _).preimage (algebraMap K _).injective.injOn).image _)
      ?_ _ fun b hb => ?_)))
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    refine (Finset.card_le_card (t := {ζ, ζ⁻¹}) fun ξ s => ?_).trans Finset.card_le_two
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 s
    rw [Finset.mem_insert, Finset.mem_singleton, ← sub_eq_zero, ← sub_eq_zero (b := ζ⁻¹), ← mul_eq_zero]
    linear_combination ξ * s2 + mul_inv_cancel₀ (aux_sym_1489 ζ h) - mul_inv_cancel₀ (aux_sym_1489 ξ s1)
  · rintro _ ⟨a, ⟨ζ, s, e⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 - 2, ⟨ζ ^ 2, (pow_right_comm _ _ _).trans (by rw [s, one_pow]), ?_⟩, rfl⟩, 1, by
      simp [ψ, AuxNs2124.aux_sym_47, aux_sym_8458, sub_eq_add_neg]⟩
    rw [map_sub, map_pow, map_ofNat, ← e]
    linear_combination -2 * mul_inv_cancel₀ (z0 s)
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, aux_sym_6589, s : aux_sym_9184 v u ζ⟩ := aux_sym_5670 ζ h
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ζ + ζ⁻¹)).2 fun σ => by
      obtain ⟨τ, t⟩ := d' σ
      have s1 := ((hS v aux_sym_6589).1.aux_decl_218 t _ _).2 s
      rw [map_sub, t.1] at s1
      rw [map_add, map_inv₀]
      rcases aux_sym_8265 σ τ t with q | q
      · rw [q] at s1
        rw [aux_sym_9184.eq s1 s]
      · rw [eq_inv_of_mul_eq_one_left ((aux_sym_9184.mul s1 s).eq (by simp [q, aux_sym_9184])), inv_inv, add_comm]
    exact ⟨a, ⟨a, ⟨ζ, aux_sym_638 v aux_sym_6589 ζ s, e.symm⟩, rfl⟩, e⟩

end
end aux_sym_10004.C
