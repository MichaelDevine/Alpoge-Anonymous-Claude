import Proofs.IntermediateField.IntermediateFieldValuationMvpoly8
import Proofs.NumberField.NumberFieldMvpolyMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_10004.AuxNs3998
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883)
noncomputable section
variable {τ : Type}

theorem eventually_exists_lem {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop} (h : ∀ᶠ n in auxDef_11078, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in auxDef_11078, p n (x n) := ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩
theorem of_mvpoly_ring_hom_lem_13 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {a b : MvPolynomial τ K}
    (h : map s a ∣ map s b) : a ∣ b := by
  obtain ⟨r, e⟩ := h
  obtain ⟨φ, Φ, aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := mvpoly_coeff_ne_zero_of_ring_hom_lem (σ := τ) s one_ne_zero
  refine ⟨C (φ 1)⁻¹ * Φ r, MvPolynomial.funext fun x => ?_⟩
  have : φ (1 * eval (s ∘ x) (map s b)) = φ (eval (s ∘ x) r * eval (s ∘ x) (map s a)) := by
    rw [e, one_mul, map_mul (eval _), mul_comm]
  rw [eval_eq_of_mvpoly_lem_5, eval_eq_of_mvpoly_lem_5, aux_sym_5336, aux_sym_5336, ← (aux_sym_5555 r).2.2] at this
  rw [map_mul, map_mul, eval_C, mul_left_comm, mul_comm (eval x a), ← this, inv_mul_cancel_left₀ aux_sym_5270]
theorem prime_of_mvpoly_ring_hom_lem {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {q : MvPolynomial τ K}
    (h : Prime (map s q)) : Prime q :=
  ⟨fun z => h.ne_zero (by rw [z, map_zero]), fun u => h.not_unit (u.map _), fun a b d =>
    (h.dvd_or_dvd (by rw [← map_mul]; exact _root_.map_dvd _ d)).imp (of_mvpoly_ring_hom_lem_13 s) (of_mvpoly_ring_hom_lem_13 s)⟩
theorem aux_lt_lem_252 {K V : Type} [SMul K V] {Φ : V → V} {Z : V → Prop} {l : ℕ} (aux_sym_7933 : 0 < l) (inv : ∀ y, Z y ↔ Z (Φ^[l] y))
    (aux_sym_10448 : ∀ (c : K) y, Z y → Z (c • y)) (hΦ : ∀ (c : K) y, ∃ c' : K, Φ (c • y) = c' • Φ y) {x y : V} {a b : ℕ} {c : K}
    (hx : Z x) (e : Φ^[a] y = c • Φ^[b] x) : ∃ r < l, Z (Φ^[r] y) := by
  have it : ∀ u y, Z y ↔ Z (Φ^[l * u] y) := fun u y => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← inv, ih]
  have st : ∀ k, ∃ c' : K, Φ^[a + k] y = c' • Φ^[b + k] x := fun k => by
    induction k with
    | zero => exact ⟨c, e⟩
    | succ k ih =>
      obtain ⟨c', ih⟩ := ih
      rw [← add_assoc, ← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hΦ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left b aux_sym_7933)
  obtain ⟨c', e'⟩ := st k
  refine ⟨(a + k) % l, Nat.mod_lt _ aux_sym_7933, (it ((a + k) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, e', ← hk]
  exact aux_sym_10448 _ _ ((it b x).1 hx)

namespace AuxNs274
variable {δ : ℕ} (S : AuxNs274 δ)
abbrev aux_sym_5049 (n : ℕ) (y : τ → S.auxDef_206) : τ → aux_sym_7787 := aux_sym_317 n fun i => (y i : Q)
theorem eventually_eval_eq_of_mvpoly_lem_2 (y : τ → S.auxDef_206) (A : MvPolynomial τ S.auxDef_206) :
    ∀ᶠ n in auxDef_11078, aux_sym_5381 ((eval y A : S.auxDef_206) : Q) n = eval (S.aux_sym_5049 n y) (S.aux_decl_411 n A) := by
  rw [S.eval_eq_lem]; exact S.eventually_aeval_eq_of_mvpoly_lem_6 _ A
theorem eventually_eval_iff_of_mvpoly_lem {y : τ → S.auxDef_206} {A : MvPolynomial τ S.auxDef_206} : eval y A = 0 ↔ ∀ᶠ n in auxDef_11078, eval (S.aux_sym_5049 n y) (S.aux_decl_411 n A) = 0 := by
  rw [← S.aeval_lem_2, ← S.eval_eq_lem]; exact ZeroMemClass.coe_eq_zero.symm
theorem eq_of_eventually_lem_3 {y y' : τ → S.auxDef_206} (h : ∀ᶠ n in auxDef_11078, S.aux_sym_5049 n y = S.aux_sym_5049 n y') : y = y' :=
  _root_.funext fun i => Subtype.ext (eventually_iff_lem_19.2 (h.mono fun _ a => congrFun a i))
theorem aux_lem_24751 {y : τ → S.auxDef_206} (h : y ≠ 0) : ∀ᶠ n in auxDef_11078, S.aux_sym_5049 n y ≠ 0 :=
  aux_ne_zero_lem_1108 fun z => h (_root_.funext fun i => Subtype.ext (congrFun z i))
theorem eventually_eq_lem_46 [Finite τ] (x : ∀ n, τ → (S.d n).K) : ∃ y : τ → S.auxDef_206, ∀ᶠ n in auxDef_11078, S.aux_sym_5049 n y = (S.d n).σ ∘ x n := by
  obtain ⟨y, h⟩ := eventually_eq_lem_3 fun n => (S.d n).σ ∘ x n
  exact ⟨fun i => ⟨y i, S.mem_of_eventually_lem (h.mono fun n a => ⟨x n i, (congrFun a i).symm⟩)⟩, h⟩
theorem aux_eq_lem_5663 {τ' : Type} [Finite τ'] {F : τ' → MvPolynomial τ S.auxDef_206} {G : ℕ → τ' → MvPolynomial τ aux_sym_7787}
    (h : ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (F i) = G n i) (t : τ → S.auxDef_206) :
    ∀ᶠ n in auxDef_11078, S.aux_sym_5049 n (fun i => eval t (F i)) = fun i => eval (S.aux_sym_5049 n t) (G n i) := by
  filter_upwards [h, eventually_all.2 fun i => S.eventually_eval_eq_of_mvpoly_lem_2 t (F i)] with n a b
  exact _root_.funext fun i => (b i).trans (congrArg _ (a i))
theorem eq_of_eventually_lem {t t' : τ → S.auxDef_206} (t0 : t ≠ 0) (h : ∀ᶠ n in auxDef_11078, ∃ c : aux_sym_7787, S.aux_sym_5049 n t' = c • S.aux_sym_5049 n t) :
    ∃ c : S.auxDef_206, t' = c • t := by
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun l => ?_⟩
  have : t' l * t i = t' i * t l := Subtype.ext (eventually_iff_lem_19.2 (by
    filter_upwards [h, eventually_eq_lem_26 (t' l : Q) (t i), eventually_eq_lem_26 (t' i : Q) (t l)] with n ⟨c, a⟩ x y
    have u : aux_sym_5381 (t' l : Q) n = c * aux_sym_5381 (t l : Q) n := congrFun a l
    have v : aux_sym_5381 (t' i : Q) n = c * aux_sym_5381 (t i : Q) n := congrFun a i
    exact x.trans ((by rw [u, v]; ring : _ = _).trans y.symm)))
  exact ((eq_div_iff i0).2 this).trans (div_mul_eq_mul_div _ _ _).symm
theorem eventually_eq_lem_23 : ∀ᶠ n in auxDef_11078, ∀ x : auxDef_270 (S.d n).K 1, aux_decl_372 ((S.d n).σ ∘ x) = ht x := by
  obtain ⟨_, E, h, -⟩ := S.fin ∅
  exact h.mono fun n a x => (aux_sym_10583.aux_eq_lem_7967 (E n) ((S.d n).σ.codRestrict (E n).F a.1 ∘ x)).trans (of_ring_hom_lem_126 _ x)
theorem aux_sym_4140 [Fintype τ] {t : τ → S.auxDef_206} (h : ∀ᶠ n in auxDef_11078, aux_decl_372 (S.aux_sym_5049 n t) ≤ (S.d n).τ) :
    ∃ (c : S.auxDef_206) (y : τ → S.aux_decl_203), t = c • S.aux_decl_203.subtype ∘ y := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  have k : aux_sym_6091 (fun n => (S.d n).D) (fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) fun i => (t i : Q) :=
    ⟨1, (h.and S.aux_lem_33195).mono fun n a => by
      rw [Nat.cast_one, one_mul, pow_one]
      exact a.1.trans ((le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity))).trans
        (le_mul_of_one_le_left (zero_le_one.trans a.2.2) (Nat.one_le_cast.2 a.2.1)))⟩
  exact ⟨t i, fun l => ⟨t l / t i, Subfield.mem_comap.2 (by rw [map_div₀]; exact (aux_iff_lem_1119 S.aux_lem_33195).2 (k.aux_decl_448 S.aux_lem_33195 l i))⟩,
    _root_.funext fun l => (mul_div_cancel₀ _ i0).symm⟩
theorem eventually_lt_lem_3 (j : ℤ) : ∀ᶠ n in auxDef_11078, S.aux_sym_5807 n j < 3 * (S.d n).J := (S.eventually_le_lem_29 j 1).mono fun n h => by omega
theorem aux_eq_lem_14557 (n j : ℕ) : S.aux_sym_5807 n j = S.j₀ n + j := by simp only [aux_sym_5807]; omega
theorem eventually_eval_eq_lem {j : ℤ} {z : aux_sym_3077 → S.auxDef_206} (h : z ∈ S.Y j) : ∀ᶠ n in auxDef_11078, ∃ x ∈ (S.d n).C.X (S.aux_sym_5807 n j),
    S.aux_sym_5049 n (z ∘ .inr) = (S.d n).σ ∘ x ∧ S.aux_sym_5049 n (z ∘ .inl) = fun i => eval (S.aux_sym_5049 n (z ∘ .inr)) (S.ι n j i) :=
  h.mono fun n ⟨x, a, b⟩ => by
    have k : S.aux_sym_5049 n (z ∘ .inr) = (S.d n).σ ∘ x := _root_.funext fun i => congrFun b (.inr i)
    exact ⟨x, a, k, k ▸ _root_.funext fun i => congrFun b (.inl i)⟩
theorem aux_sym_357 (j : ℤ) (H : ℕ → aux_sym_7951 aux_sym_7787 1) (h : ∀ᶠ n in auxDef_11078, H n ≠ 0 ∧ ∃ e ≤ n * (S.d n).D, (H n).IsHomogeneous e) :
    ∃ z ∈ S.Y j, ∀ᶠ n in auxDef_11078, eval (S.aux_sym_5049 n (z ∘ .inr)) (H n) ≠ 0 := by
  obtain ⟨x, hx⟩ := eventually_exists_lem (p := fun n (x : auxDef_270 (S.d n).K 1) => x ∈ (S.d n).C.X (S.aux_sym_5807 n j) ∧
      eval ((S.d n).σ ∘ x) (H n) ≠ 0) (by
    filter_upwards [h, S.eventually_lt_lem_3 j, aux_lem_13779 1] with n ⟨a, e, b, c⟩ l n1
    by_contra z
    refine a (aux_iff_lem_112.1 ((aux_lem_20866 (S.d n).σ).2 ((S.d n).C.gen _ l.le).1) _ e c (b.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ finrank_pos).trans (Nat.le_self_pow (by omega) _)))) ?_)
    rintro _ ⟨x, u, rfl⟩
    exact by_contra fun v => z ⟨x, u, v⟩)
  obtain ⟨z, hz⟩ := S.eventually_eq_lem_46 fun n => Sum.elim (fun i => eval (x n) (((S.d n).C.C (S.aux_sym_5807 n j)).ι i)) (x n)
  refine ⟨z, (hx.and hz).mono fun n a => ⟨x n, a.1.1, a.2.trans (_root_.funext fun i => ?_)⟩, (hx.and hz).mono fun n a => ?_⟩
  · cases i
    exacts [(eval_eq_of_mvpoly_lem_5 _ _ _).symm, rfl]
  · rw [show S.aux_sym_5049 n (z ∘ .inr) = (S.d n).σ ∘ x n from _root_.funext fun i => congrFun a.2 (.inr i)]
    exact a.1.2
theorem aux_sym_3463 (aux_sym_5256 : auxDef_2537) (u : S.AuxNs4102) : AuxNs534 (S.Y 0) := fun G g => by
  obtain ⟨z, a, b⟩ := S.aux_sym_357 0 (fun n => bind₁ (S.ι n 0) (S.aux_decl_411 n G)) (by
    filter_upwards [S.eventually_ne_zero_lem_6 g.1, u.eventually_gt_atTop G.totalDegree, S.eventually_lt_lem_3 0, aux_lem_13779 G.totalDegree] with n a b c d
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := AuxNs781.mvpoly_eq_lem_164 (S.aux_lem_27388 g.2 n) a
    have p := S.aux_sym_297 n 0
    refine ⟨fun z => b.not_ge ?_, _, (mul_comm _ _).le.trans (Nat.mul_le_mul d ((S.d n).C.le _ c.le)),
      (S.aux_lem_27388 g.2 n).aeval _ p.hom.1⟩
    rw [← aux_sym_5555, ← p.hom.2.totalDegree p.prime.ne_zero]
    exact totalDegree_le_of_dvd_of_isDomain (((aux_sym_5256 _ _ _ _ p).1 _ aux_sym_5336).1 z) a)
  refine ⟨z, a, fun e => ((S.eventually_eval_iff_of_mvpoly_lem.1 e).and ((S.eventually_eval_eq_lem a).and b)).exists.elim fun n ⟨x, ⟨_, _, _, y⟩, w⟩ => w ?_⟩
  rw [eval_eq_lem_132, ← y, x]
theorem aux_lem_7523 (j : ℤ) (G : aux_sym_7951 S.auxDef_206 1) (g : AuxNs781 G) : ∃ z ∈ S.Y j, eval (z ∘ .inr) G ≠ 0 := by
  obtain ⟨z, a, b⟩ := S.aux_sym_357 j (fun n => S.aux_decl_411 n G) (((S.eventually_ne_zero_lem_6 g.1).and (aux_lem_13779 G.totalDegree)).mono fun n a =>
    ⟨a.1, _, a.2.trans (Nat.le_mul_of_pos_right _ (S.d n).aux_sym_95), S.aux_lem_27388 g.2 n⟩)
  exact ⟨z, a, fun e => ((S.eventually_eval_iff_of_mvpoly_lem.1 e).and b).exists.elim fun n x => x.2 x.1⟩

theorem aux_sym_187 (j : ℤ) {b : ℕ} (h : ∀ᶠ n in auxDef_11078, S.m n j ≤ b) : ∃ (m : ℕ) (ι : Fin 3 → aux_sym_7951 S.auxDef_206 1) (q : aux_sym_7951 S.auxDef_206 2),
    (m ≤ b ∧ aux_sym_7730 m ι q) ∧ (∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (ι i) = S.ι n j i) ∧
      ∀ᶠ n in auxDef_11078, S.aux_decl_411 n q = map (S.d n).σ ((S.d n).C.C (S.aux_sym_5807 n j)).q := by
  obtain ⟨m, aux_sym_9404, hm⟩ := aux_sym_904 h
  choose ι hι using fun i => S.eventually_eq_of_mvpoly_lem_4 (fun n => ((S.d n).C.C (S.aux_sym_5807 n j)).ι i)
    (h.mono fun n a => (((S.d n).C.C _).hom.1 i).totalDegree_le.trans a)
  obtain ⟨q, hq⟩ := S.eventually_eq_of_mvpoly_lem_4 (fun n => ((S.d n).C.C (S.aux_sym_5807 n j)).q)
    (h.mono fun n a => ((S.d n).C.C _).hom.2.totalDegree_le.trans a)
  replace hι : ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (ι i) = S.ι n j i := eventually_all.2 hι
  refine ⟨m, ι, q, ⟨aux_sym_9404, ⟨fun i => S.of_eventually_lem_9 ((hι.and hm).mono fun n a => ?_), S.of_eventually_lem_9 ((hq.and hm).mono fun n a => ?_)⟩,
    fun t z => by_contra fun t0 => ?_, prime_of_mvpoly_ring_hom_lem (algebraMap S.auxDef_206 Q) (prime_eventually_iff_lem_2.2 (hq.mono fun n a => ?_)), S.eventually_iff_lem_24.2 ?_⟩,
    hι, hq⟩
  · rw [a.1, ← a.2]; exact (S.aux_sym_297 n j).hom.1 i
  · rw [a.1, ← a.2]; exact (S.aux_sym_297 n j).hom.2
  · obtain ⟨n, a, c, d⟩ := ((S.aux_lem_24751 t0).and (hι.and (eventually_all.2 fun i => S.eventually_eval_iff_of_mvpoly_lem.1 (z i)))).exists
    exact a ((S.aux_sym_297 n j).nz _ fun i => by rw [← c]; exact d i)
  · change Prime (S.aux_decl_411 n q)
    rw [a]; exact (S.aux_sym_297 n j).prime
  · filter_upwards [hι, hq, S.eventually_eq_of_mvpoly_lem_6 ι q] with n a c d
    rw [d, _root_.funext a, c, (S.aux_sym_297 n j).on, aux_decl_411, map_zero, mvpoly_eq_zero_lem_28]

theorem aux_decl_26 (j : ℤ) : ∃ (φ φ' : AuxNs.aux_sym_328 S.auxDef_206 1) (r : S.auxDef_206), (∀ i, AuxStruct101 S.aux_decl_203 (φ'.F i)) ∧ (φ'.F = fun i => C r * φ.F i) ∧
    ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (φ.F i) = map (S.d n).σ (((S.d n).C.φ (S.aux_sym_5807 n j)).F i) := by
  have st := (S.eventually_lt_lem_3 j).mono fun n => (S.d n).C.step _
  obtain ⟨e, -, he⟩ := aux_sym_904 (st.mono fun n a => a.2.1)
  have e0 : 0 < e := (st.and he).exists.elim fun n a => a.2 ▸ Nat.pos_of_mul_pos_right
    (a.1.1 ▸ Nat.mul_pos (zero_lt_two.trans_le S.two) (S.aux_sym_297 n j).aux_sym_233)
  obtain ⟨φ, -, hφ⟩ := S.eventually_eq_lem_22 e0 he fun n => (S.d n).C.φ (S.aux_sym_5807 n j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : aux_sym_328 S.auxDef_206 1 φ.d, ψ.F = φ.F :=
    ⟨⟨φ.F, φ.hom, fun x h => by_contra fun x0 => φ.aux_ne_zero_lem_715 x0 (_root_.funext h)⟩, rfl⟩
  have g : AuxStruct27 (2 * φ.d) ((· ∘ Sum.inr) '' S.Y j : Set (auxDef_270 S.auxDef_206 1)) := aux_iff_lem_112.2 fun G m a _ c => by_contra fun z =>
    (S.aux_lem_7523 j G (AuxNs781.mvpoly_eq_lem_164 a z).1).elim fun y w => w.2 (c _ ⟨y, w.1, rfl⟩)
  obtain ⟨f₁, r, aux_sym_6612, hr⟩ := ψ.aux_sym_188 S.aux_decl_203.subtype (X := {x | ∃ (c : S.auxDef_206) (y : auxDef_270 S.aux_decl_203 1),
      ψ.aux_sym_47 (S.aux_decl_203.subtype ∘ x) = c • S.aux_decl_203.subtype ∘ y}) ((aux_lem_20866 S.aux_decl_203.subtype).1 (g.smul (by
    rintro _ ⟨z, hz, rfl⟩
    have k : ∀ᶠ n in auxDef_11078, S.aux_sym_5049 n (z ∘ .inr) ≠ 0 ∧ aux_decl_372 (S.aux_sym_5049 n (z ∘ .inr)) ≤ (S.d n).τ ∧
        aux_decl_372 (S.aux_sym_5049 n fun i => eval (z ∘ .inr) (φ.F i)) ≤ (S.d n).τ := by
      filter_upwards [S.eventually_eval_eq_lem hz, S.eventually_lt_lem_3 j, st, S.eventually_eq_lem_23, S.aux_eq_lem_5663 hφ (z ∘ .inr)] with n ⟨x, a1, a2, _⟩ a3 aux_sym_6438 aux_sym_6135 aux_sym_1912
      obtain ⟨c, c0, hc⟩ := aux_sym_6438.2.2.1 x a1
      have lo := (S.d n).low _ a3.le x a1
      rw [aux_sym_1912, a2]
      refine ⟨fun w => lo.1 (_root_.funext fun i => (map_eq_zero _).1 (congrFun w i)), (aux_sym_6135 x).trans_le lo.2, ?_⟩
      exact ((congrArg aux_decl_372 (aux_sym_328.aux_lem_148 _ (S.d n).σ x)).trans ((aux_sym_6135 _).trans (aux_eq_lem_6960 _ c0).symm)).trans_le
        ((S.d n).low _ a3 _ hc).2
    obtain ⟨c, y, e1⟩ := S.aux_sym_4140 (k.mono fun _ a => a.2.1)
    obtain ⟨c', y', e2⟩ := S.aux_sym_4140 (k.mono fun _ a => a.2.2)
    have c0 : c ≠ 0 := fun w => (k.and (aux_eq_zero_lem_498 (K := aux_sym_7787))).exists.elim fun n a => a.1.1 (by
      rw [e1, w, zero_smul]; exact _root_.funext fun _ => a.2)
    have aux_sym_7858 : S.aux_decl_203.subtype ∘ y = c⁻¹ • (z ∘ .inr) := by rw [e1, inv_smul_smul₀ c0]
    rw [← hψ] at e2
    exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨c⁻¹ ^ φ.d * c', y', by rw [aux_sym_7858, aux_sym_328.aux_eq_lem_12521, mul_smul, ← e2]; rfl⟩, aux_sym_7858⟩))) fun _ h => h
  rw [hψ] at hr
  exact ⟨φ, ⟨fun i => C r * φ.F i, φ.d, φ.d_pos, fun i => (φ.hom i).C_mul r, fun y h => φ.aux_sym_8135 y fun i =>
    (mul_eq_zero.1 (by simpa only [map_mul, eval_C] using h i)).resolve_left aux_sym_6612⟩, r,
    fun i α => by change (C r * φ.F i).coeff α ∈ _; rw [← hr, coeff_map]; exact Subtype.mem _, rfl, hφ⟩

variable {S} {f : AuxNs.aux_sym_328 S.auxDef_206 2} (hf : S.AuxNs706 f)
include hf
theorem AuxNs706.aux_sym_302 (j : ℕ) {ι ι' : Fin 3 → aux_sym_7951 S.auxDef_206 1} {m : ℕ} (hm : ∀ i, (ι' i).IsHomogeneous m)
    (h : ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (ι i) = S.ι n j i) (h' : ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (ι' i) = S.ι n (j + 1 : ℕ) i) :
    ∃ φ : AuxNs.aux_sym_328 S.auxDef_206 1, (∀ i, AuxStruct101 S.aux_decl_203 (φ.F i)) ∧ ∃ c : S.auxDef_206, ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i) := by
  obtain ⟨φ, φ', r, a1, a2, a3⟩ := S.aux_decl_26 j
  obtain ⟨c, hc⟩ := eventually_exists_lem ((S.eventually_lt_lem_3 j).mono fun n a => ((S.d n).C.step _ a).2.2.2)
  obtain ⟨γ, hγ⟩ := S.eventually_eq_lem_46 fun n (_ : Unit) => c n
  refine ⟨φ', a1, r ^ m * γ (), fun i => ?_⟩
  have k : bind₁ φ.F (ι' i) = C (γ ()) * bind₁ ι (f.F i) := S.eventually_iff_lem_24.2 (by
    filter_upwards [h, h', a3, hc, hγ, hf.2, S.eventually_eq_of_mvpoly_lem_6 φ.F (ι' i), S.aux_lem_15618 (C (γ ())) (bind₁ ι (f.F i)),
      S.mvpoly_eventually_eq_lem_4 (τ := Fin (1 + 1)) (γ ()), S.eventually_eq_of_mvpoly_lem_6 ι (f.F i)] with n aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 aux_sym_3940 h_step_40029 aux_sym_1136 h_step_54903
    have := congrArg (map (S.d n).σ) (aux_sym_9087 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C] at this
    rw [aux_sym_3940, h_step_40029, aux_sym_1136, h_step_54903, _root_.funext aux_sym_8407, aux_sym_6691, _root_.funext aux_sym_5404, aux_sym_4226, show aux_sym_5381 (γ () : Q) n = (S.d n).σ (c n) from congrFun aux_sym_7089 (),
      AuxNs274.ι, show S.aux_sym_5807 n (j + 1 : ℕ) = S.aux_sym_5807 n j + 1 by rw [aux_eq_lem_14557, aux_eq_lem_14557, add_assoc]]
    exact this)
  rw [AuxNs.aux_sym_328.pull, a2, map_mul, map_pow, mul_assoc, ← k]
  exact AuxNs.aeval_eq_lem_68 (hm i) (C r) φ.F
theorem AuxNs706.aux_sym_3986 {l : ℕ} {Z : Finset (aux_sym_7951 S.auxDef_206 2)} (aux_sym_7933 : 0 < l) (ne : Z.Nonempty) (aux_sym_4243 : ∀ G ∈ Z, AuxNs781 G)
    (inv : ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).aux_sym_387 y) G = 0) : ∀ᶠ n in auxDef_11078, ∀ x,
      (∀ G ∈ Z, eval x (S.aux_decl_411 n G) = 0) → AuxNs5436 (S.d n).f (S.d n).σ n x := by
  classical
  obtain ⟨G₀, aux_sym_6713⟩ := ne
  obtain ⟨H, h1, h2⟩ : ∃ H, AuxNs781 H ∧ ∀ r ∈ Finset.range l, (f.pow r).pull G₀ ∣ H :=
    ⟨_, Finset.prod_induction (fun r => (f.pow r).pull G₀) AuxNs781 (fun _ _ => AuxNs781.mul)
      (AuxNs781.mvpoly_eq_lem_164 (isHomogeneous_one _ _) one_ne_zero).1 fun r _ => ((f.pow r).mvpoly_eq_lem_14 (aux_sym_4243 _ aux_sym_6713)).1,
      fun r => Finset.dvd_prod_of_mem _⟩
  have ap : ∀ (y : Fin 3 → S.auxDef_206) G, eval y ((f.pow l).pull G) = eval ((f.pow l).aux_sym_387 y) G := fun y G => (f.pow l).aeval_eq_lem_87 y G
  filter_upwards [S.eventually_ne_zero_lem_6 h1.1, aux_lem_13779 H.totalDegree, (eventually_all_finset Z).2 fun G _ => hf.pull l G,
    (eventually_all_finset _).2 fun r (_ : r ∈ Finset.range l) => hf.pull r G₀,
    (eventually_all_finset _).2 fun r s => eventually_iff_lem_25.1 (_root_.map_dvd (map (algebraMap S.auxDef_206 Q)) (h2 r s)),
    (eventually_all_finset Z).2 fun G s => S.aux_decl_44 (Z := Z) (A := (f.pow l).pull G) fun y h => (ap y G).trans ((inv y).1 h G s),
    (eventually_all_finset Z).2 fun G s => S.aux_decl_44 (Z := Z.image (f.pow l).pull) (A := G) fun y h =>
      (inv y).2 (fun G' s' => (ap y G').symm.trans (h _ (Finset.mem_image_of_mem _ s'))) G s] with n aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 aux_sym_3940 x hx g
  refine g ⟨_, _, aux_sym_8407, S.aux_lem_27388 h1.2 n, aux_sym_6691, fun y ⟨_, a, b, c, e⟩ nz => nz ?_⟩
  obtain ⟨r, r1, r2⟩ := aux_lt_lem_252 (Z := fun y => ∀ G ∈ Z, eval y (S.aux_decl_411 n G) = 0) aux_sym_7933
    (fun y => ⟨fun h G s => (aux_sym_5404 G s y).symm.trans (aux_sym_4226 G s y h), fun h G s => aux_sym_3940 G s y
      (Finset.forall_mem_image.2 fun G' s' => (aux_sym_5404 G' s' y).trans (h G' s'))⟩)
    (fun c y h G s => by rw [eval_lem (S.aux_lem_27388 (aux_sym_4243 G s).2 n), h G s, mul_zero])
    (fun c y => ⟨c ^ δ, _root_.funext fun i => by
      have := eval_lem (((S.d n).f.hom i).map (S.d n).σ) c y
      rw [eval_map, eval_map] at this
      exact this⟩) hx e
  exact zero_dvd_iff.1 (((aux_sym_9087 r (Finset.mem_range.2 r1) y).trans (r2 _ aux_sym_6713)).symm.dvd.trans
    (_root_.map_dvd (eval y) (aux_sym_7089 r (Finset.mem_range.2 r1))))
theorem AuxNs706.aux_sym_62 (j : ℤ) {ι : Fin 3 → aux_sym_7951 S.auxDef_206 1} (h : ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (ι i) = S.ι n j i) : One f ι := by
  intro l Z aux_sym_7933 ne aux_sym_4243 inv t t' t0 z
  rcases eq_or_ne t' 0 with rfl | t1
  · exact ⟨0, (zero_smul _ _).symm⟩
  have k : ∀ t : Fin 2 → S.auxDef_206, (∀ G ∈ Z, eval (fun i => eval t (ι i)) G = 0) → ∀ᶠ n in auxDef_11078,
      AuxNs5436 (S.d n).f (S.d n).σ n (((S.d n).C.C (S.aux_sym_5807 n j)).aux_sym_283 (S.aux_sym_5049 n t)) := fun t z => by
    filter_upwards [hf.aux_sym_3986 aux_sym_7933 ne aux_sym_4243 inv, S.aux_eq_lem_5663 h t, (eventually_all_finset Z).2 fun G s => S.eventually_eval_iff_of_mvpoly_lem.1 (z G s)] with n a b c
    rw [b] at c
    rw [← S.aux_sym_10726]
    exact a _ c
  refine S.eq_of_eventually_lem t0 ?_
  filter_upwards [S.eventually_lt_lem_3 j, S.aux_lem_24751 t0, S.aux_lem_24751 t1, k t fun G s => (z G s).1, k t' fun G s => (z G s).2] with n a b c d e
  exact (S.d n).C.one _ a.le _ _ b c d e
end AuxNs274

theorem aux_lem_9998 : auxDef_600 := fun aux_sym_5256 fx δ S f hf => by
  refine ⟨S.aux_sym_3463 aux_sym_5256, fun u => ?_⟩
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 u)
  choose m ι q a1 a2 a3 using fun j : ℕ => S.aux_sym_187 j (b := δ * b) (((S.aux_sym_3054 j).and (eventually_lem_17 hb)).mono fun n a => by
    have := (not_le.1 a.2).le
    rw [AuxNs274.m, show S.aux_sym_5807 n 0 = S.j₀ n from S.aux_eq_lem_14557 n 0] at this
    rw [AuxNs274.m, S.aux_eq_lem_14557]
    exact a.1.2.2.trans (Nat.mul_le_mul_left _ this))
  choose φ aux_sym_8407 aux_sym_6691 using fun j => hf.aux_sym_302 j (a1 (j + 1)).2.hom.1 (a2 j) (a2 (j + 1))
  refine ⟨δ * b, m, ι, q, φ, ⟨a1, fun j => (aux_sym_6691 j).imp fun c e i => (e i).trans
    (congrArg (fun A => C c * bind₁ (ι j) A) (map_id _).symm)⟩, aux_sym_8407, fun i j d => ?_, fun j => hf.aux_sym_62 j (a2 j),
    fun j => ⟨fun z hz => S.eq_of_eventually_lem_3 ?_, S.aux_lem_7523 j⟩, fun j => fx δ S f hf j⟩
  · obtain ⟨n, c1, ⟨c2, aux_sym_10146⟩, aux_sym_10046, aux_sym_4544⟩ := ((eventually_iff_lem_25.1 (_root_.map_dvd (map (algebraMap S.auxDef_206 Q)) d)).and
      (((a3 i).and (a3 j)).and ((S.eventually_lt_lem_3 i).and (S.eventually_lt_lem_3 j)))).exists
    have := (S.d n).C.ne _ aux_sym_10046.le _ aux_sym_4544.le (of_mvpoly_ring_hom_lem_13 (S.d n).σ (by rw [← c2, ← aux_sym_10146]; exact c1))
    rw [S.aux_eq_lem_14557, S.aux_eq_lem_14557] at this
    omega
  · filter_upwards [S.eventually_eval_eq_lem hz, S.aux_eq_lem_5663 (a2 j) (z ∘ .inr)] with n ⟨_, _, _, x⟩ y using x.trans y.symm

end
end aux_sym_10004.AuxNs3998
