import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomSubset
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D aux_sym_10583.aux_sym_9015 Set
variable {N L W c₀ p₀ : ℕ}
theorem aux_sym_2354 (h : 2 ≤ W) {a b : ℕ} (k : a ≤ b) : W ^ a ≤ W ^ b := Nat.pow_le_pow_right (by omega) k
theorem aux_lem_19528 (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a < c ∧ b < c) : x + y ≤ W ^ c := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt k.1)
  have := p.trans (aux_sym_2354 h (Nat.le_of_lt_succ k.1))
  have := q.trans (aux_sym_2354 h (Nat.le_of_lt_succ k.2))
  rw [pow_succ]; nlinarith
theorem aux_sym_611 (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a + b ≤ c) : x * y ≤ W ^ c :=
  (Nat.mul_le_mul p q).trans ((pow_add W a b).ge.trans (aux_sym_2354 h k))
theorem aux_lem_31648 (h : 2 ≤ W) {x a b c : ℕ} (p : x ≤ W ^ a) (k : a * b ≤ c) : x ^ b ≤ W ^ c :=
  (Nat.pow_le_pow_left p b).trans ((pow_mul W a b).ge.trans (aux_sym_2354 h k))
theorem aux_le_lem_6725 (h : 2 ≤ W) {a : ℕ} (k : 1 ≤ a) : 2 ≤ W ^ a := h.trans (Nat.le_self_pow (by omega) W)
namespace AuxNs6111
variable (w : AuxNs6111 N L W c₀ p₀) {I : Type} (cc : I → w.μ.X → aux_sym_7787) (ε : ℝ)
def aux_sym_6746 (j : ℕ) (t : Fin (w.n j)) : (Fin N → aux_sym_7787) → aux_sym_7787 := aux_sym_5955 (w.f' j) (w.A j t) (w.m j)
def aux_sym_995 (j : ℕ) : aux_sym_3505 N := fun a b => ∀ t i, w.μ.aux_sym_246 (cc i) (w.aux_sym_6746 j t) a b ≤ ε
def aux_sym_7106 (j n : ℕ) : aux_sym_3505 N := fun a b => (∃ a₀ b₀, w.Dg a₀ b₀ ∧ a = aux_sym_1032 w.f 0 a₀ j) ∧ AuxNs149 w.f' j n b ∧
  aux_decl_307 (aux_sym_1032 w.f' j b n) ≤ w.U + w.U ∧ ∀ i < n, w.aux_sym_995 cc ε (j + i) (aux_sym_1032 w.f j a i) (aux_sym_1032 w.f' j b i)
def aux_sym_4122 : Prop := ∀ j < L, ∀ a₀ b₀, w.Dg a₀ b₀ → ∀ y y', den (w.f' j) y ≠ 0 → den (w.f' j) y' ≠ 0 →
  aux_sym_47 (w.f' j) y = aux_sym_47 (w.f' j) y' → w.aux_sym_995 cc ε j (aux_sym_1032 w.f 0 a₀ j) y → w.aux_sym_995 cc ε j (aux_sym_1032 w.f 0 a₀ j) y' → y = y'
structure AuxStruct50 [Fintype I] (e : ℕ) : Prop where
  s : aux_sym_2788 w.f L W w.U
  s' : aux_sym_2788 w.f' L W w.U
  e1 : c₀ + 2 ≤ e
  mem : ∀ i x, cc i x ∈ w.E
  card : W ^ c₀ * Fintype.card I ≤ W ^ e
  aux_sym_1952 : w.aux_sym_4122 cc (1 / (W ^ e : ℕ) + 1 / (W ^ e : ℕ))
theorem aux_lem_14264 (h : 2 ≤ W) {j : ℕ} (hj : j < L) (t) {e : ℕ} (he : c₀ + 2 ≤ e) :
    AuxNs790 w.E (W ^ e) (w.aux_sym_6746 j t) (aux_sym_1602 (w.f' j) 0 ^ w.m j) :=
  have d := w.deg j hj
  have k := w.aux_sym_3807 j hj
  ⟨w.A j t, (k.2.2.2 t).1, pow_mem (S := intermediateFieldMvpolySubringDef w.E _) (aux_lem_764 d.2.2.2 0) _, (k.2.2.2 t).2.trans (aux_sym_2354 h (by omega)),
    (totalDegree_pow _ _).trans (aux_sym_611 h k.2.1 ((mvpoly_le_lem_146 _ _).trans (d.2.2.1.trans_le d.2.1)) he),
    fun y _ => by rw [map_pow]; exact congrArg (_ / · ^ _) (aux_eq_lem_1660 _ _ y).symm⟩
theorem aux_sym_3777 (h : 2 ≤ W) {e : ℕ} (he : c₀ + 1 ≤ e) : w.U + w.U ≤ w.θ * (W ^ e : ℕ) := by
  have t : 0 < w.θ := pos_of_mul_pos_left (one_pos.trans_le (w.hU.1.trans w.hU.2)) (by positivity)
  have : ((W ^ c₀ + W ^ c₀ : ℕ) : ℝ) ≤ (W ^ e : ℕ) := Nat.cast_le.2 (aux_lem_19528 h le_rfl le_rfl ⟨he, he⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this t.le)
  push_cast; linarith [w.hU.2]
theorem aux_exists_lem_589 (hq : aux_sym_7776) (aux_sym_8905 : cardDef_83) (aux_sym_9439 : finrankDef_43) (h : 2 ≤ W) (hp : W ^ c₀ ≤ p₀) :
    ∃ (I : Type) (_ : Fintype I) (cc : I → w.μ.X → aux_sym_7787), w.AuxStruct50 cc (8 * (c₀ + 2)) := by
  haveI := w.fin
  have u := w.aux_sym_3777 h (e := c₀ + 2) (by omega)
  have u1 := w.hU.1
  have aux_sym_2948 : 4 ≤ W ^ (c₀ + 2) := aux_sym_611 h (aux_le_lem_6725 h le_rfl) (aux_le_lem_6725 h le_rfl) (by omega)
  obtain ⟨cc, c1, c2⟩ := aux_lem_25660 aux_sym_8905 aux_sym_9439 w.μ w.finrank_fld_4.2 N aux_sym_2948 (by linarith)
  refine ⟨_, _, cc, ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => ⟨(w.deg j k).1, (w.deg j k).2.1⟩, fun j k a => (w.cr j k a).1⟩,
    ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => (w.deg j k).2.2.1 ▸ ⟨(w.deg j k).1, (w.deg j k).2.1⟩,
      fun j k a => (w.cr j k a).2⟩, by omega, c1, aux_sym_611 h le_rfl ((Fintype.card_fin _).trans_le (aux_lem_19528 h (aux_sym_611 h
        (aux_le_lem_6725 h le_rfl) (aux_lem_31648 h le_rfl le_rfl) le_rfl) (pow_zero W).ge (c := 4 * c₀ + 10) (by omega))) (by omega),
    fun j hj a₀ b₀ d y y' n n' e k k' => ?_⟩
  obtain ⟨-, o, d⟩ := w.dg _ _ d
  obtain ⟨-, -, d1, d2, d3⟩ := d j hj.le
  have o := o j hj
  rw [zero_add] at o
  have le : 1 / ((W ^ (8 * (c₀ + 2)) : ℕ) : ℝ) + 1 / (W ^ (8 * (c₀ + 2)) : ℕ) ≤ 1 / ((W ^ (c₀ + 2) : ℕ) : ℝ) ^ 7 := by
    have p : (4 : ℝ) ≤ (W ^ (c₀ + 2) : ℕ) := by exact_mod_cast aux_sym_2948
    rw [mul_comm 8, pow_mul, Nat.cast_pow _ 8, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ 7]
    nlinarith [pow_pos (show (0 : ℝ) < (W ^ (c₀ + 2) : ℕ) by linarith) 7]
  obtain ⟨x, hx⟩ := c2 (Fin (w.n j) × Bool) Finset.univ (fun p => w.aux_sym_6746 j p.1) _ _ (fun p => cond p.2 y' y)
    (by simpa using aux_sym_611 h (w.aux_sym_3807 j hj).1 (aux_le_lem_6725 h le_rfl) (by omega)) d2 fun p _ =>
      ⟨div_mem (eval_mem_of_mvpoly_lem_2 ((w.aux_sym_3807 j hj).2.2.2 _).1 fun l => (d1 l).2) (pow_mem ((congrArg (· ∈ w.E) (aux_eq_lem_1660 _ 0 _)).mp
        (eval_mem_of_mvpoly_lem_2 (aux_lem_764 (w.deg j hj).2.2.2 0) fun l => (d1 l).2)) _), div_ne_zero (d3 hj _).1 (pow_ne_zero _ o),
        (d3 hj _).2.trans (by linarith), fun i => le_trans (by rcases p with ⟨t, _ | _⟩; exacts [k t i, k' t i]) le⟩
  exact (w.aux_sym_3807 j hj).2.2.1 _ (w.μ.aux_sym_2268 x) (fun m a b => w.μ.int x m a (b.trans hp)) y y' n n' e fun t =>
    ⟨_, hx (t, false) (Finset.mem_univ _), hx (t, true) (Finset.mem_univ _)⟩
variable {w cc ε} {j n : ℕ} {a b : Fin N → aux_sym_7787}
theorem aux_sym_7106.left (h : w.aux_sym_7106 cc ε j n a b) (k : j + n ≤ L) : AuxNs149 w.f j n a ∧ aux_decl_307 (aux_sym_1032 w.f j a n) ≤ w.U + w.U := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, -⟩ := h
  obtain ⟨o, -, d⟩ := w.dg _ _ d
  have := o.shift k
  have e := (d _ k).1
  rw [aux_eq_lem_6627] at e
  rw [zero_add] at this e
  exact ⟨this, by linarith [w.hU.1]⟩
theorem aux_sym_7106.shift (s : aux_sym_2788 w.f' L W w.U) (h : w.aux_sym_7106 cc ε j n a b) (k : j + n ≤ L) {i t : ℕ} (l : i + t ≤ n) :
    w.aux_sym_7106 cc ε (j + i) t (aux_sym_1032 w.f j a i) (aux_sym_1032 w.f' j b i) := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, o, e, c⟩ := h
  refine ⟨⟨a₀, b₀, d, by rw [aux_eq_lem_6627, zero_add]⟩, o.shift l, ?_, fun u hu => ?_⟩
  · rw [← aux_eq_lem_6627]; exact s.aux_sym_5037 (zero_le_one.trans s.one) k o e l
  · rw [← aux_eq_lem_6627 (j := j), ← aux_eq_lem_6627 (j := j), add_assoc]; exact c _ (by omega)
theorem aux_sym_7106.le (s : aux_sym_2788 w.f' L W w.U) (h : w.aux_sym_7106 cc ε j n a b) (k : j + n ≤ L) {t : ℕ} (l : t ≤ n) : w.aux_sym_7106 cc ε j t a b :=
  h.shift s k (i := 0) (by omega)
theorem aux_eq_lem_13393 (w : AuxNs6111 N L W c₀ p₀) (k : j + n ≤ L) : (aux_sym_333 w.f' j n).d = (aux_sym_333 w.f j n).d :=
  aux_eq_lem_16637 fun i _ => (w.deg _ (by omega)).2.2.1
end AuxNs6111
theorem aux_eq_lem_3572 {f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N} {j n : ℕ} {b b' : Fin N → aux_sym_7787} (e : aux_sym_47 (f j) b = aux_sym_47 (f j) b')
    (d : den (f j) b' ≠ 0) (o : AuxNs149 f j (n + 1) b) : AuxNs149 f j (n + 1) b' ∧ aux_sym_1032 f j b' (n + 1) = aux_sym_1032 f j b (n + 1) := by
  have k : ∀ t, aux_sym_1032 f j b' (t + 1) = aux_sym_1032 f j b (t + 1) := fun t => by
    induction t with
    | zero => exact e.symm
    | succ t ih => exact congrArg (aux_sym_47 _) ih
  refine ⟨fun i hi => ?_, k n⟩
  cases i with
  | zero => exact d
  | succ i => rw [k]; exact o _ hi
def AuxNs459 (N e n κ m : ℕ) : Prop := ∀ L W c₀ p₀ (w : AuxNs6111 N L W c₀ p₀) (I : Type) [Fintype I] (cc : I → w.μ.X → aux_sym_7787), w.AuxStruct50 cc e →
  ∀ j, j + n ≤ L → aux_sym_774 (AuxNs6466 (w.aux_sym_7106 cc (1 / (W ^ e : ℕ)) j n) (W ^ κ)) m
theorem aux_le_lem_1962 (g1 : aux_sym_10825) (int : mvpolyAevalEvalDef_3) (dom : AuxNs3028) (deg : auxDef_13858) (fix : auxDef_10392) (aux_sym_3986 : auxDef_11769) {e n κ m : ℕ} (hm : N ≤ m) (hκ : 1 ≤ κ)
    (H : AuxNs459 N e n κ (m + 1)) : ∃ n' κ', 1 ≤ κ' ∧ AuxNs459 N e n' κ' m := by
  obtain ⟨c₁, g1⟩ := aux_le_lem_10183 g1 N
  obtain ⟨c₂, nb⟩ := aux_le_lem_341 deg dom fix N
  obtain ⟨c₃, aux_sym_3986⟩ := mvpoly_finrank_ne_zero_lem aux_sym_3986 N
  obtain ⟨c₄, co⟩ := aux_lem_235 int dom N
  obtain ⟨a, aux_sym_10896⟩ : ∃ a, a = κ * c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨n₁, en⟩ : ∃ a, a = e * c₃ := ⟨_, rfl⟩
  obtain ⟨t, aux_sym_4369⟩ : ∃ t, t = κ + e + 2 * (n₁ + 1) * c₃ + 4 := ⟨_, rfl⟩
  refine ⟨a + n + (n₁ + 1), t * c₄ + t + 2 * a + 1 + κ * c₁ + 1, by omega, fun L W c₀ p₀ w I _ cc B j hj Ω _ _ _ ξ η i o => ?_⟩
  haveI := w.fin
  have h := B.s.two
  have aux_sym_1183 := aux_le_lem_6725 h hκ
  by_contra! r
  replace r : ((m + 1 : ℕ) : ℕ∞) ≤ aux_sym_332 aux_sym_7787 (Sum.elim ξ η) := Order.add_one_le_of_lt r
  have H := H L W c₀ p₀ w I cc B
  have aux_sym_6713 := g1 _ (W ^ (t * c₄ + t + 2 * a + 1)) _ _ Ω ξ η aux_sym_1183 ((H j (by omega)).top i (o.aux_sym_7754 (fun _ _ p => p.le B.s' hj
    (by omega)) (aux_sym_2354 h (by omega))) r) (fun _ _ p => p.le B.s' hj (by omega))
    (o.aux_sym_7754 (fun _ _ p => p) (aux_lem_19528 h le_rfl (aux_lem_31648 h le_rfl le_rfl) (by omega)))
  obtain ⟨aux_sym_9003, aux_sym_6212⟩ := aux_sym_6713.aux_decl_7 fun _ _ p => ⟨(p.left hj).1, p.2.1⟩
  have aux_sym_5807 : ∀ s ≤ a, AuxNs4233 (aux_sym_1032 w.f j ξ s) (aux_sym_1032 w.f' j η s) (W ^ (t * c₄ + t)) (w.aux_sym_7106 cc _ (j + s) (n + (n₁ + 1))) ∧
      AuxNs292 (aux_sym_1032 w.f j ξ s) ∧ ((m + 1 : ℕ) : ℕ∞) ≤ aux_sym_332 aux_sym_7787 (Sum.elim (aux_sym_1032 w.f j ξ s) (aux_sym_1032 w.f' j η s)) ∧
      Top (AuxNs6466 (w.aux_sym_7106 cc (1 / (W ^ e : ℕ)) (j + s) n) (W ^ κ)) (Sum.elim (aux_sym_1032 w.f j ξ s) (aux_sym_1032 w.f' j η s)) := fun s hs => by
    have l : s ≤ a + n + (n₁ + 1) := by omega
    have g := AuxNs4233.push (w.aux_eq_lem_13393 (j := j) (n := s) (by omega)) (aux_sym_6713.mono (fun _ _ p => p) (aux_sym_611 h le_rfl (aux_sym_611 h
      (aux_le_lem_6725 h le_rfl) (B.s.aux_le_lem_6814 (by omega)).2 le_rfl) (a := t * c₄ + t) (by omega))) (aux_sym_9003.le l).aux_sym_333.1 (aux_sym_6212.le l).aux_sym_333.1
      (P' := w.aux_sym_7106 cc _ (j + s) (n + (n₁ + 1))) fun x y p => ⟨((p.left hj).1.le l).aux_sym_333.1, (p.2.1.le l).aux_sym_333.1, by
        rw [((p.left hj).1.le l).aux_sym_333.2, (p.2.1.le l).aux_sym_333.2]; exact p.shift B.s' hj (by omega)⟩
    rw [(aux_sym_9003.le l).aux_sym_333.2, (aux_sym_6212.le l).aux_sym_333.2] at g
    have i' := aux_iff_lem_1351.2 ((aux_iff_lem_1351.1 i).trans (aux_le_lem_6629 (aux_subset_lem_99 dom (aux_sym_9003.le l))))
    have r' := r.trans (aux_le_lem_6629 (aux_subset_lem_47 (aux_subset_lem_99 dom (aux_sym_9003.le l)) (aux_subset_lem_99 dom (aux_sym_6212.le l))))
    exact ⟨g, i', r', (H _ (by omega)).top i' (g.mono (fun _ _ p => p.le B.s' (by omega) (by omega))
      (aux_sym_2354 h (by omega))).on r'⟩
  obtain ⟨s, hs, η', aux_sym_2778, y2, h_step_28263⟩ := nb _ _ w.f w.f' j a Ω ξ η aux_sym_1183 (fun _ h => h.1) (aux_sym_9003.le (by omega)) (aux_sym_6212.le (by omega))
    (aux_sym_5807 a le_rfl).2.2.2 (lt_of_lt_of_le (by norm_cast; omega) (aux_sym_5807 a le_rfl).2.2.1)
    ((aux_lem_31648 h le_rfl le_rfl).trans_lt ((Nat.pow_lt_pow_right h (by omega)).trans_le (B.s'.aux_le_lem_6814 (by omega)).1))
  obtain ⟨g, i', -, aux_sym_5862⟩ := aux_sym_5807 s hs.le
  have h_step_53960 := aux_sym_6212 s (by omega)
  have l1 : j + s + (n₁ + 1) ≤ L := by omega
  have aux_sym_1247 : j + s + (n + (n₁ + 1)) ≤ L := by omega
  have aux_sym_2187 : j + s < L := by omega
  replace g := g.mono (fun _ _ p => p.le B.s' aux_sym_1247 (Nat.le_add_left _ n)) le_rfl
  have d := B.s.aux_le_lem_6814 l1
  have d' := aux_lem_31648 h d.2 (b := c₃) le_rfl
  have e1 := B.e1
  have aux_sym_10448 : ∀ x y, w.aux_sym_7106 cc (1 / (W ^ e : ℕ)) (j + s) (n₁ + 1) x y → aux_sym_10453 (aux_sym_333 w.f (j + s) (n₁ + 1)) (w.U + w.U) x :=
    fun x y p => B.s.aux_sym_10448 l1 (p.left l1).1 (p.left l1).2
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_3986 _ _ _ _ w.μ _ _ Ω _ _ (W ^ e) _ (1 / (W ^ e : ℕ)) (Fin (w.n (j + s)) × I) (fun p => cc p.2)
    (fun p => w.aux_sym_6746 _ p.1) (aux_le_lem_6725 h (by omega)) ((aux_lem_31648 h le_rfl (by omega)).trans d.1) (w.aux_eq_lem_13393 l1)
    (w.finrank_fld_4.1.trans (Nat.le_self_pow (by omega) W)) (by linarith [w.hU.1]) (w.aux_sym_3777 h (by omega)) i'
    (fun p => ⟨_, w.aux_lem_14264 h aux_sym_2187 p.1 e1, by rw [map_pow, aux_eq_lem_1660]; exact pow_ne_zero _ h_step_53960⟩)
    (g.mono (fun x y p => ⟨aux_sym_10448 x y p, B.s'.aux_sym_10448 l1 p.2.1 p.2.2.1, fun u => p.2.2.2 0 (by omega) u.1 u.2⟩)
      (d'.trans (aux_sym_2354 h (by omega))))
  rw [Fintype.card_prod, Fintype.card_fin] at aux_sym_1323
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := co (W ^ t) _ _ Ω _ _ η' q (aux_le_lem_6725 h (by omega)) (fun _ p => p.1.trans (aux_sym_2354 h (by omega)))
    (aux_lem_19528 h (aux_sym_1323.trans (aux_sym_611 h ((Nat.mul_le_mul_right _ (w.aux_sym_3807 _ aux_sym_2187).1).trans B.card) d' le_rfl))
      (aux_sym_611 h (aux_le_lem_6725 h le_rfl) (B.s'.deg _ aux_sym_2187).2 le_rfl) (by omega)) aux_sym_5862 h_step_53960 aux_sym_2778 y2 h_step_28263 aux_sym_1492
  obtain ⟨x, y, p, aux_sym_5336, aux_sym_5555⟩ := g ρ (r1.trans (aux_lem_31648 h le_rfl (by omega))) r2
  obtain ⟨y', aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := aux_sym_1252 x y aux_sym_5336 aux_sym_5555 (p.2.1 0 (by omega))
  obtain ⟨h_step_36088, h_step_43116⟩ := aux_eq_lem_3572 h_step_14060 aux_sym_6603 p.2.1
  have := aux_sym_4257 x y' aux_sym_619 aux_sym_2634 (aux_sym_10448 x y p) (B.s'.aux_sym_10448 l1 h_step_36088 (h_step_43116 ▸ p.2.2.1))
  obtain ⟨⟨a₀, b₀, dg, rfl⟩, p1, -, p2⟩ := p
  exact aux_sym_7014 (B.aux_sym_1952 _ aux_sym_2187 a₀ b₀ dg y y' (p1 0 (by omega)) aux_sym_6603 h_step_14060
    (fun u v => (p2 0 (by omega) u v).trans (le_add_of_nonneg_right (by positivity))) fun u v => this (u, v)).symm
theorem aux_sym_1247 (g1 : aux_sym_10825) (int : mvpolyAevalEvalDef_3) (dom : AuxNs3028) (deg : auxDef_13858) (fix : auxDef_10392) (aux_sym_3986 : auxDef_11769) (N e : ℕ) :
    ∃ n κ, 1 ≤ κ ∧ AuxNs459 N e n κ N := by
  have : ∀ t ≤ N, ∃ n κ, 1 ≤ κ ∧ AuxNs459 N e n κ (N + t) := fun t ht => by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ η _ _ => by simpa using card_lem_15 (Sum.elim ξ η)⟩
    | of_succ t _ ih =>
      obtain ⟨n, κ, a, b⟩ := ih
      exact aux_le_lem_1962 g1 int dom deg fix aux_sym_3986 (by omega) a b
  exact this 0 N.zero_le

end aux_sym_10004.K
