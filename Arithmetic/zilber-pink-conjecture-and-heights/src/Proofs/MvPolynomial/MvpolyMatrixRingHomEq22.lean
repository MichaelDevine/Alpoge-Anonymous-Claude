import Proofs.Matrix.MatrixFinrankSubmodule45
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxStruct26
open Matrix Module MvPolynomial aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 aux_sym_4418)
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x y : aux_sym_3583 D.n α} {x' y' : aux_sym_3583 D'.n α}
theorem aux_eq_lem_13510 (a) : aux_sym_297 e x x' (e a) = Sum.elim x x' a := by simp only [aux_sym_297, Function.comp_apply, Equiv.symm_apply_apply]
theorem aux_eq_lem_9479 (a) : aux_sym_297 e x x' (e (.inl a)) = x a := aux_eq_lem_13510 _
theorem aux_eq_lem_11551 (a) : aux_sym_297 e x x' (e (.inr a)) = x' a := aux_eq_lem_13510 _
variable (e) in
theorem aux_eq_lem_12433 (u : aux_sym_3583 E.n α) : ∃ x x', u = aux_sym_297 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [aux_eq_lem_9479, aux_eq_lem_11551]⟩
theorem aux_lem_16450 : aux_sym_297 e x x' = aux_sym_297 e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [aux_eq_lem_9479] using congrFun h (e (.inl a)),
    funext fun a => by simpa only [aux_eq_lem_11551] using congrFun h (e (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem aux_lem_28665 (f : α → β) : f ∘ aux_sym_297 e x x' = aux_sym_297 e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, aux_eq_lem_9479, aux_eq_lem_11551]
theorem aux_lem_4826 (P : α → Prop) : (∀ i, P (aux_sym_297 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, aux_eq_lem_9479, aux_eq_lem_11551])
end
section
variable {R : Type} [CommRing R] {x y : aux_sym_3583 D.n R} {x' y' : aux_sym_3583 D'.n R} {A A' : aux_sym_5046 D.n R} {B B' : aux_sym_5046 D'.n R}
theorem aux_lem_4899 : aux_sym_297 e x x' - aux_sym_297 e y y' = aux_sym_297 e (x - y) (x' - y') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Pi.sub_apply, aux_eq_lem_9479, aux_eq_lem_11551]
theorem aux_iff_lem_1433 : aux_sym_297 e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((aux_lem_4826 (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem aux_eq_lem_5667 (a b) : aux_sym_3452 e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [aux_sym_3452, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem aux_eq_lem_9546 : aux_sym_3452 e A B *ᵥ aux_sym_297 e x x' = aux_sym_297 e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, aux_eq_lem_9479, aux_eq_lem_11551, aux_eq_lem_5667, Fintype.sum_sum_type] <;> simp
theorem aux_eq_lem_13952 : aux_sym_3452 e A B * aux_sym_3452 e A' B' = aux_sym_3452 e (A * A') (B * B') := by
  simp only [aux_sym_3452, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem aux_eq_lem_6714 : aux_sym_3452 e (1 : aux_sym_5046 D.n R) 1 = 1 := by rw [aux_sym_3452, fromBlocks_one, reindex_apply, submatrix_one_equiv]
theorem aux_lem_2235 : aux_sym_3452 e A B = aux_sym_3452 e A' B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => let k := fromBlocks_inj.1 ((reindex e e).injective h); ⟨k.1, k.2.2.2⟩, fun h => by rw [h.1, h.2]⟩
theorem aux_eq_lem_12761 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (aux_sym_3452 e A B).map f = aux_sym_3452 e (A.map f) (B.map f) := by
  rw [aux_sym_3452, aux_sym_3452, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
end
theorem aux_iff_lem_415 {N : ℕ} {A A' : aux_sym_5046 D.n ℤ} {B B' : aux_sym_5046 D'.n ℤ} : aux_sym_2711 N (aux_sym_3452 e A B) (aux_sym_3452 e A' B') ↔ aux_sym_2711 N A A' ∧ aux_sym_2711 N B B' := by
  rw [aux_lem_1067, aux_lem_1067, aux_lem_1067, aux_eq_lem_12761 _ (map_zero _), aux_eq_lem_12761 _ (map_zero _), aux_lem_2235]
theorem aux_lem_9237 {N : ℕ} {A : aux_sym_5046 D.n ℤ} {B : aux_sym_5046 D'.n ℤ} (a : aux_sym_2711 N A 1) (b : aux_sym_2711 N B 1) : aux_sym_2711 N (aux_sym_3452 e A B) 1 := by
  rw [← aux_eq_lem_6714 (e := e)]; exact aux_iff_lem_415.2 ⟨a, b⟩
theorem aux_lem_28409 {N : ℕ} {A B : aux_sym_5046 D.n ℤ} (h : aux_sym_2711 N A B) (a : aux_sym_3583 D.n ℤ) : aux_sym_2711 N (ad D.L ℤ (A *ᵥ a)) (ad D.L ℤ (B *ᵥ a)) :=
  aux_lem_1067.2 (by
    rw [eq_of_ring_hom_lem_405, eq_of_ring_hom_lem_405]
    exact congrArg _ (funext fun i => ((RingHom.map_mulVec _ A a i).trans (by rw [aux_lem_1067.1 h])).trans
      (RingHom.map_mulVec _ B a i).symm))
theorem aux_eq_lem_7893 (u : ℕ → aux_sym_5046 D.n ℤ) (v : ℕ → aux_sym_5046 D'.n ℤ) : aux_sym_41 (fun N => aux_sym_3452 e (u N) (v N)) = aux_sym_3452 e (aux_sym_41 u) (aux_sym_41 v) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [aux_eq_lem_5667]
  refine (congrArg hat (funext fun N => aux_eq_lem_5667 (e := e) (A := u N) (B := v N) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, map_zero hat, map_zero hat, rfl]

variable {x y : aux_sym_3583 D.n ℝ} {x' y' : aux_sym_3583 D'.n ℝ}
theorem aux_sym_2493 {γ : aux_sym_5527 E.n} {a : aux_sym_5527 D.n} {b : aux_sym_5527 D'.n} (h : γ.1 = aux_sym_3452 e a.1 b.1) :
    aux_sym_47 γ (aux_sym_297 e x x') = aux_sym_297 e (aux_sym_47 a x) (aux_sym_47 b x') := by rw [aux_sym_47, h, aux_eq_lem_12761 _ Int.cast_zero, aux_eq_lem_9546]; rfl
theorem aux_iff_lem_1624 (h : auxDef_688 e) {a : aux_sym_3583 D.n ℚ} {a' : aux_sym_3583 D'.n ℚ} : aux_sym_8701 E (aux_sym_297 e x x') (aux_sym_297 e a a') ↔ aux_sym_8701 D x a ∧ aux_sym_8701 D' x' a' := by
  rw [aux_sym_8701, show aux_sym_8218 (aux_sym_297 e a a') = aux_sym_297 e (aux_sym_8218 a) (aux_sym_8218 a') from aux_lem_28665 Rat.cast, h.1, aux_eq_lem_9546, aux_iff_lem_1433]; rfl
theorem aux_eq_lem_13905 {κ κ' : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ) :
    aux_sym_2838 e θ θ' (aux_sym_297 e x x') = fun p => θ x p.1 * θ' x' p.2 := funext fun p => by simp only [aux_sym_2838, aux_eq_lem_9479, aux_eq_lem_11551]

theorem pm (lp : aux_sym_7822) : aux_sym_5904 := fun D D' E e h T T' => by
  obtain ⟨l1, aux_sym_1247, -⟩ := lp D D' E e h
  refine ⟨⟨fun σ z z' w => ∃ x y u x' y' u', T.AuxNs1714 σ x y u ∧ T'.AuxNs1714 σ x' y' u' ∧ z = aux_sym_297 e x x' ∧ z' = aux_sym_297 e y y' ∧
    ∀ N, 0 < N → aux_sym_2711 N (w N) (aux_sym_3452 e (u N) (u' N)), ?_, fun z hz z' w => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := T.wf _ _ _ _ m
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := T'.wf _ _ _ _ m'
    refine ⟨(h.2.1 _ _).2 ⟨a1, aux_sym_8407⟩, (h.2.1 _ _).2 ⟨a2, aux_sym_6691⟩, aux_lem_30736 (c 3 three_pos) (aux_lem_9237 a3 aux_sym_5404), fun N N' p d =>
      aux_lem_30736 (c N (Nat.pos_of_dvd_of_pos d p)) (aux_lem_30736 (aux_iff_lem_415.2 ⟨aux_sym_6438 N N' p d, aux_sym_9087 N N' p d⟩) (aux_lem_4726 (aux_sym_9260 d (c N' p)))),
      fun N p a => ?_⟩
    obtain ⟨a, a', rfl⟩ := aux_eq_lem_12433 e a
    refine ⟨aux_lem_30736 (aux_sym_6724 (c N p) aux_sym_6933) (aux_lem_30736 ?_ (aux_lem_4726 (aux_sym_6724 (aux_lem_28409 (c N p) _) (c N p)))), fun k i => ?_⟩
    · rw [aux_eq_lem_9546, h.1, h.1, aux_eq_lem_13952, aux_eq_lem_13952]; exact aux_iff_lem_415.2 ⟨(aux_sym_6135 N p a).1, (aux_sym_7089 N p a').1⟩
    · rw [show aux_sym_7755 (aux_sym_297 e a a') = aux_sym_297 e (aux_sym_7755 a) (aux_sym_7755 a') from aux_lem_28665 Int.cast] at k
      have k' := fun z s z' s' => (aux_iff_lem_1624 h).1 (k (aux_sym_297 e z z') ((h.2.1 _ _).2 ⟨s, s'⟩))
      have : ∀ i, (N : ℤ) ∣ (aux_sym_3452 e (u N) (u' N) *ᵥ aux_sym_297 e a a' - aux_sym_297 e a a') i := by
        rw [aux_eq_lem_9546, aux_lem_4899]
        exact (aux_lem_4826 _).2 ⟨(aux_sym_6135 N p a).2 fun z s => (k' z s x' aux_sym_8407).1, (aux_sym_7089 N p a').2 fun z s => (k' x a1 z s).2⟩
      have := dvd_add (aux_lem_32960 (c N p) (aux_sym_297 e a a') i) (this i)
      rwa [← Pi.add_apply, sub_add_sub_cancel] at this
  · obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 e z
    obtain ⟨s, s'⟩ := (h.2.1 _ _).1 hz
    constructor
    · rintro ⟨_, y, u, _, y', u', m, m', q, rfl, c⟩
      obtain ⟨rfl, rfl⟩ := aux_lem_16450.1 q
      obtain ⟨a, a1, rfl, a2⟩ := (T.one _ s _ _).1 m
      obtain ⟨b, aux_sym_8407, rfl, aux_sym_6691⟩ := (T'.one _ s' _ _).1 m'
      obtain ⟨γ, g⟩ := aux_sym_1247 a b
      exact ⟨γ, (l1 3 γ dvd_rfl).2 ⟨a, a1, b, aux_sym_8407, g⟩, (aux_sym_2493 g).symm, fun N p =>
        aux_lem_30736 (c N p) (by rw [g]; exact aux_iff_lem_415.2 ⟨a2 N p, aux_sym_6691 N p⟩)⟩
    · rintro ⟨γ, g, rfl, c⟩
      obtain ⟨a, a1, b, aux_sym_8407, g⟩ := (l1 3 γ dvd_rfl).1 g
      rw [g] at c
      exact ⟨x, _, fun _ => a.1, x', _, fun _ => b.1, (T.one _ s _ _).2 ⟨a, a1, rfl, fun _ _ => aux_sym_6933⟩,
        (T'.one _ s' _ _).2 ⟨b, aux_sym_8407, rfl, fun _ _ => aux_sym_6933⟩, rfl, aux_sym_2493 g, c⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨v, a, a'⟩ := T.inv _ _ _ _ m
    obtain ⟨v', b, b'⟩ := T'.inv _ _ _ _ m'
    exact ⟨fun N => aux_sym_3452 e (v N) (v' N), ⟨y, x, v, y', x', v', a, b, rfl, rfl, fun _ _ => aux_sym_6933⟩, fun N p =>
      aux_lem_30736 (aux_sym_6724 aux_sym_6933 (c N p)) (by rw [aux_eq_lem_13952]; exact aux_lem_9237 (a' N p) (b' N p))⟩
  · rintro σ σ' _ _ _ w w' ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ ⟨_, z, v, _, z', v', k, k', q, rfl, c'⟩
    obtain ⟨rfl, rfl⟩ := aux_lem_16450.1 q
    exact ⟨x, z, _, x', z', _, T.mul _ _ _ _ _ _ _ m k, T'.mul _ _ _ _ _ _ _ m' k', rfl, rfl, fun N p => by
      rw [← aux_eq_lem_13952]; exact aux_sym_6724 (c' N p) (c N p)⟩
  · rintro M σ _ _ w p d ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ z hz
    obtain ⟨z, z', rfl⟩ := aux_eq_lem_12433 e z
    obtain ⟨t, v, a, a'⟩ := T.tot M _ _ _ _ p d m z ((h.2.1 _ _).1 hz).1
    obtain ⟨t', v', b, b'⟩ := T'.tot M _ _ _ _ p d m' z' ((h.2.1 _ _).1 hz).2
    exact ⟨_, fun N => aux_sym_3452 e (v N) (v' N), ⟨z, t, v, z', t', v', a, b, rfl, rfl, fun _ _ => aux_sym_6933⟩,
      aux_lem_30736 (aux_iff_lem_415.2 ⟨a', b'⟩) (aux_lem_4726 (c M p))⟩

theorem aux_lem_6387 {T : AuxNs3698 D} {T' : AuxNs3698 D'} {P : AuxNs3698 E} (i : AuxNs6722 e T T' P) {σ u v w} {N : ℕ} (p : 0 < N)
    (c : aux_sym_2711 N (w N) (aux_sym_3452 e (u N) (v N))) (h : P.aux_sym_2561 σ w N (aux_sym_297 e x x') (aux_sym_297 e y y')) : T.aux_sym_2561 σ u N x y ∧ T'.aux_sym_2561 σ v N x' y' := by
  obtain ⟨w', m, c'⟩ := h
  obtain ⟨_, _, u', _, _, v', a, b, q, q', k⟩ := (i _ _ _ _).1 m
  obtain ⟨rfl, rfl⟩ := aux_lem_16450.1 q
  obtain ⟨rfl, rfl⟩ := aux_lem_16450.1 q'
  have := aux_iff_lem_415.1 (aux_lem_30736 (aux_lem_4726 (k N p)) (aux_lem_30736 c' c))
  exact ⟨⟨u', a, this.1⟩, v', b, this.2⟩
theorem aux_mem_lem_1806 (m0 : aux_sym_67) {T : AuxNs3698 D} {σ u} {M : ℕ} (m : T.AuxNs1714 σ x y u) (p : 0 < M) (d : 3 ∣ M) :
    ∀ z' ∈ D.X, ∃ z, T.aux_sym_2561 σ u M z z' := fun z' s =>
  let ⟨_, _, a, b⟩ := (m0 D T σ x y u m).1
  (T.tot M _ _ _ _ p d a z' s).imp fun z => (b M p z z').2
theorem aux_decl_96 {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (B : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ a b : κ → ℂ, aux_sym_5591 (fun i => σ (a i)) (B *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  have q := h.eval₂ (C.comp σ.toRingHom) (fun i => ∑ j, C (B i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at q
  refine ⟨_, q, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e1 : (eval b).comp (C.comp σ.toRingHom) = σ.toRingHom := RingHom.ext fun _ => eval_C _
  have e2 : (fun i => eval b (∑ j, C (B i j) * MvPolynomial.X j)) = fun i => s * (σ.toRingHom ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e1, e2, aux_sym_9078.aux_sym_918.of_mvpoly_lem_378 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← eval₂_comp]
  exact σ.map_eq_zero_iff.symm
theorem of_matrix_ring_hom_lem_10 {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {R : A → A → Prop} {σ : ℂ ≃+* ℂ} (B : Matrix κ κ ℂ)
    (h : ∀ x x', R x x' → x ∈ X ∧ x' ∈ X ∧ aux_sym_5591 (fun i => σ (θ x i)) (B *ᵥ θ x')) (o : ∀ x' ∈ X, ∃ x, R x x')
    (w : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) W) : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) (aux_sym_4418 R W) := by
  obtain ⟨S, a, rfl⟩ := w
  refine ⟨{g ∈ aux_sym_4243 θ | ∃ f ∈ S, ∀ x x', R x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left, Set.ext fun x' =>
    ⟨fun ⟨x, b, r⟩ => ⟨(h _ _ r).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩, fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := o x' b.1
  refine ⟨x, ⟨(h _ _ r).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := aux_decl_96 σ B h1
  exact (e _ _ (h _ _ r).2.2).2 (b.2 (fun z => eval (θ z) Q) ⟨⟨k, Q, q, fun _ => trivial, rfl⟩, _, c,
    fun _ _ r => e _ _ (h _ _ r).2.2⟩)
theorem aux_lem_12394 {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : ℂ ≃+* ℂ} {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {a a' : κ → ℂ}
    {b b' : κ' → ℂ} (h : aux_sym_5591 (fun i => σ (a i)) (A *ᵥ a')) (h' : aux_sym_5591 (fun i => σ (b i)) (B *ᵥ b')) :
    aux_sym_5591 (fun p : κ × κ' => σ (a p.1 * b p.2)) ((of fun p q => A p.1 q.1 * B p.2 q.2) *ᵥ fun q : κ × κ' => a' q.1 * b' q.2) := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨t, t0, e'⟩ := h'
  refine ⟨s * t, mul_ne_zero s0 t0, funext fun p => .trans (b := (A *ᵥ a') p.1 * (B *ᵥ b') p.2) ?_ ?_⟩
  · simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [e, e', Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem aux_decl_444 (pd : AuxNs217) (pm : aux_sym_5904) (aux_sym_9240 : auxDef_3615) (m0 : aux_sym_67) : aux_sym_5976 := fun D D' C C' => by
  obtain ⟨E, e, h⟩ := pd D D'
  obtain ⟨P, i⟩ := pm D D' E e h (auxDef_13783 C) (auxDef_13783 C')
  refine ⟨E, e, P, h, i, fun M σ z z' w p d m W => ?_⟩
  have k := aux_sym_9240 D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨x, y, u, x', y', v, a, b, -, -, c⟩ := (i _ _ _ _).1 m
  obtain ⟨A, -, a'⟩ := C.lin M σ x y u p d a
  obtain ⟨B, -, b'⟩ := C'.lin M σ x' y' v p d b
  rw [k, k]
  refine of_matrix_ring_hom_lem_10 (σ := σ) (of fun p q => A p.1 q.1 * B p.2 q.2) (fun s t r =>
    ⟨(P.wf _ _ _ _ r.choose_spec.1).1, (P.wf _ _ _ _ r.choose_spec.1).2.1, ?_⟩) (aux_mem_lem_1806 m0 m p d)
  obtain ⟨s, s', rfl⟩ := aux_eq_lem_12433 e s
  obtain ⟨t, t', rfl⟩ := aux_eq_lem_12433 e t
  obtain ⟨⟨u', r1, r2⟩, v', aux_sym_1252, aux_sym_8663⟩ := aux_lem_6387 i p (c M p) r
  rw [aux_eq_lem_13905, aux_eq_lem_13905]
  exact aux_lem_12394 ((a' s (C.wf _ _ _ _ r1).1).2 t u' r1 r2) ((b' s' (C'.wf _ _ _ _ aux_sym_1252).1).2 t' v' aux_sym_1252 aux_sym_8663)

end aux_sym_6671.aux_sym_2902.AuxStruct26
