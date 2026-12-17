import Proofs.Padic.PadicMatrixLocalRingLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix AuxStruct54 K
open aux_sym_7836 (AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_9078 (aux_sym_5591)
variable {D : AuxStruct54} {p N : ℕ} {a b t t' κ γ : aux_sym_5046 D.n (aux_sym_1633 p)} [Fact p.Prime] {C : D.AuxNs171}

structure AuxStruct224 (e : aux_sym_6649 D C p) : Prop where
  h3 : 3 < p
  refl : ∀ {P : aux_sym_3628 e}, P.AuxNs149 → aux_sym_22 P P
  pt : ∀ {P : aux_sym_3628 e}, P.AuxNs149 → ∃ E c x, aux_sym_6738 (⟨P.y, P.a, E⟩ : aux_sym_3628 e) c x 1
  free : ∀ {P : aux_sym_3628 e}, P.AuxNs149 → ∀ k ∈ aux_sym_8795 D p 3, aux_sym_22 P (P.aux_decl_212 k) → k = 1
  symm : ∀ {P Q : aux_sym_3628 e}, aux_sym_22 P Q → aux_sym_22 Q P
  trans : ∀ {P Q T : aux_sym_3628 e}, aux_sym_22 P Q → aux_sym_22 Q T → aux_sym_22 P T
  hk : ∀ {P Q : aux_sym_3628 e} {η}, η ∈ aux_sym_2902 D p → aux_sym_22 P Q → aux_sym_22 (P.aux_decl_212 η) (Q.aux_decl_212 η)
  aux_sym_3679 : ∀ {P : aux_sym_3628 e} {c x h}, aux_sym_6738 P c x h → ∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h', ∃ Q, aux_sym_22 P Q ∧ aux_sym_6738 Q c x' h'
  aux_sym_4629 : ∀ {P : aux_sym_3628 e} {c x h}, aux_sym_6738 P c x h → ∃ P', aux_sym_8668 e.v.σ P P'
  aux_sym_6934 : ∀ {P P' Q Q' : aux_sym_3628 e}, aux_sym_8668 e.v.σ P P' → aux_sym_8668 e.v.σ Q Q' → aux_sym_22 P Q → aux_sym_22 P' Q'
variable {e : aux_sym_6649 D C p} {P Q P' Q' : aux_sym_3628 e}
def aux_sym_9505 (P : aux_sym_3628 e) (γ : aux_sym_5046 D.n (aux_sym_1633 p)) : Prop := ∀ P', aux_sym_2504 P P' → aux_sym_22 P' (P.aux_decl_212 γ)
theorem aux_sym_8801 : AuxNs2946 P P := aux_lem_11601 rfl rfl
namespace AuxStruct224
variable (k : AuxStruct224 e)
include k

theorem aux_lem_15621 (r : aux_sym_22 P Q) (h : aux_sym_2504 P P') (h' : aux_sym_2504 Q Q') : aux_sym_22 P' Q' := by
  have l : ∀ P P' : aux_sym_3628 e, P.AuxNs149 → aux_sym_2504 P P' → ∃ P₀ P₁, AuxNs2946 P₀ P ∧ aux_sym_8668 e.v.σ P₀ P₁ ∧ AuxNs2946 P' P₁ := fun P P' o h => by
    obtain ⟨E, c, x, a⟩ := k.pt o
    obtain ⟨P₁, c⟩ := k.aux_sym_4629 a
    obtain ⟨_, _, _, _, -, -, -, y, u, u', E', m, l, q⟩ := id c
    exact ⟨⟨P.y, P.a, E⟩, _, aux_lem_11601 rfl rfl, c, (aux_lem_13226 k.h3 h (Q' := ⟨y, u' * P.a, E'⟩) ⟨u, u', m, l, rfl⟩).trans (eq' q)⟩
  obtain ⟨_, _, a1, a2, a3⟩ := l _ _ (aux_lem_17345 r) h
  obtain ⟨_, _, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := l _ _ (aux_lem_17345 (k.symm r)) h'
  exact aux_sym_4429 a3 aux_sym_5404 (k.aux_sym_6934 a2 aux_sym_6691 (aux_sym_4429 a1 aux_sym_8407 r))

theorem aux_mem_lem_1931 (u : P.a ∈ aux_sym_8795 D p 3) (v : Q.a ∈ aux_sym_8795 D p 3) (s : AuxNs6498.aux_sym_5458 e.w C 3 0 P.y Q.y) : ∃ κ ∈ aux_sym_8795 D p 3, aux_sym_22 P (Q.aux_decl_212 κ) := by
  have o : AuxNs6498.auxDef_8790 e.w C P.y := s.imp fun _ h => h.1
  obtain ⟨c, m, x, E, on⟩ : ∃ c ∈ e.𝒜 3, ∃ x E, c.aux_sym_7508 x P.y E := e.fld_1150.cover 1 _ (Nat.coprime_one_left p) o
  obtain ⟨x', ⟨E', aux_sym_10396⟩, d⟩ := ((c.aux_sym_8326 x _ E on _).1 s).exists
  obtain ⟨Q₁, r, -, -, Q₂, aux_sym_1323, aux_sym_1492, E₀, aux_sym_4257, -⟩ := k.aux_sym_3679 (P := ⟨P.y, P.a, E⟩) (h := 1) ⟨m, ⟨o, u.1⟩, ⟨P.y, P.a, E⟩,
    ⟨1, Nat.coprime_one_left p, 1, aux_lem_5485, (aux_lem_7875 _).symm, by rw [aux_eq_lem_7028, one_mul], by rw [aux_eq_lem_8533, Matrix.mul_one]⟩, u, E, on,
    (Matrix.one_mul E).symm⟩ x' (fun f => (aux_lem_2012 e.toLoc _).2 ((Valuation.map_sub_swap _ _ _).trans_lt (d f))) 1
  obtain ⟨δ, g, e1, -⟩ := ((c.fr x' _ E' aux_sym_10396).2.2 _ _).1 aux_sym_4257
  have w := aux_lem_15787 (aux_mem_lem_1566 k.h3 (aux_mem_lem_2415 g)) v
  refine ⟨_, aux_lem_15787 (aux_lem_17792 k.h3 w) aux_sym_1492, aux_sym_4429 (P' := ⟨P.y, P.a, E⟩) (aux_lem_11601 rfl rfl) ((aux_lem_3785 (P := Q.aux_decl_212 _) g e1 ?_).trans (eq' aux_sym_1323).symm) r⟩
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← mul_assoc, aux_eq_lem_4967 k.h3 w.1, one_mul]

theorem aux_decl_214 (o : P.AuxNs149) (u : P.a ∈ aux_sym_8795 D p 3) (g : γ ∈ aux_sym_2902 D p) (z : aux_sym_9505 P γ) (j : ℕ) : ∃ Q : aux_sym_3628 e, Q.a ∈ aux_sym_8795 D p 3 ∧
    aux_sym_22 Q (P.aux_decl_212 (γ ^ j)) ∧ aux_sym_5591 (fun i => (e.v.σ ^ j) (C.θ 3 P.y i)) (C.θ 3 Q.y) := by
  induction j with
  | zero => exact ⟨P, u, by rw [pow_zero, aux_eq_lem_9541]; exact k.refl o, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ j ih =>
    obtain ⟨Q, a, b, s, s0, c⟩ := ih
    obtain ⟨P', f, -⟩ := aux_lem_7529 k.h3 o
    obtain ⟨Q', f', a', s', s1, c'⟩ := aux_lem_7529 k.h3 (aux_lem_17345 b)
    refine ⟨Q', a' a, ?_, s' * e.v.σ s, mul_ne_zero s1 ((map_ne_zero _).2 s0), funext fun i => ?_⟩
    · rw [pow_succ', ← aux_eq_lem_12382]
      exact k.trans (k.aux_lem_15621 b f' (f.aux_decl_212 _)) (k.hk (aux_mem_lem_2534 g j) (z _ f))
    · rw [c', c, pow_succ']
      exact (congrArg (s' * ·) (map_mul e.v.σ _ _)).trans (mul_assoc _ _ _).symm

theorem aux_decl_66 (o : P.AuxNs149) (u : P.a ∈ aux_sym_8795 D p 3) (g : γ ∈ aux_sym_2902 D p) (z : aux_sym_9505 P γ) {f : ℕ} (g' : γ ^ f ∈ aux_sym_8795 D p 3) :
    ∃ (i : _) (x : _ → e.w.V), AuxNs6498.AuxStruct76 e.w C i P.y ∧ ∀ j, (x j : ℂ) = C.θ 3 P.y j / C.θ 3 P.y i ∧
      IsLocalRing.residue _ (x j) ^ p ^ f = IsLocalRing.residue _ (x j) := by
  obtain ⟨Q, a, b, c⟩ := k.aux_decl_214 o u g z f
  obtain ⟨i, -, ch, h⟩ := (e.aux_sym_9828.red _ _).1 (aux_lem_28324 k.h3 b a (aux_lem_15787 u g') (aux_mem_lem_859 o :))
  refine ⟨i, fun j => ⟨_, ch.2.2.1 j⟩, ch, fun j => ⟨rfl, ?_⟩⟩
  obtain ⟨m, r⟩ := aux_eq_lem_10707 e.toLoc ⟨_, ch.2.2.1 j⟩ f
  have := h j
  rw [aux_sym_177 c, ← map_div₀] at this
  exact r.symm.trans ((aux_lem_823 _ _).2 this)

theorem aux_lem_290 (u : t ∈ aux_sym_2902 D p) (u' : t' ∈ aux_sym_2902 D p) (h : AuxNs3969 N t) (h' : AuxNs3969 N t')
    (c : normDef_41 (3 * N ^ 2) ((N : aux_sym_1633 p) • t') ((N : aux_sym_1633 p) • t)) (v : κ ∈ aux_sym_8795 D p (3 * N ^ 2)) (r : aux_sym_22 (P.aux_decl_212 κ) Q)
    (a : aux_sym_22 P' (P.aux_decl_212 t)) (b : aux_sym_22 Q' (Q.aux_decl_212 t')) (r' : aux_sym_22 (P'.aux_decl_212 κ) Q') : t * κ = κ * t' := by
  have g := aux_mem_lem_2510 u v.1
  have := k.hk (aux_eq_lem_11680 k.h3 g).2 (k.trans (k.trans (k.trans (k.symm (k.hk v.1 a)) r') b) (k.symm (k.hk u' r)))
  rw [aux_eq_lem_12382, aux_eq_lem_12382, aux_eq_lem_12382, aux_eq_lem_12382, ← mul_assoc, aux_eq_lem_4967 k.h3 g, aux_eq_lem_9541] at this
  have := k.free (aux_lem_17345 this) _ (by
    rw [Matrix.mul_inv_rev, ← mul_assoc t']
    exact aux_lem_15787 (aux_mem_lem_2709 (dvd_mul_right _ _) v) (aux_mem_lem_1217 k.h3 u' u h' h c (aux_lem_17792 k.h3 v))) this
  rw [← one_mul (t * κ), ← this, mul_assoc, mul_assoc, aux_eq_lem_16587 k.h3 g, mul_one]

theorem aux_decl_16 (u : a ∈ aux_sym_2902 D p) (v : b ∈ aux_sym_2902 D p) (h : a⁻¹ * t * a * κ = κ * (b⁻¹ * t * b)) : a * κ * b⁻¹ * t = t * (a * κ * b⁻¹) := by
  linear_combination (norm := noncomm_ring) aux_eq_lem_4967 k.h3 u * t * a * κ * b⁻¹ - a * h * b⁻¹ - a * κ * b⁻¹ * t * aux_eq_lem_4967 k.h3 v

theorem norm (g : a ∈ aux_sym_2902 D p) (g' : t ∈ aux_sym_2902 D p) (z : aux_sym_1963 P γ) (r : aux_sym_22 P (P.aux_decl_212 t)) : ∃ Q : aux_sym_3628 e, AuxNs2946 (P.aux_decl_212 a) Q ∧ Q.AuxNs149 ∧
    Q.a ∈ aux_sym_8795 D p 3 ∧ aux_sym_9505 Q (a⁻¹ * γ * a) ∧ aux_sym_22 Q (Q.aux_decl_212 (a⁻¹ * t * a)) := by
  have o : (P.aux_decl_212 a).AuxNs149 := ⟨(aux_lem_17345 r).1, aux_mem_lem_2510 (aux_lem_17345 r).2 g⟩
  obtain ⟨E, _, _, -, -, Q, q, u, -⟩ := k.pt o
  replace q : AuxNs2946 (P.aux_decl_212 a) Q := (eq' q :)
  have s : ∀ x, (P.aux_decl_212 x).aux_decl_212 a = (P.aux_decl_212 a).aux_decl_212 (a⁻¹ * x * a) := fun x => by
    rw [aux_eq_lem_12382, aux_eq_lem_12382, ← mul_assoc, ← mul_assoc, aux_eq_lem_4967 k.h3 g, one_mul]
  obtain ⟨-, y, v, v', E', m, l, z⟩ := z
  replace z := k.hk g z
  replace r := k.hk g r
  rw [s] at z r
  exact ⟨Q, q, q.aux_decl_7 o, u, fun _ f => k.trans (k.aux_lem_15621 (aux_sym_4429 q.symm aux_sym_8801 (k.refl o)) f (aux_sym_2504.aux_decl_212 (P' := ⟨y, v' * P.a, E'⟩)
    ⟨v, v', m, l, rfl⟩ a)) (aux_sym_4429 aux_sym_8801 (q.symm.aux_decl_212 _) z), aux_sym_4429 q.symm (q.symm.aux_decl_212 _) r⟩
end AuxStruct224

variable (e) in
def aux_sym_8368 (n₀ M N B : ℕ) : Prop := ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → aux_sym_3628 e) (a : ι → aux_sym_5046 D.n (aux_sym_1633 p)),
  AuxNs34 p M → B < s.card → θ ∈ aux_sym_2902 D p → (∀ i ∈ s, aux_sym_1963 (P i) γ ∧ aux_sym_22 (P i) ((P i).aux_decl_212 θ) ∧ a i ∈ aux_sym_2902 D p ∧
    (∀ k, AuxNs3969 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ AuxNs3969 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ aux_sym_8795 D p M,
    let η := a i * κ * (a j)⁻¹
    η ∈ e.aux_sym_6952 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ aux_sym_22 ((P i).aux_decl_212 η) (P j)
variable (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : auxDef_10840) (aux_sym_3546 : aux_sym_10863) (aux_sym_8571 : auxDef_13442) (red : auxDef_12687) (aux_sym_2177 : ringHomDef_156)
include aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177
theorem prime_lt_lem (D : AuxStruct54) (C : D.AuxNs171) (g : AuxStruct292 D C) (s : Top.auxDef_13952 D) : ∃ (c : ℕ) (F : ℕ → ℕ), ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D C p),
    e.toAuxStruct292 = g → c < p → ∀ n₀ M N, aux_sym_8368 e n₀ M N ((M * N * p) ^ F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, aux_sym_2177⟩ := aux_sym_2177 D C g s
  obtain ⟨N₀, -, aux_sym_9982⟩ := aux_sym_204 aux_sym_3150 aux_sym_3546 g
  refine ⟨c₁ + c₂ + 3, fun n₀ => C.r 3 + ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial * C.r 3 + ((2 + n₀ ^ 2) * D.n * D.n +
    (3 * n₀ ^ 2 * D.n * D.n + (2 * D.n * D.n + N₀))), fun p _ e eg l n₀ M N γ θ ι S P a lv card aux_sym_2703 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  beta_reduce at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, aux_sym_1252⟩ := red p e eg (by omega)
  replace aux_sym_2177 := aux_sym_2177 p e eg (by omega) 1
  rw [pow_one] at aux_sym_2177
  have k : AuxStruct224 e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (aux_sym_1252 _ _ _ _ a).2.2.1,
    fun a => (aux_sym_2177 _).1 _ _ _ a, fun a b => (((aux_sym_2177 _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := aux_lem_9409 p
  obtain ⟨-, cl, aux_sym_446⟩ := aux_sym_9982 p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have aux_sym_3759 := (h i₀ m₀).2.2.2.2.1
  have h_step_54540 := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ aux_sym_2902 D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ aux_sym_2902 D p, (a i)⁻¹ * t * a i ∈ aux_sym_2902 D p := fun i t m => aux_mem_lem_2510 (aux_mem_lem_2510 (aux_eq_lem_11680 h3 (ga i)).2 m) (ga i)
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065 using fun i : S => k.norm (ga i) aux_sym_2703 (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 aux_sym_9368 aux_sym_9616 using fun i : S => k.aux_decl_66 (aux_sym_1492 i) (aux_sym_4257 i) (gc i _ h_step_54540) (aux_sym_9620 i) (aux_mem_lem_1224 h3 (gc i _ h_step_54540) fun j => by
    rw [aux_eq_lem_13971 (aux_eq_lem_4967 h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at aux_sym_9616
  obtain ⟨R, aux_sym_6736, aux_sym_7689⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have aux_sym_1305 : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ aux_sym_1305 (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ aux_sym_1305 (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ aux_sym_8795 D p 3, aux_sym_22 (Q i) ((Q j).aux_decl_212 κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, aux_sym_7689 _ (aux_sym_9616 i j)⟩), fun i j c => k.aux_mem_lem_1931 (aux_sym_4257 i) (aux_sym_4257 j) ((e.aux_sym_9828.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (aux_lem_823 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [aux_sym_9368] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ aux_sym_5336 aux_sym_5555 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos aux_sym_3759 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨h_step_21435, hκ⟩ := aux_sym_205 D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨h_step_16219, hγ⟩ := aux_sym_205 D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨h_step_53260, hθ⟩ := aux_sym_205 D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, h_step_21435 (κ i),
      h_step_16219 ((n₀ : aux_sym_1633 p) • ((a i)⁻¹ * γ * a i)), h_step_53260 ((N : aux_sym_1633 p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have aux_sym_7414 := Nat.le_of_dvd lv.1 lv.2.1
    have aux_sym_3055 : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 aux_sym_3759)
    have aux_sym_2416 : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have aux_sym_9490 := (Nat.mul_le_mul_right (N ^ 2) aux_sym_7414).trans aux_sym_2416
    have aux_sym_4648 := aux_sym_6736.trans (Nat.pow_le_pow_left aux_sym_3055 f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card aux_sym_3055 aux_sym_2416 aux_sym_9490 aux_sym_4648
    refine lt_of_le_of_lt ?_ card
    have h_step_39768 : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have aux_sym_2875 := (Nat.mul_le_mul aux_sym_2416 (h_step_39768 (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have aux_sym_4409 := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (h_step_39768 _) (Nat.pow_le_pow_left aux_sym_4648 _)) (Nat.mul_le_mul (aux_sym_4409 _ _ aux_sym_2875) (Nat.mul_le_mul
      (aux_sym_4409 _ _ (h_step_39768 _)) (Nat.mul_le_mul (aux_sym_4409 _ _ aux_sym_9490) (h_step_39768 _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := E
  have v := aux_lem_25151 h3 (aux_mem_lem_2709 (one_dvd _) (aux_sym_5336 i)) (aux_mem_lem_2709 (one_dvd _) (aux_sym_5336 j)) (hκ _ _ (aux_iff_lem_890.2 fun _ => aux_lem_12701 (aux_sym_5336 i))
    (aux_iff_lem_890.2 fun _ => aux_lem_12701 (aux_sym_5336 j)) e2)
  have r := k.hk (aux_eq_lem_11680 h3 (aux_sym_5336 j).1).2 (k.trans (k.symm (aux_sym_5555 i)) (e1 ▸ aux_sym_5555 j))
  rw [aux_eq_lem_12382, aux_eq_lem_12382, aux_eq_lem_4967 h3 (aux_sym_5336 j).1, aux_eq_lem_9541] at r
  have v' := aux_mem_lem_2709 ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := aux_lem_7529 h3 (aux_sym_1492 i)
  obtain ⟨B, fb, -⟩ := aux_lem_7529 h3 (aux_sym_1492 j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, aux_sym_5663⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, aux_mem_lem_2709 ((dvd_mul_right _ _).mul_right _) v, ?_, k.aux_decl_16 (ga i) (ga j) (k.aux_lem_290 (gc i _ h_step_54540)
    (gc j _ h_step_54540) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 aux_sym_7858.symm) (aux_mem_lem_2709 (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (aux_sym_9620 i _ fa) (aux_sym_9620 j _ fb)
    (k.aux_lem_15621 r (fa.aux_decl_212 _) fb)), k.aux_decl_16 (ga i) (ga j) (k.aux_lem_290 (gc i _ aux_sym_2703) (gc j _ aux_sym_2703) d2 aux_sym_5663 (hθ _ _ aux_sym_5663.2.2.1 d2.2.2.1 aux_sym_755.symm) v' r
    (aux_sym_4065 i) (aux_sym_4065 j) r), ?_⟩
  · have := aux_sym_446 _ _ (aux_lem_20668 h3 (aux_mem_lem_2510 (ga i) (aux_sym_5336 i).1)) (aux_lem_20668 h3 (aux_mem_lem_2510 (ga j) (aux_sym_5336 j).1)) aux_sym_6595
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (aux_iff_lem_968 h3 aux_sym_9735 aux_sym_3150 aux_sym_3546 (aux_sym_8571 D _ s g.aux_sym_7269).1 e q).2 ⟨aux_mem_lem_2510 (aux_mem_lem_2510 (ga i) v.1) (aux_eq_lem_11680 h3 (ga j)).2, this⟩
  · have := k.hk (aux_eq_lem_11680 h3 (ga j)).2 (aux_sym_4429 ((aux_sym_1323 i).aux_decl_212 _) (aux_sym_1323 j) r)
    rwa [aux_eq_lem_12382 (P j), aux_eq_lem_4967 h3 (ga j), aux_eq_lem_9541, aux_eq_lem_12382 (P i), aux_eq_lem_12382] at this

theorem aux_lem_27682 : finsetCardDef_4 := fun D C g s => let ⟨c, _, h⟩ := prime_lt_lem aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177 D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem aux_lem_24087 (n₀ : ℕ) : primeDef_117 fun {_ _ p _} e c => ∀ M N, aux_sym_8368 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let ⟨c, F, h⟩ := prime_lt_lem aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177 D C g s
  ⟨c + 1 + F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) aux_decl_168.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem aux_sym_6291 : auxDef_1768 := fun D C g s => (aux_lem_24087 aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177 1 D C g s).imp fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, aux_lem_13843 v, w⟩⟩

end aux_sym_6671.aux_sym_4504.B
