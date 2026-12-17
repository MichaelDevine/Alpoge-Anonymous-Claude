import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing WithZero
open scoped Classical
namespace ValuationSubmoduleNs8

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_decl_760 (h : AuxNs1114) (D : aux_sym_4569 k F) (A : Finset (aux_sym_360 k F)) (τ : aux_sym_360 k F → F) (w : aux_sym_360 k F → k)
    (hτ : ∀ P, P.1 (τ P) = exp (D P)) (d : 2 * (aux_sym_2928 k F : ℤ) - 1 + A.card ≤ D.degree) :
    ∃ y ∈ aux_sym_2217 D, ∀ P ∈ A, P.1 (y / τ P - algebraMap k F (w P)) < 1 := by
  obtain ⟨y, hy, e⟩ := (h k F).2 D (D - ∑ Q ∈ A, aux_sym_283 Q) (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
    (by simp; omega) (fun P => algebraMap k F (w P) * τ P) fun P => by
      rw [map_mul, hτ]; exact mul_le_of_le_one_left' (alg_hom_le_lem_19 P _)
  refine ⟨y, hy, fun P a => ?_⟩
  have t0 : τ P ≠ 0 := fun z => by simpa [z] using (hτ P).symm
  have e : P.1 (algebraMap k F (w P) * τ P - y) ≤ exp ((D - ∑ Q ∈ A, aux_sym_283 Q) P) := e P
  have q : (D - ∑ Q ∈ A, aux_sym_283 Q : aux_sym_4569 k F) P = D P - 1 := by simp [Finsupp.single_apply, a]
  rw [div_sub' t0, map_div₀, Valuation.map_sub_swap, mul_comm, hτ, div_lt_one₀ (by simp [pos_iff_ne_zero])]
  exact e.trans_lt (by rw [q, exp_lt_exp]; omega)

theorem aux_decl_450 (h : AuxNs1114) {D : aux_sym_4569 k F} (g : (aux_sym_2928 k F : ℤ) = 0) (d : D.degree = 0) :
    ∃ y : F, y ≠ 0 ∧ D + aux_sym_3308 k y = 0 := by
  have e := (h k F).1 D (by omega)
  obtain ⟨y, hy, aux_sym_3129⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := aux_sym_2217 D) fun z => by
    rw [aux_sym_284, z, finrank_bot] at e
    omega
  refine ⟨y, aux_sym_3129, ?_⟩
  have p := (aux_iff_lem_1617 aux_sym_3129).1 hy
  have q : (aux_sym_3308 k y + D).degree = 0 := by rw [map_add, aux_lem_19154, d, add_zero]
  rw [add_comm]
  ext P
  by_contra c
  exact c ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => p R).1 q P (Finsupp.mem_support_iff.2 c))

omit [CharZero k] in
theorem aux_mem_lem_1376 {D : aux_sym_4569 k F} {x s : F} (s0 : s ≠ 0) (hx : x ∈ aux_sym_2217 (D + aux_sym_3308 k s)) : x * s ∈ aux_sym_2217 D := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [aux_iff_lem_1617 (mul_ne_zero x0 s0), aux_lem_28156 x0 s0, add_assoc, add_comm _ D]
    exact (aux_iff_lem_1617 x0).1 hx

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → aux_sym_360 K L}

theorem aux_eq_lem_5225 (c : AuxNs4263 W f) (b : AuxNs364 L W) (a : b.1 ∈ aux_decl_481 W f) :
    b.2.1 (b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) = exp (c.E b.1 b.2) := by
  rw [c.closed b a]; exact b.2.aux_eq_lem_12141 (b.1.aux_iff_lem_786.2 (c.unit b a))

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L]

theorem aux_sym_7059 (h : AuxStruct296) (hW : ∀ q : ℚ, (q : K) ∈ W) (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W))
    (w : Subring L → ResidueField W) {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f)
    (d : 2 * V.g - 1 + (N.filter fun b => b.1 = V).card ≤ (c.E V).degree) : ∃ y ∈ aux_sym_2217 (c.E V), ∀ p, ⟨V, p⟩ ∈ N →
      p.1 (y / V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, p⟩ f)) - algebraMap _ _ (w (AuxNs364.aux_decl_367 ⟨V, p⟩ f))) < 1 := by
  obtain ⟨_, _, aux_sym_6589, -⟩ := h.basic K L W hW
  have := (aux_sym_6589 V).1
  have inj : Function.Injective fun p : aux_sym_360 (ResidueField W) V.auxDef_206 => (⟨V, p⟩ : AuxNs364 L W) :=
    fun p q e => by cases e; rfl
  have le : (N.preimage _ inj.injOn).card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn _ (fun p a => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 a, rfl⟩) inj.injOn
  obtain ⟨y, hy, e⟩ := aux_decl_760 h.aux_sym_5969 (c.E V) (N.preimage _ inj.injOn) (fun p => V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, p⟩ f)))
    (fun p => w (AuxNs364.aux_decl_367 ⟨V, p⟩ f)) (fun p => aux_eq_lem_5225 c ⟨V, p⟩ hV) (by unfold AuxNs5.g at d; omega)
  exact ⟨y, hy, fun p a => e p (Finset.mem_preimage.2 a)⟩

theorem aux_sym_5823 (h : AuxStruct296) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q) (c : AuxNs4263 W f)
    (w : Subring L → ResidueField W) {y : ∀ V : AuxNs5 L W, V.auxDef_206} (hy : ∀ V ∈ aux_decl_481 W f, y V ∈ aux_sym_2217 (c.E V))
    (e : ∀ b ∈ ν.N, b.2.ev (y b.1 / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) = w (b.aux_decl_367 f)) : c.auxDef_9412 y :=
  ⟨hy, fun b b' a a' l => by
    by_cases q : b = b'
    · subst q; rfl
    · have two := (h.exact K L W hW f m Q ν).2.1
      rw [e b (two b b' a a' l q).1, e b' (two b' b a' a l.symm (Ne.symm q)).1, l]⟩

theorem aux_sym_9646 (h : AuxStruct296) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q) (c : AuxNs4263 W f) {b : AuxNs364 L W}
    (hb : b.1 ∈ aux_decl_481 W f) (d : ∀ V ∈ aux_decl_481 W f, V ≠ b.1 → 2 * V.g - 1 + ν.aux_decl_114 V ≤ (c.E V).degree)
    (d' : 2 * b.1.g + ν.aux_decl_114 b.1 ≤ (c.E b.1).degree) :
    ∃ z ∈ aux_sym_2217 c.D, (∀ V ∈ aux_decl_481 W f, z ∈ V.V) ∧ b.2.1 (b.1.aux_sym_27 z) = exp (c.E b.1 b.2) := by
  choose! y hy e using fun V (hV : V ∈ aux_decl_481 W f) => aux_sym_7059 h hW c (insert b ν.N) 1 hV (by
    rw [Finset.filter_insert]
    split_ifs with q
    · subst q
      have := Finset.card_insert_le b (ν.N.filter fun a => a.1 = b.1)
      unfold AuxNs6813.aux_decl_114 at d'
      omega
    · exact d V hV (Ne.symm q))
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V a _ => by
    by_cases q : V = b.1
    · subst q; omega
    · exact d V a q) y (aux_sym_5823 h hW ν c 1 hy fun a n => a.2.aux_sym_4299 (e a.1 (ν.on a n) a.2 (Finset.mem_insert_of_mem n)))
  refine ⟨x, hx, fun V a => (r V a).1, ?_⟩
  have := b.2.1.map_one_add_of_lt (e b.1 hb b.2 (Finset.mem_insert_self _ _))
  rw [Pi.one_apply, map_one, add_sub_cancel, map_div₀, aux_eq_lem_5225 c b hb, div_eq_one_iff_eq (by simp)] at this
  rw [(r _ hb).2, this]

theorem trivial (h : AuxStruct296) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q) (c : AuxNs4263 W f) {V₀ : AuxNs5 L W}
    (h₀ : V₀ ∈ aux_decl_481 W f) (d : ∀ V ∈ aux_decl_481 W f, V ≠ V₀ → 2 * V.g - 1 + ν.aux_decl_114 V ≤ (c.E V).degree) (g : V₀.g = 0)
    (e₀ : c.E V₀ = 0) (self : ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.aux_decl_367 f = a'.aux_decl_367 f → a = a') :
    ∃ z ∈ aux_sym_2217 c.D, (∀ V ∈ aux_decl_481 W f, z ∈ V.V) ∧ V₀.aux_sym_27 z = 1 := by
  have : ∀ O : Subring L, ∃ w : ResidueField W, ∀ a ∈ ν.N, a.1 = V₀ → a.aux_decl_367 f = O →
      a.2.ev (1 / a.1.aux_sym_27 (c.t (a.aux_decl_367 f))) = w := fun O => by
    by_cases q : ∃ a ∈ ν.N, a.1 = V₀ ∧ a.aux_decl_367 f = O
    · obtain ⟨a, n, p, rfl⟩ := q
      exact ⟨_, fun a' n' p' l => by rw [self a' n' a n p' p l]⟩
    · exact ⟨0, fun a n p l => (q ⟨a, n, p, l⟩).elim⟩
  choose w hw using this
  choose! y hy e using fun V (hV : V ∈ aux_decl_481 W f) (q : V ≠ V₀) => aux_sym_7059 h hW c ν.N w hV (d V hV q)
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g, e₀]) self d (fun V => if V = V₀ then 1 else y V)
    (aux_sym_5823 h hW ν c w (fun V a => by
      split_ifs with q
      · subst q
        exact e₀ ▸ exp_iff_lem_10.2 fun _ => by simp
      · exact hy V a q) fun a n => by
      split_ifs with q
      · exact hw _ a n q rfl
      · exact a.2.aux_sym_4299 (e a.1 (ν.on a n) q a.2 n))
  exact ⟨x, hx, fun V a => (r V a).1, by rw [(r _ h₀).2, ite_eq_left rfl]⟩

theorem aux_decl_96 (h : AuxStruct296) (hW : ∀ q : ℚ, (q : K) ∈ W) (tr : Transcendental K f) (c : AuxNs4263 W f) {s : L}
    (u : ∀ V ∈ aux_decl_481 W f, V.V.valuation s = 1) :
    ∃ c' : AuxNs4263 W f, c'.D = c.D + aux_sym_3308 K s ∧ ∀ V, c'.E V = c.E V + aux_sym_3308 _ (V.aux_sym_27 s) := by
  obtain ⟨_, _, aux_sym_6589, -⟩ := h.basic K L W hW
  obtain ⟨c', -, aux_sym_1682, aux_sym_801⟩ := (h.sections K L W hW f tr).2.2 c ⟨fun _ => s, -aux_sym_3308 K s, fun V => -aux_sym_3308 _ (V.aux_sym_27 s),
    fun a n => u _ n, fun R => by rw [Finsupp.neg_apply, aux_eq_lem_1001], fun a n => by
      have := (aux_sym_6589 a.1).1
      rw [Finsupp.neg_apply, aux_eq_lem_1001]⟩ (-1)
  exact ⟨c', by rw [aux_sym_1682, neg_one_zsmul, neg_neg], fun V => by rw [aux_sym_801, neg_one_zsmul, neg_neg]⟩

end ValuationSubmoduleNs8
open ValuationSubmoduleNs8

theorem aux_lem_22398 (h : AuxStruct296) : AuxNs4949.aux_sym_311 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c b hb _ d d'
  obtain d' | ⟨g, d', self⟩ := d'
  · exact aux_sym_9646 h hW ν c hb d d'
  obtain ⟨_, _, aux_sym_6589, -⟩ := h.basic K L W hW
  have : ∀ V : AuxNs5 L W, ∃ y : V.auxDef_206, y ≠ 0 ∧ (V = b.1 → c.E V + aux_sym_3308 _ y = 0) := fun V => by
    by_cases q : V = b.1
    · subst q
      have := (aux_sym_6589 b.1).1
      exact (aux_decl_450 h.aux_sym_5969 g d').imp fun y a => ⟨a.1, fun _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun e => (q e).elim⟩
  choose y aux_sym_3129 hy using this
  obtain ⟨s, hs⟩ := (h.closure K L W hW f ν.tr).2.2.2.2.2.2.2.2 y
  have u : ∀ V ∈ aux_decl_481 W f, V.V.valuation s = 1 := fun V a => V.aux_iff_lem_786.1 ((hs V a).2.trans_ne (aux_sym_3129 V))
  have s0 : s ≠ 0 := fun z => by simpa [z] using u _ hb
  obtain ⟨c', aux_sym_1682, aux_sym_801⟩ := aux_decl_96 h hW ν.tr c u
  obtain ⟨x, hx, r, r'⟩ := ValuationSubmoduleNs8.trivial h hW ν c' hb (fun V a q => by
    have := (aux_sym_6589 V).1
    rw [aux_sym_801, map_add, aux_lem_19154, add_zero]; exact d V a q) g (by rw [aux_sym_801, (hs _ hb).2, hy _ rfl]) self
  have hz : x * s ∈ aux_sym_2217 c.D := ValuationSubmoduleNs8.aux_mem_lem_1376 s0 (aux_le_lem_9854 aux_sym_1682.le hx)
  have r₁ : ∀ V ∈ aux_decl_481 W f, x * s ∈ V.V := fun V a => V.V.mul_mem x s (r V a) (hs V a).1
  refine ⟨x * s, hz, r₁, ?_⟩
  have := (aux_sym_6589 b.1).1
  rw [b.1.aux_sym_6601 (r _ hb) (hs _ hb).1, r', one_mul, (hs _ hb).2, b.2.aux_eq_lem_12141 (aux_sym_3129 _),
    eq_neg_of_add_eq_zero_left (hy _ rfl), Finsupp.neg_apply, aux_eq_lem_1001]

end aux_sym_5167.AuxNs99.AuxNs4949
