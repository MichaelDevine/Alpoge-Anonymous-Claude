import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing WithZero
open scoped Classical
namespace DerivationLocalRingNs
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → aux_sym_360 K L}

theorem aux_le_lem_7739 (ν : AuxNs6813 W f Q) (V : AuxNs5 L W) : ν.aux_decl_114 V ≤ ν.aux_sym_2069 V := by
  unfold AuxNs6813.aux_sym_2069; omega

theorem aux_lt_lem_1024 (ν : AuxNs6813 W f Q) (i : Fin m) : ν.aux_decl_114 (ν.aux_sym_6215 i).1 < ν.aux_sym_2069 (ν.aux_sym_6215 i).1 := by
  have : 0 < (Finset.univ.filter fun j => (ν.aux_sym_6215 j).1 = (ν.aux_sym_6215 i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
  unfold AuxNs6813.aux_sym_2069; omega

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L]

theorem aux_sym_215 (h : AuxStruct199) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q) (aux_sym_7269 : 3 < 2 * aux_sym_2928 K L + m)
    {V₀ : AuxNs5 L W} (h₀ : V₀ ∈ aux_decl_481 W f) (wt : 2 * V₀.g - 2 + ν.aux_sym_2069 V₀ ≤ 1) (lt : ν.aux_decl_114 V₀ < ν.aux_sym_2069 V₀) :
    V₀.g = 0 ∧ ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.aux_decl_367 f = a'.aux_decl_367 f → a = a' := by
  have two := (h.exact K L W hW f m Q ν).2.1
  have aux_sym_4293 := ν.count
  obtain ⟨b, b', hb, mb', l, h_step_654⟩ : ∃ b b' : AuxNs364 L W, b.1 = V₀ ∧ b'.1 ∈ aux_decl_481 W f ∧ b.aux_decl_367 f = b'.aux_decl_367 f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    rw [AuxNs6813.aux_sym_2069, AuxNs6813.aux_decl_114, Finset.filter_true_of_mem fun b a => show b.1 = V₀ from e.ge (ν.on b a),
      Finset.filter_true_of_mem fun j _ => show (ν.aux_sym_6215 j).1 = V₀ from e.ge (ν.fld_797 j), Finset.card_univ,
      Fintype.card_fin] at wt
    rw [← e, finsum_mem_singleton] at aux_sym_4293
    omega
  have ne : b ≠ b' := fun e => h_step_654 (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  unfold AuxNs6813.aux_decl_114 at lt
  set A := ν.N.filter fun b => b.1 = V₀
  have aux_sym_7235 : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have aux_sym_5053 := (aux_sym_7235 b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, aux_sym_5053⟩
  have : 0 ≤ V₀.g := Int.natCast_nonneg _
  refine ⟨by omega, fun c a c' a' p p' q => by_contra fun n => ?_⟩
  have key : ∀ d ∈ ν.N, d.1 = V₀ → b.aux_decl_367 f = d.aux_decl_367 f → d = b := fun d x y z =>
    (only d (ν.on d x) z).resolve_right fun e => h_step_654 (e ▸ y)
  have : 2 < A.card := Finset.two_lt_card.2 ⟨b, aux_sym_5053, c, (aux_sym_7235 _).2 ⟨a, p⟩, c', (aux_sym_7235 _).2 ⟨a', p'⟩,
    fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
    fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
  omega

theorem aux_sym_303 (h : AuxStruct199) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q) (T : ν.AuxNs627) (i : Fin m)
    (c : AuxNs4263 W f) (e : ∀ P, auxDef_12769 ν i P → c.D P = 0) {z : L} (hz : z ∈ aux_sym_2217 c.D) (hV : z ∈ (ν.aux_sym_6215 i).1.V)
    (v : (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 z) = exp (c.E (ν.aux_sym_6215 i).1 (ν.aux_sym_6215 i).2)) : subringDef_37 (subringDef_44 ν i) z := by
  obtain ⟨-, -, aux_sym_838, -, aux_sym_7726⟩ := h.fld_699 K L W hW f m Q ν T i
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, le, inv, -⟩ := h.fld_2605 K L W hW f ν.tr _ (hb (ν.aux_sym_6215 i)).1
  have u := c.unit _ (ν.fld_797 i)
  have t0 : c.t (subringDef_44 ν i) ≠ 0 := fun q => by simp [q] at u
  have a : (c.t (subringDef_44 ν i))⁻¹ ∈ subringDef_44 ν i := (aux_sym_838 _).2 ⟨(ValuationSubring.valuation_le_one_iff _ _).1 (by simp [u]),
    fun P q => by rw [map_inv₀, P.aux_eq_lem_12141 t0, ← q, ← c.aux_sym_7162, e P q]; simp⟩
  have a' := (aux_sym_7726 _ a).2.2.1
  rw [(ν.aux_sym_6215 i).1.aux_eq_lem_11444 u, map_inv₀, (ν.aux_sym_6215 i).2.aux_eq_lem_12141 ((ν.aux_sym_6215 i).1.aux_iff_lem_786.2 u), ← c.closed _ (ν.fld_797 i),
    ← v] at a'
  have m : z ∈ subringDef_44 ν i := (aux_sym_838 _).2 ⟨hV, fun P q => by simpa [e P q] using exp_iff_lem_10.1 hz P⟩
  refine ⟨fun q => by simpa [q, AuxNs5.aux_sym_2057] using v.symm, m, inv _ m
    (((ValuationSubring.valuation_le_one_iff _ _).2 (le m)).antisymm (not_lt.1 fun s => ?_))⟩
  exact (((hb _).2 _).2.2.1 s).2.not_ge ((inv_le_one₀ (by simp [v, pos_iff_ne_zero])).1 a')

end DerivationLocalRingNs
open DerivationLocalRingNs

theorem aux_lem_15569 (h : AuxStruct199) : AuxNs4949.AuxNs781 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T i st aux_sym_7269 d C hd hC
  obtain ⟨-, p2, -, aux_sym_2364, -⟩ := h.fld_699 K L W hW f m Q ν T i
  obtain ⟨-, ⟨c₁, D₁, E₁⟩, -⟩ := h.aux_sym_10633 K L W hW f m Q ν T d C hd hC
  obtain ⟨⟨c₂, D₂, E₂, E₂'⟩, -⟩ := (h.aux_sym_1139 K L W hW f m Q ν).2 _ (ν.fld_797 i) (ν.off i) (Q i) (ν.centre i).symm
  have add := (h.sections K L W hW f ν.tr).2.2
  obtain ⟨c₃, -, D₃, E₃⟩ := add c₁ c₂ (-1)
  obtain ⟨c, -, D, E⟩ := add c₃ c₃ 15
  have deg : ∀ V ∈ aux_decl_481 W f, (c.E V).degree = 16 * (2 * V.g - 2 + ν.aux_sym_2069 V - (c₂.E V).degree) := fun V a => by
    simp only [E, E₃, map_add, map_zsmul, E₁ V a, smul_eq_mul]; ring
  have val : ∀ P, c.D P = (16 • (C + ∑ j, aux_sym_283 (Q j) - aux_sym_283 (Q i)) : aux_sym_4569 K L) P + 16 * P.aux_sym_61 (d f) := fun P => by
    simp only [D, D₃, D₁, D₂, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, aux_eq_lem_1001, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  obtain ⟨z, hz, r, v⟩ := h.fld_843 K L W hW f m Q ν c _ (ν.fld_797 i) (ν.off i) (fun V a q => by
    have := st V a
    have := aux_le_lem_7739 ν V
    rw [deg V a, E₂' V q, map_zero]; omega) (by
    have := st _ (ν.fld_797 i)
    have lt := aux_lt_lem_1024 ν i
    rw [deg _ (ν.fld_797 i), E₂, Finsupp.degree_single]
    by_cases q : 2 * (ν.aux_sym_6215 i).1.g - 2 + ν.aux_sym_2069 (ν.aux_sym_6215 i).1 ≤ 1
    · obtain ⟨g, s⟩ := aux_sym_215 h hW ν aux_sym_7269 (ν.fld_797 i) q lt
      exact .inr ⟨g, by omega, s⟩
    · exact .inl (by omega))
  have d0 := aux_ne_zero_lem_975 hd ν.tr
  refine ⟨z * d f ^ 16, exp_iff_lem_10.2 fun P => ?_, ?_⟩
  · rw [map_mul, map_pow, P.aux_eq_lem_12141 d0, ← exp_nsmul, eq_sub_of_add_eq (val P).symm, sub_eq_add_neg, exp_add]
    exact mul_le_mul' (exp_iff_lem_10.1 hz P) (by simp)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d0)]
  refine ⟨r, aux_sym_303 h hW ν T i c (fun P q => ?_) hz (r _ (ν.fld_797 i)) v⟩
  have o : P.aux_sym_61 (d f) = -C P := by
    have := (ne_zero_of_derivation_lem_38 hd P (aux_sym_2364 P q).1).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [hC P, neg_neg, aux_sym_360.aux_sym_61, this, aux_sym_360.aux_sym_61]
  have s : (∑ j, aux_sym_283 (Q j) : aux_sym_4569 K L) P = aux_sym_283 (Q i) P := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single i (fun j _ n => Finsupp.single_eq_of_ne' fun e => n (ν.inj ?_)) (by simp)
    exact p2 _ (ν.fld_797 j) ((ν.centre j).trans (e ▸ q))
  rw [val, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, s, o]
  simp

end aux_sym_5167.AuxNs99.AuxNs4949
