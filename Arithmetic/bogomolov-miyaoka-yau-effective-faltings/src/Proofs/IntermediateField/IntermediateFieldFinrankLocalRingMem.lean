import Proofs.LocalRing.LocalRingAlgHomSubring

namespace aux_sym_5167.AuxNs99.AuxNs3699
open aux_sym_6463.V IsLocalRing IntermediateField Module
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L} {T : Finset K}
  {a t e e' : K}

theorem aux_mem_lem_1296 (V : AuxNs5 L W) (h : AuxNs3684 K V.V (aux_sym_378 x a e)) (m : aux_sym_378 x t e' ∈ V.V) :
    V.aux_sym_27 (aux_sym_378 x t e') ∈ (ResidueField W)⟮V.aux_sym_27 (aux_sym_378 x a e)⟯ := by
  obtain ⟨g1, g2⟩ := aux_sym_3533 V.above h m
  rw [aux_sym_441 x a t (aux_ne_zero_lem_1098 h) e', V.aux_sym_3771 (mul_mem h.1 ((V.above _).2 g1)) ((V.above _).2 g2),
    V.aux_sym_6601 h.1 ((V.above _).2 g1), V.aux_sym_4371 ⟨_, g1⟩, V.aux_sym_4371 ⟨_, g2⟩]
  exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)

theorem aux_eq_lem_12715 (x : L) (a t e : K) : aux_sym_378 x t e = aux_sym_378 x a e - algebraMap K L ((t - a) / e) := by
  simp only [aux_sym_378, map_div₀, map_sub]
  rw [← sub_div, sub_sub_sub_cancel_right]

theorem aux_eq_lem_8499 (he : e ≠ 0) : K⟮aux_sym_378 x a e⟯ = K⟮x⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
  · have : aux_sym_378 x a e * algebraMap K L e + algebraMap K L a ∈ K⟮aux_sym_378 x a e⟯ :=
      add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
    have n : aux_sym_378 x a e * algebraMap K L e + algebraMap K L a = x := by
      rw [aux_sym_378, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
    rwa [n] at this

theorem aux_lem_351 (h : e / e' ∈ W) (he : e' ≠ 0) : W.valuation e ≤ W.valuation e' := by
  rwa [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 he))] at h

variable [IsAlgClosed K] [aux_sym_6047 K L]

omit [aux_sym_6047 K L] in
theorem aux_lem_28546 (hx : Transcendental K x) (he : e ≠ 0) : Transcendental K (aux_sym_378 x a e) := of_alg_hom_lem_20 fun c hc => by
  refine hx ?_
  have : x = algebraMap K L (c * e + a) := by
    rw [map_add, map_mul, hc, aux_sym_378, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
  exact this ▸ isAlgebraic_algebraMap _

variable [CharZero K] (h : AuxStruct125) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem finrank_card_le_of_finset_lem (V : AuxNs5 L W) (ha : a ∈ T) (hm : AuxNs3684 K V.V (aux_sym_378 x a e)) (E : Finset K) (hE : E ⊆ T)
    (h1 : ∀ t ∈ E, (t - a) / e ∈ W) (h2 : ∀ t ∈ E, ∀ t' ∈ E, t ≠ t' → W.valuation e ≤ W.valuation (t - t'))
    (S : Finset (aux_sym_360 (ResidueField W) V.auxDef_206)) (hS : ∀ P, ¬ Flat x T (AuxNs364.ring ⟨V, P⟩).toSubring → P ∈ S) :
    (finrank (ResidueField W)⟮V.aux_sym_27 (aux_sym_378 x a e)⟯ V.auxDef_206 : ℤ) * (E.card - 1) ≤ 2 * V.g - 2 + S.card := by
  obtain ⟨aux_sym_7635, i0, aux_sym_4725, -⟩ := h.basic K L W hq
  have aux_sym_5959 := (aux_sym_4725 V).1
  have tr := ((aux_sym_4725 V).2.2.1 _).1 hm
  obtain ⟨_, H⟩ := h.aux_sym_1956 _ _ _ tr
  let ρ : E → ResidueField W := fun t => residue W ⟨_, h1 t t.2⟩
  have inj : Function.Injective ρ := fun t t' c => by_contra fun n => by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff] at c
    change W.valuation ((t - a) / e - (t' - a) / e) < 1 at c
    rw [← sub_div, sub_sub_sub_cancel_right, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (aux_ne_zero_lem_1098 hm)))] at c
    exact c.not_ge (h2 t t.2 t' t'.2 fun z => n (Subtype.ext z))
  obtain ⟨A, hA⟩ := aux_lem_28257 tr (Finset.univ.image ρ)
  have k := (H _ A hA).1
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe] at k
  have sub : A ⊆ S := fun P hP => hS P <| by
    rcases lt_or_ge 1 (P.1 (V.aux_sym_27 (aux_sym_378 x a e))) with c | c
    · exact aux_lem_23638 h hq ⟨V, P⟩ ha (aux_lem_6731 hm) c.ne'
    · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (((hA P).1 hP).resolve_left c.not_gt)
      have m := (V.above _).2 (h1 t t.2)
      refine aux_lem_23638 h hq ⟨V, P⟩ (hE t.2) (e := e) ?_ (ne_of_lt ?_)
      · rw [aux_eq_lem_12715 x a]
        exact le_antisymm ((V.V.valuation_le_one_iff _).2 (sub_mem hm.1 m)) (hm.2 _)
      · change P.1 (V.aux_sym_27 _) < 1
        rw [aux_eq_lem_12715 x a, V.aux_eq_lem_5028 hm.1 m, V.aux_sym_4371 ⟨_, h1 t t.2⟩]
        have := P.aux_lem_12156 c
        rwa [← ht] at this
  have := Finset.card_le_card sub
  unfold AuxNs5.g
  omega

theorem aux_decl_374 (V : AuxNs5 L W) (a : K → K) (D : Finset K) (hD : ∀ c ∈ D, c ∈ T ∧ a c ∈ T)
    (hm : ∀ c ∈ D, AuxNs3684 K V.V (aux_sym_378 x (a c) (c - a c))) (h1 : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' →
      W.valuation (c - a c) ≤ W.valuation (c - c') ∨ W.valuation (c' - a c') ≤ W.valuation (c' - c))
    {c₀ : K} (h0 : c₀ ∈ D) (h2 : a c₀ ∉ D) (h3 : ∀ c ∈ D, W.valuation (c - a c) ≤ W.valuation (c - a c₀))
    (S : Finset (aux_sym_360 (ResidueField W) V.auxDef_206)) (hS : ∀ P, ¬ Flat x T (AuxNs364.ring ⟨V, P⟩).toSubring → P ∈ S) :
    ∑ c ∈ D, (finrank (ResidueField W)⟮V.aux_sym_27 (aux_sym_378 x (a c) (c - a c))⟯ V.auxDef_206 : ℤ) ≤ 2 * V.g - 2 + S.card := by
  have r : ∀ c ∈ D, W.valuation (c₀ - a c₀) ≤ W.valuation (c - a c) := fun c hc =>
    aux_lem_351 (aux_sym_3533 V.above (hm c₀ h0) (hm c hc).1).1 (aux_ne_zero_lem_1098 (hm c hc))
  have k := finrank_card_le_of_finset_lem h hq V (hD c₀ h0).2 (hm c₀ h0) (insert (a c₀) D)
    (Finset.insert_subset (hD c₀ h0).2 fun c hc => (hD c hc).1) (fun t ht => ?_) (fun t ht t' ht' n => ?_) S hS
  · rw [Finset.card_insert_of_notMem h2, Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul,
      ← Finset.sum_const] at k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c hc => ?_)) k
    rw [le_antisymm (adjoin_simple_le_iff.2 (aux_mem_lem_1296 V (hm c₀ h0) (hm c hc).1))
      (adjoin_simple_le_iff.2 (aux_mem_lem_1296 V (hm c hc) (hm c₀ h0).1))]
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · simp
    · obtain ⟨g1, g2⟩ := aux_sym_3533 V.above (hm t ht) (hm c₀ h0).1
      simpa only [← add_div, sub_add_sub_cancel] using add_mem g1 g2
  · rcases Finset.mem_insert.1 ht with rfl | ht <;> rcases Finset.mem_insert.1 ht' with rfl | ht'
    · exact (n rfl).elim
    · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans (h3 _ ht')
    · exact (r _ ht).trans (h3 _ ht)
    · rcases h1 t ht t' ht' n with c | c
      · exact (r _ ht).trans c
      · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans c

end aux_sym_5167.AuxNs99.AuxNs3699
