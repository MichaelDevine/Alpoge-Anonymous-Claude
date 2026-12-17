import Proofs.Finset.FinsetCardLe9
import Proofs.IntermediateField.IntermediateFieldFinrankLocalRingMem

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing IntermediateField Module
open scoped Classical

namespace AuxNs3699
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L}

noncomputable def triv (W : ValuationSubring K) (f : L) : AuxNs4263 W f where
  t _ := 1
  D := 0
  E _ := 0
  unit _ _ := map_one _
  aux_sym_7162 Q := by simp [aux_sym_360.aux_sym_61]
  closed b _ := by simp [aux_sym_360.aux_sym_61, AuxNs5.aux_lem_22769]

variable [IsAlgClosed K] [aux_sym_6047 K L] [CharZero K] (h : AuxStruct125) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem aux_lem_5303 (hx : Transcendental K x) (T : Finset K) (hT : 1 < T.card) :
    ∃ (f : L) (S : Finset (AuxNs364 L W)), Transcendental K f ∧
      (∀ b, b ∈ S ↔ b.1 ∈ aux_decl_481 W f ∧ ¬ Flat x T b.ring.toSubring) ∧
      (∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → Flat x T b.ring.toSubring → Flat x T (b.aux_decl_367 f)) ∧
      (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ ∑ᶠ V ∈ aux_decl_481 W f, (2 * V.g - 2) + S.card := by
  obtain ⟨C, a, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := aux_sym_1717 (fun c c' : K => W.valuation (c - c')) T (Finset.card_pos.1 (by omega))
  let z : K → L := fun c => aux_sym_378 x (a c) (c - a c)
  have ne : ∀ c ∈ C, c - a c ≠ 0 := fun c hc => sub_ne_zero.2 (aux_sym_10146 c hc).2.symm
  have aux_sym_3795 : ∀ c ∈ C, Transcendental K (z c) := fun c hc => aux_lem_28546 hx (ne c hc)
  obtain ⟨f, hf, aux_sym_7167, aux_sym_4350⟩ := h.join K L W hq (C.image z) (.image (Finset.card_pos.1 (by omega)) _)
    (Finset.forall_mem_image.2 aux_sym_3795)
  have j : ∀ V, V ∈ aux_decl_481 W f ↔ ∃ c ∈ C, AuxNs3684 K V.V (z c) := fun V => by
    rw [aux_sym_7167]; simp [aux_decl_481]
  have fin := (h.closure K L W hq f hf).1
  choose S hS using finset_iff_lem_8 h hq hx T
  refine ⟨f, fin.toFinset.sigma S, hf, fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [Finset.mem_sigma, fin.mem_toFinset, hS]
  · obtain ⟨c, hc, m⟩ := (j _).1 hb
    exact aux_lem_13721 h hq hf b (aux_sym_10146 c hc).1 m (aux_sym_4350 _ ((h.basic K L W hq).2.2.2.1 b).1 _ (Finset.mem_image_of_mem z hc))
  have e1 : ∀ c ∈ C, (finrank K⟮x⟯ L : ℤ) = ∑ V ∈ fin.toFinset with AuxNs3684 K V.V (z c),
      (finrank (ResidueField W)⟮V.aux_sym_27 (z c)⟯ V.auxDef_206 : ℤ) := fun c hc => by
    have s : aux_decl_481 W (z c) = ↑(fin.toFinset.filter fun V => AuxNs3684 K V.V (z c)) := Set.ext fun V => by
      rw [Finset.mem_coe, Finset.mem_filter, fin.mem_toFinset, j]
      exact ⟨fun m => ⟨⟨c, hc, m⟩, m⟩, fun m => m.2⟩
    rw [← aux_eq_lem_8499 (a := a c) (ne c hc), ← (h.frame K L W hq _ (aux_sym_3795 c hc)).1, s, finsum_mem_coe_finset,
      Nat.cast_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib, ← c2,
    Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl e1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [← Finset.sum_filter]
  obtain ⟨c, hc⟩ := (j V).1 (fin.mem_toFinset.1 hV)
  have sub := Finset.filter_subset (fun c => AuxNs3684 K V.V (z c)) C
  obtain ⟨c₀, d1, d2, d3⟩ := aux_sym_4544 _ sub ⟨c, Finset.mem_filter.2 hc⟩
  exact aux_decl_374 h hq V a _ (fun c hc => ⟨c1 (sub hc), (aux_sym_10146 c (sub hc)).1⟩) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c hc c' hc' => aux_sym_10046 c (sub hc) c' (sub hc')) d1 d2 d3 (S V) fun P => (hS V P).2

end AuxNs3699
open AuxNs3699

theorem aux_lem_11656 (h : AuxStruct125) : AuxNs4104 := by
  intro K L _ _ _ _ _ _ W hq m Q hQ
  obtain ⟨x, hx, -⟩ := aux_sym_6047.ex (k := K) (F := L)
  obtain ⟨T₀, H⟩ := h.aux_sym_1956 K L x hx
  let T : Finset K := {0, 1} ∪ T₀ ∪ Finset.univ.image fun j => (Q j).ev x
  have hT : 1 < T.card := Finset.one_lt_card.2 ⟨0, by simp [T], 1, by simp [T], zero_ne_one⟩
  obtain ⟨A, hA⟩ := aux_lem_28257 hx T
  have aux_sym_3342 : ∀ j, Q j ∈ A := fun j => (hA _).2 (.inr (by simp [T]))
  obtain ⟨f, S, hf, s1, s2, aux_sym_7098⟩ := aux_lem_5303 h hq hx T hT
  rw [(H T A hA).2 fun t ht => by simp [T, ht]] at aux_sym_7098
  have aux_sym_9858 := h.fld_779 K L W hq f hf (triv W f) S fun b hb => ((s1 b).1 hb).1
  have fin := (h.closure K L W hq f hf).1
  have e : ∑ᶠ V ∈ aux_decl_481 W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ aux_decl_481 W f, (V.g - 1) := by
    simp only [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum, mul_sub, mul_one]
  simp only [triv, map_zero, finsum_zero, zero_add] at aux_sym_9858
  have up : ∀ U, AuxNs4698 W U → ¬ Flat x T U.toSubring → ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = aux_decl_367 W f U →
      b ∈ S := fun U hU n b aux_sym_8407 aux_sym_6691 =>
    (s1 b).2 ⟨aux_sym_8407, fun c => n (Flat.mono (h.fld_2605 K L W hq f hf U hU).2.2.1 (aux_sym_6691 ▸ s2 b aux_sym_8407 c))⟩
  obtain ⟨-, -, -, aux_sym_10729, aux_sym_7296⟩ := h.basic K L W hq
  have a1 : ∀ P ∈ A, ∃ b ∈ S, b.aux_decl_367 f = aux_decl_367 W f (aux_sym_4787 W P) := fun P hP => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := (h.fld_1107 K L W hq f hf _ (aux_sym_7296 P).1 ((aux_sym_7296 P).2 f).1).1
    exact ⟨b, up _ (aux_sym_7296 P).1 (aux_lem_9335 h hq (Finset.card_pos.1 (by omega)) P ((hA P).1 hP)) b aux_sym_8407 aux_sym_6691, aux_sym_6691⟩
  obtain ⟨inj, N, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_decl_356 S A (fun b => b.aux_decl_367 f) (fun P => aux_decl_367 W f (aux_sym_4787 W P)) a1 (fun b hb => by
    have n := ((s1 b).1 hb).2
    exact by_contra fun c => n (aux_lem_33032 h hq hx hf b
      (fun b' aux_sym_8407 aux_sym_6691 => by_contra fun d => c (.inl ⟨b', up _ (aux_sym_10729 b).1 n b' aux_sym_8407 aux_sym_6691, d, aux_sym_6691⟩))
      fun P p1 p2 => c (.inr ⟨P, (hA P).2 p2, p1⟩))) (by omega)
  choose μ m1 aux_sym_1112 using fun j => a1 _ (aux_sym_3342 j)
  exact ⟨f, ⟨⟨N, μ, hf, fun b hb => ((s1 b).1 (n1 hb)).1, fun j => ((s1 _).1 (m1 j)).1, aux_sym_1186,
    fun j c => aux_sym_9071 _ c _ (aux_sym_3342 j) (aux_sym_1112 j).symm,
    fun j j' c => hQ (inj (aux_sym_3342 j) (aux_sym_3342 j') ((aux_sym_1112 j).symm.trans (c ▸ aux_sym_1112 j'))), aux_sym_1112, by omega⟩⟩⟩

end aux_sym_5167.AuxNs99
