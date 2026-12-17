import Proofs.MvPolynomial.MvpolyComplexComputable9

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 Encodable

namespace AuxNs3870

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem of_complex_computable_lem_10 {R : β → (ℕ → ℂ) → Prop} {f : α → β} {v : α × ℕ → ℕ} (hR : AuxNs344 R)
    (hf : Computable f) (aux_sym_6589 : Computable v) : AuxNs344 fun a x => R (f a) fun i => x (v (a, i)) := by
  obtain ⟨E, hE, h_step_6700⟩ := hR
  refine ⟨fun a => (E (f a)).map (aux_sym_9758 (auxDef_5968 fun i => v (a, i))),
    computable_of_list_lem_3 (ρ := fun p : α × ℕ => auxDef_5968 (fun i => v (p.1, i)) p.2) (computable_lem_69 aux_sym_6589)
      (hE.comp hf), fun a x => ?_⟩
  dsimp only
  rw [h_step_6700]
  refine exists_congr fun y => ?_
  show aux_sym_305 _ _ ↔ aux_sym_305 _ _
  rw [iff_of_complex_list_lem, eq_of_complex_lem_639]

theorem complex_lem_116 {P : α → Prop} (hP : ComputablePred P) : AuxNs344 fun a (_ : ℕ → ℂ) => P a := by
  obtain ⟨inst, hP⟩ := hP
  refine ⟨fun a => bif decide (P a) then [] else [aux_sym_62], Computable.cond hP (Computable.const _)
    (Computable.const _), fun a x => ?_⟩
  by_cases h : P a
  · simp only [h, decide_true, Bool.cond_true, true_iff]
    exact ⟨0, of_complex_lem_289 _⟩
  · simp only [h, decide_false, Bool.cond_false, false_iff]
    rintro ⟨y, hy⟩
    have h1 := hy aux_sym_62 (List.mem_singleton_self _)
    rw [aux_lem_319] at h1
    exact one_ne_zero h1

theorem aeval_eq_zero_of_mvpoly_lem_6 {p : α → MvPolynomial ℕ ℤ} (hp : AuxNs4079 p) : AuxNs125 fun a x => aeval x (p a) = 0 := by
  obtain ⟨c, hc, h_step_8070⟩ := hp
  have key : ∀ a (x y : ℕ → ℂ), (aux_sym_9758 (fun j => 2 * j) (c a)).val (aux_sym_4646 x y) = aeval x (p a) := by
    intro a x y
    rw [aux_eq_lem_8541, ← h_step_8070, aeval_eq_lem_17]
    congr 1
    funext j
    exact eq_of_complex_lem_674 x y j
  have hr : Computable fun a => aux_sym_9758 (fun j => 2 * j) (c a) :=
    computable_lem_578 (ρ := fun p : α × ℕ => 2 * p.2) (by fun_prop) hc
  refine ⟨⟨fun a => [aux_sym_9758 (fun j => 2 * j) (c a)], aux_sym_9224.aux_sym_7783.aux_decl_83 (Computable.const []) hr, fun a x => ?_⟩,
    ⟨fun a => [pre 1 (aux_sym_9758 (fun j => 2 * j) (c a)) ++ [(true, [])]],
      aux_sym_9224.aux_sym_7783.aux_decl_83 (Computable.const []) (aux_sym_9224.aux_sym_7783.aux_lem_317 (computable_lem_691 hr) (Computable.const _)), fun a x => ?_⟩⟩
  · show _ ↔ ∃ y, aux_sym_305 _ _
    simp only [iff_of_complex_lem_119, key, exists_const]
  · show _ ↔ ∃ y, aux_sym_305 _ _
    simp only [iff_of_complex_lem_119, aux_eq_lem_14841, aux_eq_lem_14286, key, aux_eq_lem_4384, aux_eq_lem_4154]
    constructor
    · intro h
      exact ⟨fun _ => (aeval x (p a))⁻¹, by simp [h]⟩
    · rintro ⟨y, hy⟩ h
      rw [h, mul_zero, zero_add] at hy
      exact absurd hy (by norm_num)

theorem ring_hom_complex_lem_2 {R : α → (ℕ → ℂ) → Prop} (hR : AuxNs344 R) :
    ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x) := by
  obtain ⟨E, -, h_step_6700⟩ := hR
  intro a x σ h
  obtain ⟨y, hy⟩ := (h_step_6700 a x).1 h
  refine (h_step_6700 a _).2 ⟨σ ∘ y, fun c hc => ?_⟩
  rw [eq_of_ring_hom_complex_lem_87, ← aux_lem_27178, hy c hc, map_zero]

theorem exists_of_complex_lem_44 {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : AuxNs344 fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) :
    AuxNs344 fun a x => ∃ y, R a x y := by
  obtain ⟨E, hE, h_step_6700⟩ := hR
  refine ⟨fun a => (E a).map (aux_sym_9758 auxDef_10807), computable_of_list_lem_3 (ρ := fun p : α × ℕ => auxDef_10807 p.2) computable_lem_177 hE,
    fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (h_step_6700 a (aux_sym_4646 x y)).1 (by simpa only [eq_of_complex_lem_674, eq_of_complex_lem_369] using hy)
    refine ⟨aux_sym_4646 y w, ?_⟩
    show aux_sym_305 _ _
    rw [iff_of_complex_list_lem, eq_of_complex_lem_778]
    exact hw
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (2 * i), ?_⟩
    have hu' : aux_sym_305 (E a) (aux_sym_4646 (aux_sym_4646 x fun i => u (2 * i)) fun i => u (2 * i + 1)) := by
      rw [← eq_of_complex_lem_778, eq_of_complex_lem_990]
      exact (iff_of_complex_list_lem _ _ _).1 hu
    simpa only [eq_of_complex_lem_674, eq_of_complex_lem_369] using (h_step_6700 a _).2 ⟨_, hu'⟩

theorem mem_of_complex_computable_lem_2 {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : AuxNs344 R) (hl : Computable l) :
    AuxNs344 fun a x => ∀ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_step_6700⟩ := hR
  refine ⟨fun a => (l a).flatMap fun b => (E (a, b)).map (aux_sym_9758 (auxDef_3394 (encode b))),
    aux_sym_9224.aux_sym_7783.computable_of_list_lem hl (h := fun a b => (E (a, b)).map (aux_sym_9758 (auxDef_3394 (encode b))))
      (computable_of_list_lem_3 (ρ := fun p : (α × β) × ℕ => auxDef_3394 (encode p.1.2) p.2)
        (computable_lem_449 (k := fun p : α × β => encode p.2) (Computable.encode.comp Computable.snd)) hE),
    fun a x => ?_⟩
  simp only [h_step_6700]
  show (∀ b ∈ l a, ∃ y, aux_sym_305 (E (a, b)) (aux_sym_4646 x y)) ↔ ∃ y, aux_sym_305 _ (aux_sym_4646 x y)
  simp only [iff_of_complex_list_lem_4, iff_of_complex_list_lem, eq_of_complex_lem_499]
  constructor
  · intro h
    choose! Y hY using h
    refine ⟨fun n => (decode (α := β) n.unpair.1).elim 0 fun b => Y b n.unpair.2, fun b hb => ?_⟩
    simpa [Nat.unpair_pair, encodek] using hY b hb
  · rintro ⟨y, hy⟩ b hb
    exact ⟨_, hy b hb⟩

theorem computable_lem_832 : Computable auxDef_10972 :=
  (by fun_prop : Computable fun e : ℕ => 2 * (1 + Nat.pair e 0) + 1)

theorem computable_lem_693 {γ : Type} [Primcodable γ] {t : γ → ℕ} {c : γ → AuxNs44} (ht : Computable t)
    (hc : Computable c) : Computable fun a => pre (t a) (c a) := by
  unfold pre
  exact aux_sym_9224.aux_sym_7783.map hc (h := fun a m => (m.1, t a :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (aux_sym_9224.aux_sym_7783.aux_decl_83 (Computable.snd.comp Computable.snd) (ht.comp Computable.fst)))

theorem computable_of_list_lem_16 {E : α × β → List AuxNs44} (hE : Computable E) :
    Computable fun p : α × β => listDef_21 (E p) (encode p.2) := by
  have h1 : Computable fun q : (α × β) × AuxNs44 => aux_sym_9758 (fun j => auxDef_8015 (encode q.1.2) j) q.2 :=
    computable_lem_578 (ρ := fun q : ((α × β) × AuxNs44) × ℕ => auxDef_8015 (encode q.1.1.2) q.2)
      (computable_lem_646 (k := fun q : (α × β) × AuxNs44 => encode q.1.2)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) Computable.snd
  have h2 : Computable fun q : (α × β) × AuxNs44 =>
      pre (auxDef_10972 (encode q.1.2)) (aux_sym_9758 (auxDef_8015 (encode q.1.2)) q.2) :=
    computable_lem_693 (computable_lem_832.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))) h1
  unfold listDef_21
  exact aux_sym_9224.aux_sym_7783.map hE (h := fun p c => pre (auxDef_10972 (encode p.2)) (aux_sym_9758 (auxDef_8015 (encode p.2)) c)) h2

theorem computable_of_list_lem_26 {l : α → List β} (hl : Computable l) :
    Computable fun a => listDef_55 ((l a).map encode) := by
  unfold listDef_55
  exact aux_sym_9224.aux_sym_7783.aux_lem_317 (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => (false, [1, auxDef_10972 e]))
      ((Computable.const false).pair (aux_sym_9224.aux_sym_7783.aux_decl_83 (aux_sym_9224.aux_sym_7783.aux_decl_83 (Computable.const [])
        (computable_lem_832.comp Computable.snd)) (Computable.const 1)))) (Computable.const _)

theorem mem_of_complex_computable_lem_3 {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : AuxNs344 R) (hl : Computable l) :
    AuxNs344 fun a x => ∃ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_step_6700⟩ := hR
  refine ⟨fun a => listDef_55 ((l a).map encode) :: (l a).flatMap fun b => listDef_21 (E (a, b)) (encode b),
    aux_sym_9224.aux_sym_7783.aux_decl_83 (aux_sym_9224.aux_sym_7783.computable_of_list_lem hl (h := fun a b => listDef_21 (E (a, b)) (encode b)) (computable_of_list_lem_16 hE))
      (computable_of_list_lem_26 hl), fun a x => ?_⟩
  simp only [h_step_6700]
  show (∃ b ∈ l a, ∃ y, aux_sym_305 (E (a, b)) (aux_sym_4646 x y)) ↔ ∃ y, aux_sym_305 _ (aux_sym_4646 x y)
  simp only [iff_of_list_lem_7, sum_eq_of_complex_list_lem_2, iff_of_complex_list_lem_4, iff_of_complex_list_lem_3, aux_eq_lem_4154, eq_of_complex_lem_979, eq_of_complex_lem_196]
  simp only [List.map_map, Function.comp_def]
  constructor
  · rintro ⟨b, hb, aux_sym_3129, hy0⟩
    let Y : ℕ → ℂ := fun i => if i = 0 then (((l a).filter fun b' => decide (b' = b)).length : ℂ)⁻¹ else
      if (i - 1).unpair.1 = encode b then (if (i - 1).unpair.2 = 0 then 1 else aux_sym_3129 ((i - 1).unpair.2 - 1)) else 0
    have hY : ∀ e j, Y (1 + Nat.pair e j) = if e = encode b then (if j = 0 then 1 else aux_sym_3129 (j - 1)) else 0 := by
      intro e j
      simp [Y, Nat.unpair_pair]
    have hlen : (((l a).filter fun b' => decide (b' = b)).length : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)).ne'
    refine ⟨Y, ?_, fun b' hb' c hc => ?_⟩
    · simp only [hY, encode_inj, ↓reduceIte]
      rw [complex_sum_eq_of_list_lem]
      simp [Y, hlen]
    · by_cases h : b' = b
      · subst h
        have hy : (fun j => Y (1 + Nat.pair (encode b') (j + 1))) = aux_sym_3129 := by
          funext j
          simp [hY]
        rw [hy, hy0 c hc, mul_zero]
      · simp [hY, h]
  · rintro ⟨y, h1, h2⟩
    have hS : ((l a).map fun b => y (1 + Nat.pair (encode b) 0)).sum ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub] at h1
      exact neg_ne_zero.2 one_ne_zero h1
    obtain ⟨b, hb, aux_sym_8036⟩ : ∃ b ∈ l a, y (1 + Nat.pair (encode b) 0) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, ne_eq, not_not] at hc
      exact hS (List.sum_eq_zero (by simpa using hc))
    exact ⟨b, hb, fun j => y (1 + Nat.pair (encode b) (j + 1)), fun c hc => (mul_eq_zero.1 (h2 b hb c hc)).resolve_left aux_sym_8036⟩

theorem of_complex_lem_646 {R S : α → (ℕ → ℂ) → Prop} (hR : AuxNs344 R) (hS : AuxNs344 S) :
    AuxNs344 fun (p : α × Bool) x => bif p.2 then R p.1 x else S p.1 x := by
  obtain ⟨E, hE, h_step_6700⟩ := hR
  obtain ⟨F, hF, h_step_49295⟩ := hS
  refine ⟨fun p => bif p.2 then E p.1 else F p.1,
    Computable.cond Computable.snd (hE.comp Computable.fst) (hF.comp Computable.fst), fun p x => ?_⟩
  obtain ⟨a, _ | _⟩ := p <;> simp [h_step_6700, h_step_49295]

theorem of_complex_lem_197 {R S : α → (ℕ → ℂ) → Prop} (hR : AuxNs344 R) (hS : AuxNs344 S) :
    AuxNs344 fun a x => R a x ∧ S a x :=
  of_complex_lem_615 (mem_of_complex_computable_lem_2 (l := fun _ => [true, false]) (of_complex_lem_646 hR hS) (Computable.const _)) fun a x => by simp [and_comm]

theorem of_complex_lem_742 {R S : α → (ℕ → ℂ) → Prop} (hR : AuxNs344 R) (hS : AuxNs344 S) :
    AuxNs344 fun a x => R a x ∨ S a x :=
  of_complex_lem_615 (mem_of_complex_computable_lem_3 (l := fun _ => [true, false]) (of_complex_lem_646 hR hS) (Computable.const _)) fun a x => by simp [or_comm]

end AuxNs3870

theorem aux_lem_30569 : AuxNs3870 := fun _ _ =>
  { comp := fun hR hf aux_sym_6589 => AuxNs3870.of_complex_computable_lem_10 hR hf aux_sym_6589
    pure := fun hP => AuxNs3870.complex_lem_116 hP
    zero := fun hp => AuxNs3870.aeval_eq_zero_of_mvpoly_lem_6 hp
    and := fun hR hS => AuxNs3870.of_complex_lem_197 hR hS
    or := fun hR hS => AuxNs3870.of_complex_lem_742 hR hS
    all := fun hR hl => AuxNs3870.mem_of_complex_computable_lem_2 hR hl
    any := fun hR hl => AuxNs3870.mem_of_complex_computable_lem_3 hR hl
    ex := fun hR => AuxNs3870.exists_of_complex_lem_44 hR
    map := fun hR => AuxNs3870.ring_hom_complex_lem_2 hR }

end aux_sym_5167.AuxNs5782
