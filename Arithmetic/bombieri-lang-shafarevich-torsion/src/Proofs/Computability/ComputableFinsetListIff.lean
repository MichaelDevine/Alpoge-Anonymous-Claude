import Proofs.Galois.GaloisIntermediateFieldPolyEq
import Proofs.Computability.RingHomAlgHomPrimeLe

namespace aux_sym_9224.AuxNs3466

open aux_sym_7783 AuxNs3469 AuxNs6566

theorem aux_iff_lem_1571 {Ω : Type} [Field Ω] {P O : Set Ω} (φ : aux_sym_7387) : ∀ {v w : ℕ → Ω},
    (∀ i ≤ φ.aux_sym_293, v i = w i) → (φ.AuxNs1608 P O v ↔ φ.AuxNs1608 P O w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [aux_sym_7387.AuxNs1608, aux_sym_7387.AuxNs1608, aux_lem_3520 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      aux_lem_3520 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [aux_sym_7387.AuxNs1608, aux_sym_7387.AuxNs1608, aux_lem_3520 a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [aux_sym_7387.AuxNs1608, aux_sym_7387.AuxNs1608, aux_lem_3520 a fun i hi => h i (hi.trans (r _ _))]
  | not a ha => exact fun h => not_congr (ha fun i hi => h i (hi.trans (r _ _)))
  | and a b ha hb =>
    exact fun h => and_congr (ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex a ha =>
    intro v w h
    refine exists_congr fun x => ha fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | aux_sym_9758 k a ha =>
    exact fun h => ha fun i _ => h _ ((computable_le_of_list_lem k i).trans ((l _ _).trans (r _ _)))

theorem of_list_lem_61 {V : ℕ → Prop} {R : ℕ → List ℕ → Prop}
    (hR : ComputablePred fun x : ℕ × List ℕ => R x.1 x.2)
    (h1 : ∀ n S, (∀ m ∈ S, V m) → R n S → V n)
    (h2 : ∀ n S, V n → (∀ m < n, V m → m ∈ S) → R n S) : ComputablePred V := by
  classical
  have hf : Computable fun y : (ℕ × List ℕ) × ℕ => y.1.2.filter fun m => decide (m < y.2) :=
    aux_sym_7783.aux_lem_469 (by fun_prop) (aux_lem_30804 (f := fun z : ((ℕ × List ℕ) × ℕ) × ℕ => z.2)
      (g := fun z => z.1.2) (by fun_prop) (by fun_prop)).decide
  have h3 : ComputablePred fun x : ℕ × List ℕ =>
      x.1 ∈ x.2 ∧ ∀ k ∈ x.2, R k (x.2.filter fun m => decide (m < k)) :=
    aux_lem_30575 (aux_mem_lem_410 Computable.fst Computable.snd)
      (mem_of_computable_list_lem (r := fun (x : ℕ × List ℕ) k => R k (x.2.filter fun m => decide (m < k)))
        (aux_lem_18339 hR (Computable.snd.pair hf)) Computable.snd)
  refine (aux_lem_10112 (r := fun n S => n ∈ S ∧ ∀ k ∈ S, R k (S.filter fun m => decide (m < k))) h3
    (l := fun n => (List.range (n + 1)).sublists') (by fun_prop)).of_eq fun n => ⟨?_, fun h => ?_⟩
  · rintro ⟨S, -, hn, hS⟩
    suffices ∀ k, k ∈ S → V k from this n hn
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      refine fun hk => h1 k _ (fun m hm => ?_) (hS k hk)
      simp only [List.mem_filter, decide_eq_true_eq] at hm
      exact ih m hm.2 hm.1
  · refine ⟨(List.range (n + 1)).filter fun m => decide (V m),
      List.mem_sublists'.2 List.filter_sublist, by simp [h], fun k hk => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_range] at hk
    refine h2 k _ hk.2 fun m hm hV => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_range]
    exact ⟨⟨by omega, hV⟩, hm⟩

theorem aux_lt_lem_562 (a b : ℕ) : b < Nat.pair (a + 1) b :=
  (Nat.right_le_pair 0 b).trans_lt (Nat.pair_lt_pair_left b a.succ_pos)

theorem aux_lt_lem_810 (a b c : ℕ) : b < Nat.pair (a + 1) (Nat.pair b c) :=
  (Nat.left_le_pair b c).trans_lt (aux_lt_lem_562 _ _)

theorem aux_lt_lem_906 (a b c : ℕ) : c < Nat.pair (a + 1) (Nat.pair b c) :=
  (Nat.right_le_pair b c).trans_lt (aux_lt_lem_562 _ _)

theorem aux_eq_lem_10022 : ComputablePred fun c : ℕ => ∃ t : aux_sym_170, t.aux_sym_293 = c := by
  refine of_list_lem_61 (R := fun n S => n.unpair.1 = 0 ∨ n.unpair.1 = 1 ∨
    ((n.unpair.1 = 2 ∨ n.unpair.1 = 3) ∧ n.unpair.2.unpair.1 ∈ S ∧ n.unpair.2.unpair.2 ∈ S) ∨
    ((n.unpair.1 = 4 ∨ n.unpair.1 = 5) ∧ n.unpair.2 ∈ S)) (by h_step_26065) (fun n S hS h => ?_) ?_
  · obtain ⟨⟨a, b⟩, rfl⟩ := Nat.pairEquiv.surjective n
    obtain ⟨⟨b, c⟩, rfl⟩ := Nat.pairEquiv.surjective b
    simp only [Nat.pairEquiv_apply, Function.uncurry, Nat.unpair_pair] at h ⊢
    rcases h with rfl | rfl | ⟨h, h1, h2⟩ | ⟨h, h1⟩
    · exact ⟨.var _, rfl⟩
    · exact ⟨.nat _, rfl⟩
    · obtain ⟨s, rfl⟩ := hS _ h1
      obtain ⟨t, rfl⟩ := hS _ h2
      rcases h with rfl | rfl
      exacts [⟨.add s t, rfl⟩, ⟨.mul s t, rfl⟩]
    · obtain ⟨s, hs⟩ := hS _ h1
      rw [← hs]
      rcases h with rfl | rfl
      exacts [⟨.neg s, rfl⟩, ⟨.inv s, rfl⟩]
  · rintro _ S ⟨t, rfl⟩ h
    cases t <;> simp only [aux_sym_170.aux_sym_293, Nat.unpair_pair] at h ⊢
    · simp
    · simp
    · simp [h _ (aux_lt_lem_810 _ _ _) ⟨_, rfl⟩, h _ (aux_lt_lem_906 _ _ _) ⟨_, rfl⟩]
    · simp [h _ (aux_lt_lem_810 _ _ _) ⟨_, rfl⟩, h _ (aux_lt_lem_906 _ _ _) ⟨_, rfl⟩]
    · simp [h _ (aux_lt_lem_562 _ _) ⟨_, rfl⟩]
    · simp [h _ (aux_lt_lem_562 _ _) ⟨_, rfl⟩]

theorem aux_eq_lem_6239 : ComputablePred fun c : ℕ => ∃ φ : aux_sym_7387, φ.aux_sym_293 = c := by
  have ht : ∀ {f : ℕ × List ℕ → ℕ}, Computable f → ComputablePred fun x => ∃ t : aux_sym_170, t.aux_sym_293 = f x :=
    fun hf => aux_lem_18339 aux_eq_lem_10022 hf
  have t1 := ht (f := fun x => x.1.unpair.2) (by fun_prop)
  have t2 := ht (f := fun x => x.1.unpair.2.unpair.1) (by fun_prop)
  have aux_sym_9222 := ht (f := fun x => x.1.unpair.2.unpair.2) (by fun_prop)
  refine of_list_lem_61 (R := fun n S =>
    (n.unpair.1 = 0 ∧ (∃ t : aux_sym_170, t.aux_sym_293 = n.unpair.2.unpair.1) ∧
      ∃ t : aux_sym_170, t.aux_sym_293 = n.unpair.2.unpair.2) ∨
    ((n.unpair.1 = 1 ∨ n.unpair.1 = 2) ∧ ∃ t : aux_sym_170, t.aux_sym_293 = n.unpair.2) ∨
    ((n.unpair.1 = 3 ∨ n.unpair.1 = 5) ∧ n.unpair.2 ∈ S) ∨
    (n.unpair.1 = 4 ∧ n.unpair.2.unpair.1 ∈ S ∧ n.unpair.2.unpair.2 ∈ S) ∨
    (n.unpair.1 = 6 ∧ n.unpair.2.unpair.2 ∈ S)) (by h_step_26065) (fun n S hS h => ?_) ?_
  · obtain ⟨⟨a, b⟩, rfl⟩ := Nat.pairEquiv.surjective n
    obtain ⟨⟨b, c⟩, rfl⟩ := Nat.pairEquiv.surjective b
    simp only [Nat.pairEquiv_apply, Function.uncurry, Nat.unpair_pair] at h ⊢
    rcases h with ⟨rfl, ⟨s, rfl⟩, t, rfl⟩ | ⟨h, s, hs⟩ | ⟨h, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
    · exact ⟨.eq s t, rfl⟩
    · rw [← hs]
      rcases h with rfl | rfl
      exacts [⟨.base s, rfl⟩, ⟨.int s, rfl⟩]
    · obtain ⟨s, hs⟩ := hS _ h1
      rw [← hs]
      rcases h with rfl | rfl
      exacts [⟨.not s, rfl⟩, ⟨.ex s, rfl⟩]
    · obtain ⟨s, rfl⟩ := hS _ h1
      obtain ⟨t, rfl⟩ := hS _ h2
      exact ⟨.and s t, rfl⟩
    · obtain ⟨t, rfl⟩ := hS _ h1
      exact ⟨.aux_sym_9758 (Denumerable.ofNat (List ℕ) b) t, by
        rw [aux_sym_7387.aux_sym_293]
        congr 2
        exact Denumerable.encode_ofNat b⟩
  · rintro _ S ⟨t, rfl⟩ h
    cases t <;> simp only [aux_sym_7387.aux_sym_293, Nat.unpair_pair] at h ⊢
    · simp
    · simp
    · simp
    · simp [h _ (aux_lt_lem_562 _ _) ⟨_, rfl⟩]
    · simp [h _ (aux_lt_lem_810 _ _ _) ⟨_, rfl⟩, h _ (aux_lt_lem_906 _ _ _) ⟨_, rfl⟩]
    · simp [h _ (aux_lt_lem_562 _ _) ⟨_, rfl⟩]
    · simp [h _ (aux_lt_lem_906 _ _ _) ⟨_, rfl⟩]

section
variable {U : Type}

def aux_sym_305 (τ : U → Prop) (c : List U × List U) : Prop := (∀ u ∈ c.1, τ u) → ∃ u ∈ c.2, τ u

theorem aux_lem_371 (C : List U × List U → Prop)
    (h : ∀ L : List (List U × List U), (∀ c ∈ L, C c) → ∃ τ, ∀ c ∈ L, aux_sym_305 τ c) :
    ∃ τ, ∀ c, C c → aux_sym_305 τ c := by
  classical
  let t : {c // C c} → Set (U → Bool) := fun c => {τ | aux_sym_305 (τ · = true) c.1}
  have ht : ∀ c, IsClosed (t c) := by
    rintro ⟨⟨n, p⟩, hc⟩
    have e : t ⟨(n, p), hc⟩ = (⋃ u ∈ {u | u ∈ n}, {τ : U → Bool | τ u = false}) ∪
        ⋃ u ∈ {u | u ∈ p}, {τ : U → Bool | τ u = true} := by
      ext τ
      simp [t, aux_sym_305, imp_iff_not_or]
    rw [e]
    exact ((List.finite_toSet n).isClosed_biUnion fun u _ =>
      isClosed_eq (continuous_apply u) continuous_const).union
      ((List.finite_toSet p).isClosed_biUnion fun u _ =>
        isClosed_eq (continuous_apply u) continuous_const)
  obtain ⟨τ, -, hτ⟩ := isCompact_univ.inter_iInter_nonempty t ht fun s => by
    obtain ⟨τ, hτ⟩ := h (s.toList.map Subtype.val) (by
      simp only [List.mem_map]
      rintro _ ⟨c, -, rfl⟩
      exact c.2)
    refine ⟨fun u => decide (τ u), trivial, Set.mem_iInter₂.2 fun c hc => ?_⟩
    simpa [t] using hτ c.1 (List.mem_map_of_mem (Finset.mem_toList.2 hc))
  exact ⟨_, fun c hc => Set.mem_iInter.1 hτ ⟨c, hc⟩⟩

theorem exists_of_list_lem_3 {A : Type} [Primcodable A] [Primcodable U] {C : A → List U × List U → Prop}
    (hC : REPred fun x : A × List U × List U => C x.1 x.2) :
    REPred fun a => ¬ ∃ τ, ∀ c, C a c → aux_sym_305 τ c := by
  classical
  have h1 : REPred fun x : A × List (List U × List U) => ∀ c ∈ x.2, C x.1 c :=
    mem_of_computable_list_lem_7 (p := fun y : (A × List (List U × List U)) × List U × List U => C y.1.1 y.2)
      (of_computable_lem_51 hC (g := fun y : (A × List (List U × List U)) × List U × List U => (y.1.1, y.2))
        (by fun_prop)) Computable.snd
  have h2 : ComputablePred fun L : List (List U × List U) =>
      ∀ s ∈ (L.flatMap fun c => c.1 ++ c.2).sublists', ∃ c ∈ L,
        (∀ u ∈ c.1, u ∈ s) ∧ ∀ u ∈ c.2, ¬ u ∈ s := by h_step_26065
  refine (aux_exists_lem_63 (aux_lem_24742 h1 (aux_lem_18339 h2 Computable.snd).to_re)).of_eq fun a => ⟨?_, fun h => ?_⟩
  · rintro ⟨L, h3, h4⟩ ⟨τ, hτ⟩
    obtain ⟨c, hc, h5, aux_sym_10106⟩ := h4 (List.filter (fun u => decide (τ u)) _)
      (List.mem_sublists'.2 List.filter_sublist)
    obtain ⟨u, hu, h7⟩ := hτ c (h3 c hc) fun u hu => by simpa using (List.mem_filter.1 (h5 u hu)).2
    exact aux_sym_10106 u hu (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, hc, by simp [hu]⟩, by simpa using h7⟩)
  · by_contra h'
    refine h (aux_lem_371 _ fun L hL => ?_)
    by_contra h3
    refine h' ⟨L, hL, fun s _ => ?_⟩
    by_contra h4
    refine h3 ⟨(· ∈ s), fun c hc h5 => ?_⟩
    by_contra aux_sym_10106
    exact h4 ⟨c, hc, h5, fun u hu h7 => aux_sym_10106 ⟨u, hu, h7⟩⟩

end

theorem aux_eq_lem_3895 {X : Type} [Inhabited X] (F : ℕ → (ℕ → X) → X)
    (h : ∀ n f g, (∀ m < n, f m = g m) → F n f = F n g) : ∃ d : ℕ → X, ∀ n, d n = F n d := by
  let d : ℕ → X := Nat.strongRec fun n ih => F n fun m => if h : m < n then ih m h else default
  refine ⟨d, fun n => ?_⟩
  refine (Nat.strongRec_eq _ n).trans (h _ _ _ fun m hm => ?_)
  rw [dif_pos hm]

end aux_sym_9224.AuxNs3466
