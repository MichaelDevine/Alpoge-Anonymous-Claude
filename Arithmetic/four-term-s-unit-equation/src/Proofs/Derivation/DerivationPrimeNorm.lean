import Proofs.Valuation.ValuationDerivationAlgHomEq
import Proofs.Valuation.ValuationDerivationAlgHomLe3

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564 Classical
namespace AuxNs3877

section AuxNs5669
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : AuxStruct20 l D} {j : A.I}
  (Q : aux_sym_6503 (A.c j))
local notation "K" => PadicAlgCl p

def aux_sym_1520 (x : Q.V) : NormStruct A j x.1.1 x.1.2 (aux_sym_357 Q.Z x.1.2) :=
  (nonempty_of_derivation_prime_lem_3 A j x.2.2.2.1 _ (Q.norm_eq_zero_lem_2 x) fun _ _ h => by rw [aux_sym_357, aux_sym_357, aux_eq_lem_9217 h]).some
abbrev aux_sym_10647 : Type := Σ x : Q.V, (aux_sym_1520 Q x).S.Dir
def aux_sym_10408 (e e' : aux_sym_10647 Q) : Prop := e.2 = (aux_sym_1520 Q e.1).top ∧ Q.auxDef_1627 e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (aux_sym_1520 Q e'.1).aux_sym_9054 e.1.1.1

theorem aux_lem_3940 (x : Q.V) : AuxNs188 (A.c j) x.1.1 x.1.2 true ∧
    AuxNs421 A j x.1.1 x.1.2 true ((aux_sym_1520 Q x).S.w (aux_sym_1520 Q x).top) := by
  have h := ((aux_sym_1520 Q x).side (aux_sym_1520 Q x).top).1
  rw [(aux_sym_1520 Q x).fld_108] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem aux_eq_lem_11763 (x : Q.V) (d : (aux_sym_1520 Q x).S.Dir) (hd : d ≠ (aux_sym_1520 Q x).top) :
    aux_sym_357 Q.Z x.1.2 ((aux_sym_1520 Q x).aux_sym_2728 d) = (aux_sym_1520 Q x).aux_sym_2728 d ∧ AuxNs188 (A.c j) ((aux_sym_1520 Q x).aux_sym_2728 d) x.1.2 false ∧
    AuxNs421 A j ((aux_sym_1520 Q x).aux_sym_2728 d) x.1.2 false ((aux_sym_1520 Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (aux_sym_1520 Q x).all d hd
  have e := ((aux_sym_1520 Q x).norm_fld_2 _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.norm_eq_zero_lem_2 x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((aux_sym_1520 Q x).side d).1⟩
  rw [if_neg Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem aux_ne_lem_92 {e e' : aux_sym_10647 Q} (h : aux_sym_10408 Q e e') : e'.2 ≠ (aux_sym_1520 Q e'.1).top ∧ (aux_sym_1520 Q e'.1).aux_sym_2728 e'.2 = e.1.1.1 := by
  have := (aux_sym_1520 Q e'.1).norm_fld_2 _ h.2.2.1
  rw [Q.aux_eq_lem_1546 e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem aux_eq_zero_lem_1875 (x : Q.V) (h : x.1.1 = 0) :
    (aux_sym_1520 Q x).aux_sym_9054 0 ≠ (aux_sym_1520 Q x).top ∧ (aux_sym_1520 Q x).aux_sym_2728 ((aux_sym_1520 Q x).aux_sym_9054 0) = 0 := by
  have hm : (0 : K) ∈ Q.Z ∩ aux_sym_6407 0 x.1.2 := ⟨Q.zero, aux_mem_lem_799 x.2.2.2.1.2.1⟩
  have := (aux_sym_1520 Q x).norm_fld_2 0 (by simp [h])
  rwa [aux_sym_357, if_pos ⟨0, hm⟩, aux_eq_zero_lem_1704 hm] at this

theorem aux_decl_1015 (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (aux_sym_1520 Q x).S.Dir) (hd : (aux_sym_1520 Q x).aux_sym_2728 d = 0) :
    AuxNs451 (aux_sym_1520 Q x).S d ∧ A.drop (j, (aux_sym_1520 Q x).aux_sym_2728 d) ((aux_sym_1520 Q x).S.w d) ≤ 0 := by
  refine ⟨aux_lem_8520 A j hc (h ▸ x.2.2.2.1) _ d (by rw [(aux_sym_1520 Q x).aux_sym_6643, h]) (hd ▸ ((aux_sym_1520 Q x).side d).1), ?_⟩
  by_cases e : d = (aux_sym_1520 Q x).top
  · subst e
    rw [(aux_sym_1520 Q x).fld_108]
    exact (AuxNs6273 A j (aux_lem_3940 Q x).1 (aux_lem_3940 Q x).2).2.2.2 rfl
  · exact (AuxNs6273 A j (aux_eq_lem_11763 Q x d e).2.1 (aux_eq_lem_11763 Q x d e).2.2).2.2.1 hc hd

theorem exists_of_norm_lem (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', aux_sym_10408 Q ⟨x, (aux_sym_1520 Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.aux_sym_325 _ h
  obtain ⟨y, e, hy⟩ := Q.norm_le_lem_5 x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (aux_sym_1520 Q y).aux_sym_9054 x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem aux_decl_447 (base : Set F) (T : A.I × K → Set F) (T' : K → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (aux_sym_5944 : ∀ a, AuxStruct101 (A.c j) a → (∃ g ∈ base, aux_sym_9748 ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, AuxNs188 (A.c j) a σ false → AuxNs421 A j a σ false w' → AuxNs188 (A.c j) a ρ true →
      AuxNs421 A j a ρ true w → Q.auxDef_1627 ρ σ → aux_sym_5838 (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', AuxNs188 (A.c j) a σ false → AuxNs421 A j a σ false w' → AuxStruct101 (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.valuationDef_6 (T' a) (j, a) w') : Nonempty (AuxStruct203 A base T j) := by
  obtain ⟨aux_sym_6249, t0, aux_sym_5630, aux_sym_8463⟩ := Q.top
  obtain ⟨xl, aux_sym_7933, ln, aux_sym_6587⟩ := Q.low
  have mono : ∀ {a w w'}, aux_sym_5838 (T' a) w w' → aux_sym_5838 (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have h_step_29096 : ∀ {a w}, A.valuationDef_6 (T' a) (j, a) w → A.valuationDef_6 (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have aux_sym_5895 : ∀ e e', aux_sym_10408 Q e e' → (aux_sym_1520 Q e.1).aux_sym_2728 e.2 = (aux_sym_1520 Q e'.1).aux_sym_2728 e'.2 ∧
      aux_sym_5838 (T (j, (aux_sym_1520 Q e.1).aux_sym_2728 e.2)) ((aux_sym_1520 Q e.1).S.w e.2) ((aux_sym_1520 Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (aux_sym_1520 Q x).top := h.1
    obtain ⟨h1, h2⟩ := aux_ne_lem_92 Q h
    have h3 := (aux_eq_lem_11763 Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(aux_sym_1520 Q x).fld_108]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (aux_lem_3940 Q x).1 (aux_lem_3940 Q x).2 h.2.1)⟩
  have aux_sym_3353 : ∀ e e', aux_sym_10408 Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.aux_lem_98 _ (by simpa [h0] using h.2.2.1)
  have aux_sym_6215 : ∀ a ∈ Q.Z, AuxStruct101 (A.c j) a → ∃ e : aux_sym_10647 Q, (aux_sym_1520 Q e.1).aux_sym_2728 e.2 = a ∧
      A.valuationDef_6 (T' a) (j, a) ((aux_sym_1520 Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨aux_sym_6713, h0, -⟩ := Q.aux_sym_7269
    obtain ⟨g, hg, hn⟩ := Q.aux_sym_325 0 ⟨aux_sym_6713, h0, by simpa using (Q.aux_sym_6549 aux_sym_6713 h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.norm_le_lem_5 ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (aux_sym_1520 Q x).norm_fld_2 a hx
    have hm : a ∈ Q.Z ∩ aux_sym_3044 a 0 := ⟨ha, aux_mem_lem_1624 _ _⟩
    have h3 : aux_sym_357 Q.Z x.1.2 a = a := by
      rw [aux_sym_357, Q.aux_sym_205 ha hn, if_pos ⟨a, hm⟩]
      simpa [aux_sym_3044, sub_eq_zero] using (aux_mem_lem_2484 ⟨a, hm⟩).2
    have h4 := (aux_eq_lem_11763 Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (aux_sym_1520 Q x).aux_sym_9054 a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.aux_sym_6549 g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.aux_lem_200
    S := fun x => (aux_sym_1520 Q x).S
    src := fun e => (j, (aux_sym_1520 Q e.1).aux_sym_2728 e.2)
    aux_sym_7026 := ?_
    Edge := fun e e' => aux_sym_10408 Q e e' ∨ aux_sym_10408 Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨aux_sym_6249, (aux_sym_1520 Q aux_sym_6249).top⟩
      | false => ⟨xl, (aux_sym_1520 Q xl).aux_sym_9054 0⟩
    fld_510 := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (aux_sym_1520 Q x).top
    aux_sym_7863 := fun x b => if b then (aux_sym_1520 Q x).top else (aux_sym_1520 Q x).aux_sym_9054 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    aux_sym_7826 := ?_
    aux_sym_5571 := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (aux_sym_1520 Q x).top
    · subst e
      have h := AuxNs6273 A j (aux_lem_3940 Q x).1 (aux_lem_3940 Q x).2
      refine ⟨?_, ((aux_sym_1520 Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(aux_sym_1520 Q x).fld_108]
      exacts [h.1, h.2.1]
    · have h := AuxNs6273 A j (aux_eq_lem_11763 Q x d e).2.1 (aux_eq_lem_11763 Q x d e).2.2
      exact ⟨h.1, ((aux_sym_1520 Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (aux_sym_5895 e e' h).1, (aux_sym_5895 e e' h).2⟩
    · exact ⟨Prod.ext rfl (aux_sym_5895 e' e h).1.symm, (aux_sym_5895 e' e h).1 ▸ of_valuation_lem_25 (aux_sym_5895 e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (aux_eq_zero_lem_1875 Q xl aux_sym_7933).2
    · exact Prod.ext rfl ((aux_sym_1520 Q aux_sym_6249).fld_108.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (aux_eq_lem_11763 Q xl _ (aux_eq_zero_lem_1875 Q xl aux_sym_7933).1).2
      rw [(aux_eq_zero_lem_1875 Q xl aux_sym_7933).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (of_valuation_lem_19 A j hw) ln)
    · have h := aux_lem_3940 Q aux_sym_6249
      exact of_valuation_lem_25 (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (of_valuation_lem_19 A j hw) (t0 ▸ h.1) (t0 ▸ h.2) aux_sym_5630))
  · rintro ⟨x, d⟩
    by_cases e : d = (aux_sym_1520 Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_of_norm_lem Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := aux_sym_8463 x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, aux_sym_7098⟩ := aux_eq_lem_11763 Q x d e
    obtain ⟨a1, a2⟩ := (aux_sym_1520 Q x).all d e
    by_cases aux_sym_8036 : (Q.Z ∩ aux_sym_6407 ((aux_sym_1520 Q x).aux_sym_2728 d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (AuxNs6709 A j base s2 aux_sym_7098 fun a ha => ?_)))
      have hi := of_norm_lem_38 x.2.2.2.1 a1 (fun h => aux_sym_8036 ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => aux_sym_8036 ⟨a, aux_sym_5944 a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [aux_sym_357, if_pos aux_sym_8036] at s1
    have hz : (aux_sym_1520 Q x).aux_sym_2728 d ∈ Q.Z := s1 ▸ (aux_mem_lem_2484 aux_sym_8036).1
    have inner : ¬ AuxStruct101 (A.c j) ((aux_sym_1520 Q x).aux_sym_2728 d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : aux_sym_10647 Q) = ⟨xl, (aux_sym_1520 Q xl).aux_sym_9054 0⟩ := by
      intro hi hg
      have aux_sym_3389 : (aux_sym_1520 Q x).aux_sym_2728 d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.aux_lem_98 x (by simpa [aux_sym_3389] using a1)
      obtain rfl := aux_sym_6587 x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [aux_sym_3389] at a2
      exact ⟨fun h => hi ⟨by simp [aux_sym_3389], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.aux_sym_277 _ hb
      by_cases hc : ‖A.c j‖ < max ‖(aux_sym_1520 Q x).aux_sym_2728 d‖ ‖g‖
      · rw [Q.aux_sym_205 hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.aux_sym_6549 g hg).1, (Q.aux_sym_6549 g hg).2, hc⟩, s1⟩, (aux_sym_1520 Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.aux_sym_6549 g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : AuxStruct101 (A.c j) ((aux_sym_1520 Q x).aux_sym_2728 d)
      · exact Or.inr (Or.inr (Or.inr (h_step_29096 (hE _ hz _ _ s2 aux_sym_7098 hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_of_norm_lem Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := aux_sym_8463 x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := aux_decl_1015 Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (aux_sym_1520 Q e.1).fld_108, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, aux_sym_3353 e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := aux_decl_1015 Q hc.1 e.1 (aux_sym_3353 e' e h hc.2) e.2 ((aux_ne_lem_92 Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, aux_sym_3353 e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := aux_decl_1015 Q (hb rfl) xl aux_sym_7933 _ (aux_eq_zero_lem_1875 Q xl aux_sym_7933).2
      rw [(aux_eq_zero_lem_1875 Q xl aux_sym_7933).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, aux_sym_7933⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := aux_decl_1015 Q hc aux_sym_6249 t0 _ ((aux_sym_1520 Q aux_sym_6249).fld_108.trans t0)
        rw [(aux_sym_1520 Q aux_sym_6249).fld_108.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(aux_sym_1520 Q x).fld_108]
    exact (AuxNs6273 A j (aux_lem_3940 Q x).1 (aux_lem_3940 Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := ne_zero_of_valuation_lem_37 _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := aux_sym_6215 a (aux_sym_5944 a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le'))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := aux_sym_6215 a (aux_sym_5944 a hi h) hi
    exact ⟨e, Prod.ext rfl h1, h_step_29096 h2⟩

theorem aux_nonempty_lem_4 (A : AuxStruct20 l D) (base : Set F) (T : A.I × K → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (AuxStruct203 A base T j) := by
  choose R hR hR' using fun a => norm_ne_zero_lem_15 A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have aux_sym_5944 := (AuxNs4062 A j base hb).insert 0
  obtain ⟨G, g1, g2, aux_sym_8244, aux_sym_10718⟩ := norm_finset_ne_zero_lem (A.c j) (A.H j).thin _
    ((aux_sym_5944.biUnion fun a _ => hR a).union (aux_sym_5944.image2 (· - ·) aux_sym_5944))
  have ok : ∀ z ∈ insert 0 {a | AuxStruct101 (A.c j) a ∧ ∃ g ∈ base, aux_sym_9748 ((A.H j).u a g) ≠ 0}, AuxStruct101 (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine aux_decl_447 ⟨_, G, aux_sym_5944, Set.mem_insert _ _, ok, g1, g2, aux_sym_8244, fun z hz z' hz' aux_sym_8036 => aux_sym_10718 _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 aux_sym_8036) ((aux_sym_9805 z 0 z').trans_lt (max_lt
      (by simpa using aux_lem_166 (ok z hz)) (by simpa using aux_lem_166 (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := aux_sym_10718 r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := aux_sym_10718 r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end AuxNs5669

end AuxNs3877

end aux_sym_5167.AuxNs899
