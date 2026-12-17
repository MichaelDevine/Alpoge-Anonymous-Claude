import Proofs.Valuation.ValuationDerivationMatrixDefs

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : AuxNs2334 D B T} {m : Fin 4} {w v : Valuation F Γ}
def AuxNs149 (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := ∀ i, i ≠ m → w (u i) = aux_sym_4 w u
def aux_sym_10453 (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := w (u m) < aux_sym_4 w u
def aux_sym_3254 (u : Fin 4 → F) (w : Valuation F Γ) : Prop := ∀ i, w (u i) = aux_sym_4 w u
theorem aux_sym_896 (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem aux_sym_9043 (w : Valuation F Γ) (u : Fin 4 → F) : aux_sym_3254 u w ∨ ∃ m, aux_sym_10453 u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (aux_sym_896 w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem aux_sym_3254.aux_decl_7 (h : aux_sym_3254 u w) (m : Fin 4) : AuxNs149 u m w := fun i _ => h i
theorem aux_lt_lem_1207 (w : Valuation F Γ) {x : F} (h : x ≠ 0) : 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem aux_ne_lem_48 {i : Fin 4} (h : i ≠ 0) : aux_sym_130 m id i ≠ m := fun z => aux_ne_lem_244 m i 0 h (z.trans (aux_eq_lem_4693 m).symm)
theorem AuxNs149.aux_sym_157 (h : AuxNs149 u m w) (i : Fin 4) : w (aux_sym_157 (aux_sym_130 m u) i) = w (u (aux_sym_130 m id i)) / aux_sym_4 w u := by
  rw [AuxNs1603.aux_sym_157, map_div₀, Valuation.map_neg, aux_sym_9750 u m i, aux_sym_9750 u m 3, h _ (aux_ne_lem_48 (i := 3) (by decide))]
theorem lt_of_valuation_lem_125 (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) : 0 < aux_sym_4 w u := (aux_lt_lem_1207 w (hu 0)).trans_le (aux_sym_896 w u 0)
theorem AuxNs149.aux_decl_137 (h : AuxNs149 u m w) (hu : ∀ i, u i ≠ 0) {i : Fin 4} (hi : i ≠ 0) : w (AuxNs1603.aux_sym_157 (aux_sym_130 m u) i) = 1 := by
  rw [h.aux_sym_157, h _ (aux_ne_lem_48 hi), div_self (lt_of_valuation_lem_125 hu w).ne']
theorem AuxNs149.aux_sym_6713 (h : AuxNs149 u m w) (hu : ∀ i, u i ≠ 0) :
    w (AuxNs1603.aux_sym_157 (aux_sym_130 m u) 0) ≤ 1 ∧ (w (AuxNs1603.aux_sym_157 (aux_sym_130 m u) 0) < 1 ↔ aux_sym_10453 u m w) := by
  rw [h.aux_sym_157, aux_eq_lem_4693, div_le_one₀ (lt_of_valuation_lem_125 hu w), div_lt_one₀ (lt_of_valuation_lem_125 hu w)]
  exact ⟨aux_sym_896 _ _ _, Iff.rfl⟩
theorem aux_sym_3254.aux_sym_6713 (h : aux_sym_3254 u w) (hu : ∀ i, u i ≠ 0) (m : Fin 4) : w (aux_sym_157 (aux_sym_130 m u) 0) = 1 :=
  le_antisymm ((h.aux_decl_7 m).aux_sym_6713 hu).1 (le_of_not_gt fun z => (((h.aux_decl_7 m).aux_sym_6713 hu).2.1 z).ne (h m))
theorem aux_eq_lem_12315 (m i j : Fin 4) : aux_sym_6886 E (aux_sym_130 m u) (aux_sym_130 m θ) i j = aux_sym_6886 E u θ (aux_sym_130 m id i) (aux_sym_130 m id j) := by
  rw [aux_sym_6886, aux_sym_6886, aux_sym_2701, aux_sym_2701, aux_sym_9750 u m i, aux_sym_9750 u m j, aux_sym_9750 θ m i, aux_sym_9750 θ m j]
theorem aux_sym_9352 (S : aux_sym_348 2 K F D) (d : S.Dir) {i : Fin 4} (h : S.w d (u i) = aux_sym_4 (S.w d) u) : S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u :=
  of_valuation_lem_9.2 fun j => aux_sym_348.aux_le_lem_8242 S d (of_valuation_lem_9.1 h j)
theorem AuxNs149.up {S : aux_sym_348 2 K F D} {d : S.Dir} (h : AuxNs149 u m (S.w d)) : AuxNs149 u m S.aux_sym_6643 := fun i hi => aux_sym_9352 S d (h i hi)
theorem aux_sym_10453.aux_sym_9054 {S : aux_sym_348 2 K F D} (h : aux_sym_10453 u m S.aux_sym_6643) (d : S.Dir) : aux_sym_10453 u m (S.w d) :=
  (aux_sym_896 _ _ _).lt_of_ne fun z => h.ne (aux_sym_9352 S d z)
theorem aux_sym_10808 (S : aux_sym_348 2 K F D) (d : S.Dir) {g : F} {Y : Γ} (hY : aux_sym_9748 Y = 0) (h : ∀ d, S.w d g < Y) : S.aux_sym_6643 g < Y :=
  (aux_sym_7842 S d hY (h d).le).lt_of_ne fun z => by
    have n : g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((aux_sym_158 S d (aux_lem_31467 S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, aux_sym_2097 (by simpa) (by simpa), S.size, S.aux_sym_4058] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem aux_sym_1626 {f : F} {Y : Γ} (h : Y < w f) : w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem aux_eq_lem_427 (hu : ∀ i, u i ≠ 0) (h : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j : Fin 4}
    (hj : w (u j) = aux_sym_4 w u) : v (u j) = aux_sym_4 v u := of_valuation_lem_9.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (aux_lt_lem_1207 w (hu j))]; exact of_valuation_lem_9.1 hj i)
  rwa [map_div₀, div_le_one₀ (aux_lt_lem_1207 v (hu j))] at this

variable (C u) in
structure AuxStruct65 : Prop where
  ne : ∀ i, u i ≠ 0
  aux_sym_638 : ∀ e i j, u i / u j ∈ aux_sym_2464 C e
  aux_sym_6833 : ∀ e m, aux_sym_10453 u m (W C e) → AuxNs149 u m (W C e)
  mv : ∃ e : aux_sym_10287 C, AuxNs3684 u (C.S e.1)
namespace AuxStruct65
variable (h : AuxStruct65 u C)
include h
theorem aux_decl_308 (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.aux_sym_10485 (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem aux_decl_215 {x : C.V} (a : AuxNs3684 u (C.S x)) : aux_sym_3254 u (C.S x).aux_sym_6643 := (aux_sym_9043 _ _).resolve_right fun ⟨m, b⟩ =>
  aux_lem_24445 h.ne _ (fun d => h.aux_sym_6833 ⟨x, d⟩ m (b.aux_sym_9054 d) _ (aux_ne_lem_48 (i := 1) (by decide))) a
theorem top {e e' : aux_sym_10287 C} (he : C.Edge e e') {i : Fin 4} (a : W C e (u i) = aux_sym_4 (W C e) u) :
    W C e' (u i) = aux_sym_4 (W C e') u := of_valuation_lem_9.2 fun j => (aux_iff_lem_1213 C he (h.ne i) (h.aux_sym_638 e j i)).1 (of_valuation_lem_9.1 a j)
theorem aux_lem_10884 {x : C.V} (nb : ¬ AuxNs3684 u (C.S x)) {d : (C.S x).Dir} (a : aux_sym_10453 u m ((C.S x).w d)) : aux_sym_10453 u m (C.S x).aux_sym_6643 :=
  (aux_sym_896 _ _ _).lt_of_ne fun z => a.ne (aux_eq_lem_10426 h.ne _ nb z d)
theorem aux_lem_9108 (m : Fin 4) : aux_sym_2191 C (fun x => AuxNs3684 u (C.S x)) fun e => aux_sym_10453 u m (W C e) :=
  ⟨fun _ _ he a => (aux_sym_896 _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.aux_lem_10884 nb a).aux_sym_9054 d', h.mv⟩
theorem aux_lem_1124 : aux_sym_2191 C (fun x => AuxNs3684 u (C.S x)) fun e => aux_sym_3254 u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => aux_eq_lem_10426 h.ne _ nb (aux_sym_9352 _ d (a i)) d', h.mv⟩
theorem aux_sym_1952 {e : aux_sym_10287 C} {m' : Fin 4} (a : aux_sym_10453 u m (W C e)) (b : aux_sym_10453 u m' (W C e)) : m' = m :=
  by_contra fun z => b.ne (h.aux_sym_6833 e m a m' z)
omit h in
theorem aux_sym_988 {x : C.V} (a : AuxNs149 u m (C.S x).aux_sym_6643) : aux_sym_3254 u (C.S x).aux_sym_6643 ∨ aux_sym_10453 u m (C.S x).aux_sym_6643 :=
  (aux_sym_9043 _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z) : k = m) ▸ b
theorem aux_sym_2433 (f : Fin 4 → F) (g : F) {Y : Γ} (aux_sym_3415 : Y ≠ 0) (hY : aux_sym_9748 Y = 0) (hT : ∀ e m, f m ∈ aux_sym_2464 C e ∧ g ∈ aux_sym_2464 C e)
    (hC : ∀ x m, aux_sym_3254 u (C.S x).aux_sym_6643 → Y < (C.S x).aux_sym_6643 (f m) ∨ Y < (C.S x).aux_sym_6643 g → (C.S x).aux_sym_6643 (f m - g) < (C.S x).aux_sym_6643 g)
    (hS : ∀ e m, aux_sym_10453 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e (f m)))
    (hU : ∀ e, aux_sym_3254 u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e g)) :
    ((∀ e m, aux_sym_10453 u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, AuxNs149 u m (C.S x).aux_sym_6643 → (C.S x).aux_sym_6643 (f m) ≤ Y) ∨
      ∀ e m, aux_sym_10453 u m (W C e) → f m ≠ 0 ∧ aux_sym_9748 (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p : aux_sym_10287 C → F, (∀ e m, aux_sym_10453 u m (W C e) → p e = f m) ∧ ∀ e, aux_sym_3254 u (W C e) → p e = g :=
    ⟨fun e => if a : ∃ m, aux_sym_10453 u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.aux_sym_1952 a (Exists.choose_spec (⟨m, a⟩ : ∃ m, aux_sym_10453 u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key : ∀ e : aux_sym_10287 C, aux_sym_3254 u (C.S e.1).aux_sym_6643 → Y < (C.S e.1).aux_sym_6643 (p e) ∨ Y < (C.S e.1).aux_sym_6643 g →
      (C.S e.1).aux_sym_6643 (p e - g) < (C.S e.1).aux_sym_6643 g := fun e a b => by
    rcases aux_sym_9043 (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact aux_sym_1626 (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (aux_sym_4932 C p aux_sym_3415 hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases aux_sym_9043 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases aux_sym_9043 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.aux_lem_1124.edge _ _ he c)).trans (p2 e c).symm, (p1 e' m ((h.aux_lem_9108 m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases aux_sym_9043 (C.S x).aux_sym_6643 u with c | ⟨m, c⟩
    · have aux_sym_5336 := key ⟨x, d⟩ c (Or.inl a)
      have aux_sym_5555 := (C.S x).aux_sym_6643.map_eq_of_sub_lt aux_sym_5336
      have := (C.S x).aux_sym_6643.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq aux_sym_5555))) aux_sym_5336
      rwa [sub_sub_sub_cancel_right, ← aux_sym_5555] at this
    · rw [p1 ⟨x, d'⟩ m (c.aux_sym_9054 d'), ← p1 ⟨x, d⟩ m (c.aux_sym_9054 d)]; exact aux_sym_1626 a
  · rcases aux_sym_9043 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.aux_decl_308 x
    have aux_sym_5270 := aux_sym_7842 _ d hY (a ⟨x, d⟩)
    rcases aux_sym_988 b with c | c
    · refine le_of_not_gt fun z => ?_
      have aux_sym_5336 := z.trans_eq ((C.S x).aux_sym_6643.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact aux_sym_5270.not_gt (aux_sym_5336.trans_eq ((C.S x).aux_sym_6643.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr aux_sym_5336))).symm)
    · exact p1 ⟨x, d⟩ m (c.aux_sym_9054 d) ▸ aux_sym_5270
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end AuxStruct65

end aux_sym_5167.AuxNs1603
