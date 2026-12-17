import Proofs.MvPolynomial.MvpolyComplexComputable10
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs1537
open aux_sym_5167.aux_sym_7037 MvPolynomial AuxNs5782 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem aux_lem_2977 (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} (p : Γ.P → Prop) : AuxNs111 Γ fun π _ => p π :=
  ⟨fun _ => G 0, .const _, fun π => ⟨fun _ => p π, L.pure _ _ 0, fun _ _ _ => Iff.rfl⟩⟩

theorem aux_lem_31557 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R : ∀ π, Γ.X π → Prop} (h : AuxNs111 Γ R) :
    AuxNs111 Γ fun π x => ¬R π x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ¬R' y, L.not _ _ _ d, fun x y r => not_congr (e x y r)⟩

theorem aux_lem_1119 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R S : ∀ π, Γ.X π → Prop} (h : AuxNs111 Γ R) (h' : AuxNs111 Γ S) :
    AuxNs111 Γ fun π x => R π x ∧ S π x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun π => G (max (c π) (c' π) + 2), hG.comp ((hc.max hc').add (.const 2)), fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  obtain ⟨S', d', e'⟩ := h' π
  exact ⟨fun y => R' y ∧ S' y, of_complex_lem_199 L (of_complex_lem_506 d (le_max_left _ _)) (of_complex_lem_506 d' (le_max_right _ _)),
    fun x y r => and_congr (e x y r) (e' x y r)⟩

theorem aux_lem_27582 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R S : ∀ π, Γ.X π → Prop} (h : AuxNs111 Γ R) (h' : AuxNs111 Γ S) :
    AuxNs111 Γ fun π x => R π x ∨ S π x :=
  (aux_lem_31557 hG L (aux_lem_1119 hG L (aux_lem_31557 hG L h) (aux_lem_31557 hG L h'))).congr fun _ _ => by tauto

theorem aux_lem_17832 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R S : ∀ π, Γ.X π → Prop} (h : AuxNs111 Γ R) (h' : AuxNs111 Γ S) :
    AuxNs111 Γ fun π x => R π x → S π x :=
  (aux_lem_27582 hG L (aux_lem_31557 hG L h) h').congr fun _ _ => by tauto

theorem aux_iff_lem_1816 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R S : ∀ π, Γ.X π → Prop} (h : AuxNs111 Γ R) (h' : AuxNs111 Γ S) :
    AuxNs111 Γ fun π x => R π x ↔ S π x :=
  (aux_lem_1119 hG L (aux_lem_17832 hG L h h') (aux_lem_17832 hG L h' h)).congr fun _ _ => by tauto

theorem aux_lem_23120 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (aux_sym_5952 : AuxNs1384 J) (h : AuxNs111 (Γ.aux_sym_204 J) fun p x => R p.1 x p.2) : AuxNs111 Γ fun π x => ∀ j, R π x j := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', le⟩ := hc.aux_sym_250
  refine ⟨fun π => G (max (c' π) (Nat.card (J π))), hG.comp (hc'.max aux_sym_5952.2), fun π => ?_⟩
  have := aux_sym_5952.1 π
  choose R' d e using fun j : J π => h ⟨π, j⟩
  exact ⟨fun y => ∀ j, R' j y, L.all _ _ _ _ (le_max_right _ _) fun j =>
    of_complex_lem_506 (d j) ((le π j).trans (le_max_left _ _)), fun x y r => forall_congr' fun j => e j x y r⟩

theorem aux_exists_lem_261 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (aux_sym_5952 : AuxNs1384 J) (h : AuxNs111 (Γ.aux_sym_204 J) fun p x => R p.1 x p.2) : AuxNs111 Γ fun π x => ∃ j, R π x j :=
  (aux_lem_31557 hG L (aux_lem_23120 hG L aux_sym_5952 (aux_lem_31557 hG L h))).congr fun _ _ => not_forall_not.symm

theorem aux_lem_25152 {P : Type} [AuxNs32 P] {n : P → ℕ} (hn : AuxNs5212 n) :
    AuxNs5212 fun p : (Σ π, Fin (n π + 1)) => p.2.val :=
  (hn.comp (AuxNs5212.aux_decl_341 AuxNs5212.id')).aux_sym_224 fun p => Nat.lt_succ_iff.mp p.2.isLt

theorem aux_le_lem_6460 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : AuxNs5212 n)
    (h : AuxNs111 (Γ.aux_sym_204 fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : AuxNs111 Γ fun π x => ∀ j ≤ n π, R π x j :=
  (aux_lem_23120 hG L (AuxNs1384.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun h j => h j.val (Nat.lt_succ_iff.mp j.isLt), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem aux_le_lem_3888 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : AuxNs5212 n)
    (h : AuxNs111 (Γ.aux_sym_204 fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : AuxNs111 Γ fun π x => ∃ j ≤ n π, R π x j :=
  (aux_exists_lem_261 hG L (R := fun π x (j : Fin (n π + 1)) => R π x j.val) (AuxNs1384.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩, fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩⟩

theorem exists_of_complex_lem_27 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    (h1 : AuxNs111 (Γ.aux_sym_373 W) fun π x => ∃ a, r π x.1 a x.2) (h2 : AuxNs111 (Γ.ext Y W r hh) fun π x => R π x.1 x.2) :
    AuxNs111 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  refine ⟨fun π => G (G (max (c π) (d π) + 2)), hG.comp (hG.comp ((hc.max hd).add (.const 2))), fun π => ?_⟩
  obtain ⟨aux_sym_6736, d1, e1⟩ := h1 π
  obtain ⟨aux_sym_7689, d2, e2⟩ := h2 π
  refine ⟨fun y => ∃ w, aux_sym_6736 (Sum.elim y w) ∧ aux_sym_7689 (Sum.elim y w),
    L.ex _ _ _ _ (of_complex_lem_199 L (of_complex_lem_506 d1 (le_max_left _ _)) (of_complex_lem_506 d2 (le_max_right _ _))), fun x y hr => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hh π x a
    exact ⟨w, (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).1 ⟨a, hw⟩, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, hw⟩).1 ha⟩
  · rintro ⟨w, hw1, aux_sym_5848⟩
    obtain ⟨a, ha⟩ := (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).2 hw1
    exact ⟨a, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, ha⟩).2 aux_sym_5848⟩

theorem of_complex_lem_137 {Γ : AuxStruct121} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} (h : AuxNs111 (Γ.aux_sym_373 W) fun π x => R' π x.1 x.2)
    (e : ∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) : AuxNs111 (Γ.ext Y W r hh) fun π x => R π x.1 x.2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun π => ?_⟩
  obtain ⟨aux_sym_6736, d1, e1⟩ := h π
  exact ⟨aux_sym_6736, d1, fun x y hr => (e π x.1 x.2 _ hr.2).trans (e1 (x.1, y ∘ Sum.inr) y ⟨hr.1, rfl⟩)⟩

theorem exists_of_complex_lem_7 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : AuxNs111 (Γ.aux_sym_373 W) fun π x => R π x.1 x.2) : AuxNs111 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ∃ w, R' (Sum.elim y w), L.ex _ _ _ _ d, fun x y r =>
    ⟨fun ⟨a, ha⟩ => ⟨a, (e (x, a) (Sum.elim y a) ⟨r, rfl⟩).1 ha⟩,
      fun ⟨w, hw⟩ => ⟨w, (e (x, w) (Sum.elim y w) ⟨r, rfl⟩).2 hw⟩⟩⟩

theorem of_complex_lem_497 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : AuxNs111 (Γ.aux_sym_373 W) fun π x => R π x.1 x.2) : AuxNs111 Γ fun π x => ∀ a, R π x a :=
  (aux_lem_31557 hG L (exists_of_complex_lem_7 hG L (aux_lem_31557 hG L h))).congr fun _ _ => not_exists_not.symm

theorem aux_lem_26400 (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} (W : Γ.P → Type) : AuxNs3301 (Γ.aux_sym_373 W) W fun _ x => x.2 :=
  ⟨fun _ => G (aux_sym_5460 (X true - X false : MvPolynomial Bool ℤ)), .const _, fun p =>
    ⟨fun y => y (.inr ()) = y (.inl (.inr p.2)), mvpoly_complex_eq_lem_3 L _ _, fun _ _ r =>
      Eq.congr (congrFun r.2 ()) (congrFun r.1.2 p.2)⟩⟩

theorem aux_lem_9462 (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} : AuxNs3931 (Γ.aux_sym_373 fun _ => Unit) fun _ x => x.2 () :=
  (aux_lem_26400 L (Γ := Γ) fun _ => Unit).aux_lem_373 (.aux_sym_169 _) fun _ => ()

theorem exists_of_complex_lem_16 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : AuxNs111 (Γ.aux_sym_373 fun _ => Unit) fun π x => R π x.1 (x.2 ())) : AuxNs111 Γ fun π x => ∃ a, R π x a :=
  (exists_of_complex_lem_7 hG L h).congr fun _ _ => ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a (), ha⟩⟩

theorem of_complex_lem_474 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : AuxNs111 (Γ.aux_sym_373 fun _ => Unit) fun π x => R π x.1 (x.2 ())) : AuxNs111 Γ fun π x => ∀ a, R π x a :=
  (aux_lem_31557 hG L (exists_of_complex_lem_16 hG L (aux_lem_31557 hG L h))).congr fun _ _ => not_exists_not.symm

theorem aux_decl_696 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : AuxNs5212 fun π => aux_sym_5460 (p π)) : AuxNs111 (Γ.aux_sym_373 W) fun π x => aeval x.2 (p π) = 0 :=
  ⟨fun π => G (aux_sym_5460 (p π)), hG.comp hp, fun π =>
    ⟨_, (L.zero (W π) (p π) _ le_rfl).aux_sym_9758 Sum.inr, fun _ _ r =>
      Iff.of_eq (congrArg (fun z => aeval z (p π) = 0) r.2)⟩⟩

end aux_sym_5167.aux_sym_7037.AuxNs1537
