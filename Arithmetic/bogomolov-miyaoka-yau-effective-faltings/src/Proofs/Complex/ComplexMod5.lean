import Proofs.Complex.AlgHomComplex6
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3890
open AuxNs6291

abbrev aux_sym_2618 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) : ∀ π, Γ.X π → Type 1 :=
  fun π x => ULift.{1} (W π → aux_sym_9762 ℂ (C π x).K)

abbrev aux_sym_9621 (Γ : AuxStruct121) (W : Γ.P → Type) : Γ.P → Type := fun π => W π × (Bool × ℕ × ℕ)

def aux_sym_297 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    ∀ π x, aux_sym_2618 Γ C W π x → (aux_sym_9621 Γ W π → ℂ) → Prop :=
  fun π x a y => ∀ w (Q : aux_sym_9762 ℂ (C π x).K),
    Q.aux_decl_218 1 ((C π x).aux_sym_241 (D π) fun m => y (w, m)) ↔ Q = ULift.down a w

theorem aux_lem_10893 (fd : auxDef_1008) (rep : aux_sym_96) {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
    {W : Γ.P → Type} {n g : Γ.P → ℕ} (hn : ∀ π x, (C π x).AuxNs6552 (n π))
    (hg : ∀ π x, aux_sym_2928 ℂ (C π x).K ≤ g π) :
    ∀ π x a, ∃ y, aux_sym_297 Γ C W (fun π => aux_sym_9322 (g π) (n π)) π x a y := by
  intro π x a
  have : ∀ w, ∃ aux_sym_9856 : Bool × ℕ × ℕ → ℂ, ∀ Q : aux_sym_9762 ℂ (C π x).K,
      Q.aux_decl_218 1 ((C π x).aux_sym_241 (aux_sym_9322 (g π) (n π)) aux_sym_9856) ↔ Q = ULift.down a w := by
    intro w
    obtain ⟨f, hfd, hf⟩ := (fd ℂ (C π x).K).single (ULift.down a w)
    obtain ⟨aux_sym_9856, rfl⟩ := (rep (C π x) (n π) (hn π x)).2 f (aux_sym_9322 (g π) (n π))
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right (hg π x) 1)) _)
    exact ⟨aux_sym_9856, hf⟩
  choose aux_sym_9856 hyw using this
  exact ⟨fun p => aux_sym_9856 p.1 p.2, hyw⟩

abbrev aux_sym_7771 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, aux_sym_297 Γ C W D π x a y) : AuxStruct121 :=
  Γ.ext (aux_sym_2618 Γ C W) (aux_sym_9621 Γ W) (aux_sym_297 Γ C W D) h

abbrev aux_sym_10825 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, aux_sym_297 Γ C W D π x a y) : AuxStruct121 :=
  (((Γ.aux_sym_204 W).aux_sym_121).aux_sym_373 fun _ => Bool × ℕ × ℕ).ext (fun p x => aux_sym_2618 Γ C W p.1.1 x.1)
    (fun p => aux_sym_9621 Γ W p.1.1) (fun p x a y => aux_sym_297 Γ C W D p.1.1 x.1 a y) fun p x a => h p.1.1 x.1 a

def auxDef_13290 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, aux_sym_297 Γ C W D π x a y) :
    Hom ((((aux_sym_7771 Γ C W D h).aux_sym_204 W).aux_sym_121).aux_sym_373 fun _ => Bool × ℕ × ℕ) (aux_sym_10825 Γ C W D h) :=
  ⟨fun p => p, AuxNs5212.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

abbrev aux_sym_4746 (Γ : AuxStruct121) (W : Γ.P → Type) : AuxStruct121 := ((Γ.aux_sym_204 W).aux_sym_121).aux_sym_373 fun _ => Bool × ℕ × ℕ

abbrev aux_sym_4170 (Γ : AuxStruct121) (W : Γ.P → Type) : (aux_sym_4746 Γ W).P → Type := fun p => aux_sym_9621 Γ W p.1.1

abbrev aux_sym_9724 (Γ : AuxStruct121) (W : Γ.P → Type) : Hom ((aux_sym_4746 Γ W).aux_sym_373 (aux_sym_4170 Γ W)) Γ :=
  (Hom.auxDef_9289 _ _).trans ((Hom.auxDef_9289 _ _).trans ((Hom.aux_decl_223 _).trans (Hom.auxDef_240 Γ W)))

theorem aux_lem_26765 (dl : MvpolyComplexAevalStruct) (aux_sym_4070 : MvpolyMatrixDetStruct2) (rel : AuxNs185) (kl : SubmoduleLinIndepComplexStruct) {Γ : AuxStruct121}
    {C : ∀ π, Γ.X π → AuxNs3853} {W : Γ.P → Type} {D : Γ.P → ℕ} (hc : AuxNs4528 Γ C) (aux_sym_8498 : AuxNs5212 D)
    (h : ∀ π x a, ∃ y, aux_sym_297 Γ C W D π x a y) :
    AuxNs6653 (aux_sym_7771 Γ C W D h) ((Hom.auxDef_13928 Γ _ _ _ h).aux_decl_235 C) W fun π x => ULift.down x.2 := by
  have E := dl.complex_fld_10 (Γ := aux_sym_4746 Γ W)
    (Y := fun p x => aux_sym_2618 Γ C W p.1.1 x.1) (W := aux_sym_4170 Γ W)
    (r := fun p x a y => aux_sym_297 Γ C W D p.1.1 x.1 a y) (h := fun p x a => h p.1.1 x.1 a)
    (R := fun p x a => (ULift.down a p.1.2).aux_decl_218 1 ((C p.1.1 x.1).aux_sym_241 p.2 x.2))
    (R' := fun p x y => Z ((C p.1.1 x.1).aux_sym_241 (D p.1.1) fun m => y (p.1.2, m))
      ((C p.1.1 x.1).aux_sym_241 p.2 x.2)) ?_ ?_
  · exact AuxNs111.pull E (auxDef_13290 Γ C W D h)
  · have hc0 := hc.pull (aux_sym_9724 Γ W)
    have hu := kl.el hc0 (aux_sym_8498.comp (aux_sym_9724 Γ W).aux_sym_939)
      (of_complex_lem_920 (V := fun _ => Bool × ℕ × ℕ) (dl.var (aux_sym_4170 Γ W)) fun p m => (p.1.2, m))
    have aux_sym_6589 := kl.el (D := fun p : (Σ π, W π) × ℕ => p.2) hc0 (AuxNs5212.snd AuxNs5212.id')
      ((dl.var (Γ := (Γ.aux_sym_204 W).aux_sym_121) fun _ => Bool × ℕ × ℕ).pull (Hom.auxDef_9289 (aux_sym_4746 Γ W) (aux_sym_4170 Γ W)))
    exact aux_lem_17610 dl aux_sym_4070 rel kl hc0 hu aux_sym_6589
  · intro p x a y hr
    exact ⟨fun h' => ⟨_, (hr _ _).2 rfl, h'⟩, fun ⟨Q, hQ, aux_sym_6589⟩ => (hr _ _).1 hQ ▸ aux_sym_6589⟩

end aux_sym_5167.aux_sym_7037.AuxNs3890
