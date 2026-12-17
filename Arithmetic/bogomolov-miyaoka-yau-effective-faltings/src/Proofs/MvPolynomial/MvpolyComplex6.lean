import Proofs.MvPolynomial.MvpolyAlgHomComplex9
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1076
open MvPolynomial AuxNs6291
open scoped Classical

abbrev AuxStruct302 {Γ : AuxStruct121} (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π) : Type 1 :=
  ULift.{1} {f : W π → (C π x).K // ∀ w, ∃ y, f w = (C π x).aux_sym_241 (D π) y}

def complexDef_18 {Γ : AuxStruct121} (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : AuxStruct302 C W D π x) (v : W π × B → ℂ) : Prop :=
  ∀ w, a.down.1 w = (C π x).aux_sym_241 (D π) fun m => v (w, m)

theorem aux_exists_lem_161 {Γ : AuxStruct121} (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : AuxStruct302 C W D π x) : ∃ v, complexDef_18 C W D π x a v := by
  choose y hy using a.down.2
  exact ⟨fun q => y q.1 q.2, hy⟩

abbrev auxDef_672 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ) : AuxStruct121 :=
  Γ.ext (AuxStruct302 C W D) (fun π => W π × B) (complexDef_18 C W D) (aux_exists_lem_161 C W D)

abbrev auxDef_6496 (Γ : AuxStruct121) (W : Γ.P → Type) : AuxStruct121 := (Γ.aux_sym_204 W).aux_sym_121.aux_sym_373 fun _ => B

abbrev auxDef_7132 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ) : AuxStruct121 :=
  (auxDef_6496 Γ W).ext (fun q x => AuxStruct302 C W D q.1.1 x.1) (fun q => W q.1.1 × B)
    (fun q x a v => complexDef_18 C W D q.1.1 x.1 a v) (fun q x a => aux_exists_lem_161 C W D q.1.1 x.1 a)

def auxDef_12091 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    Hom (((auxDef_672 Γ C W D).aux_sym_204 W).aux_sym_121.aux_sym_373 fun _ => B) (auxDef_7132 Γ C W D) :=
  ⟨fun q => q, AuxNs5212.id', fun s => ⟨(s.1.1, s.2), s.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun g => .inl (.inl g)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

def auxDef_5719 (Γ : AuxStruct121) (W : Γ.P → Type) (W' : (auxDef_6496 Γ W).P → Type) : Hom ((auxDef_6496 Γ W).aux_sym_373 W') Γ :=
  (Hom.auxDef_9289 _ _).trans ((Hom.auxDef_9289 _ _).trans ((Hom.aux_decl_223 _).trans (Hom.auxDef_240 Γ W)))

section
variable (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (hP : MvpolyComplexCoeffStruct) (hR : aux_sym_96)
variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
include hD hT hP hR

theorem of_complex_lem_697 (hC : AuxNs4528 Γ C) {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} (aux_sym_7413 : AuxNs5212 e) (he : ∀ π x, aux_sym_7568 ℂ (φ π x) ≤ e π)
    (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) ψ, AuxNs3672 Γ' (ρ.aux_decl_235 C) ψ → AuxNs111 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) :
    AuxNs3672 Γ C φ :=
  ⟨⟨e, aux_sym_7413, he⟩, AuxNs111.congr (h _ (auxDef_1858 Γ) _ (of_complex_lem_332 hD hT hP hR (hC.pull (auxDef_1858 Γ)) (AuxNs5212.snd AuxNs5212.id')
    (hD.var (Γ := Γ.aux_sym_121) fun _ => B))) fun _ _ => eq_comm⟩

theorem aux_lem_18894 (hC : AuxNs4528 Γ C) {W : Γ.P → Type} {D : Γ.P → ℕ} (aux_sym_8498 : AuxNs5212 D) :
    AuxNs5427 (auxDef_672 Γ C W D) ((Hom.auxDef_13928 Γ _ _ _ _).aux_decl_235 C) W fun _ x => x.2.down.1 := by
  obtain ⟨n, aux_sym_5630, hn⟩ := hC.1
  refine ⟨⟨fun p => 4 * D p.1 * n p.1, (((AuxNs5212.const 4).mul aux_sym_8498).mul aux_sym_5630).comp (AuxNs5212.aux_decl_341 AuxNs5212.id'), fun p x => ?_⟩, ?_⟩
  · show aux_sym_7568 ℂ (x.2.down.1 p.2) ≤ 4 * D p.1 * n p.1
    obtain ⟨y, hy⟩ := x.2.down.2 p.2
    rw [hy]
    exact (hR _ _ (hn p.1 x.1)).1 _ _
  have hb : AuxNs111 ((auxDef_6496 Γ W).aux_sym_373 fun q => W q.1.1 × B) fun q x =>
      (C q.1.1 x.1.1).aux_sym_241 (D q.1.1) (fun m => x.2 (q.1.2, m)) = (C q.1.1 x.1.1).aux_sym_241 q.2 x.1.2 :=
    eq_of_complex_lem_901 hD hT hP (hC.pull (auxDef_5719 Γ W fun q => W q.1.1 × B))
      (aux_sym_8498.comp (auxDef_5719 Γ W fun q => W q.1.1 × B).aux_sym_939) (AuxNs5212.snd AuxNs5212.id')
      (of_complex_lem_857 (hD.var (Γ := auxDef_6496 Γ W) fun q => W q.1.1 × B) fun q m => (q.1.2, m))
      (AuxNs3301.pull (hD.var (Γ := (Γ.aux_sym_204 W).aux_sym_121) fun _ => B) (Hom.auxDef_9289 (auxDef_6496 Γ W) _))
  have he : AuxNs111 (auxDef_7132 Γ C W D) fun q x => x.2.down.1 q.1.2 = (C q.1.1 x.1.1).aux_sym_241 q.2 x.1.2 :=
    hD.complex_fld_10 (Γ := auxDef_6496 Γ W) (Y := fun q x => AuxStruct302 C W D q.1.1 x.1) (W := fun q => W q.1.1 × B)
      (r := fun q x a v => complexDef_18 C W D q.1.1 x.1 a v) (h := fun q x a => aux_exists_lem_161 C W D q.1.1 x.1 a)
      (R := fun q x a => a.down.1 q.1.2 = (C q.1.1 x.1).aux_sym_241 q.2 x.2)
      (R' := fun q x v => (C q.1.1 x.1).aux_sym_241 (D q.1.1) (fun m => v (q.1.2, m)) = (C q.1.1 x.1).aux_sym_241 q.2 x.2) hb
      fun q x a v aux_sym_6589 => by rw [aux_sym_6589 q.1.2]
  exact AuxNs111.congr (he.pull (auxDef_12091 Γ C W D)) fun _ _ => Iff.rfl

theorem exists_of_complex_lem_17 (hC : AuxNs4528 Γ C) {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) (aux_sym_7413 : AuxNs5212 e)
    (hb : ∀ π x f, R π x f → ∃ f', (∀ w, aux_sym_7568 ℂ (f' w) ≤ e π) ∧ R π x f')
    (h_step_29834 : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) f, AuxNs5427 Γ' (ρ.aux_decl_235 C) (fun π => W (ρ.par π)) f →
      AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : AuxNs111 Γ fun π x => ∃ f, R π x f := by
  obtain ⟨n, aux_sym_5630, hn⟩ := hC.1
  obtain ⟨D, aux_sym_8498, h_step_19628⟩ : ∃ D : Γ.P → ℕ, AuxNs5212 D ∧ ∀ π k, k ≤ e π → k + (n π + 1) ^ 2 ≤ D π :=
    ⟨_, aux_sym_7413.add ((aux_sym_5630.add (AuxNs5212.const 1)).pow (AuxNs5212.const 2)), fun π k hk => Nat.add_le_add_right hk _⟩
  have h1 : AuxNs111 (Γ.aux_sym_373 fun π => W π × B) fun π x => ∃ a, complexDef_18 C W D π x.1 a x.2 :=
    AuxNs111.congr (hD.pure fun _ => True) fun π x => iff_true_intro
      ⟨⟨⟨fun w => (C π x.1).aux_sym_241 (D π) fun m => x.2 (w, m), fun _ => ⟨_, rfl⟩⟩⟩, fun _ => rfl⟩
  have h2 : AuxNs111 (auxDef_672 Γ C W D) fun π x => R π x.1 x.2.down.1 :=
    h_step_29834 (auxDef_672 Γ C W D) (Hom.auxDef_13928 Γ (AuxStruct302 C W D) (fun π => W π × B) (complexDef_18 C W D) (aux_exists_lem_161 C W D))
      (fun _ x => x.2.down.1) (aux_lem_18894 hD hT hP hR hC aux_sym_8498)
  refine AuxNs111.congr (hD.fld_2082 (Γ := Γ) (Y := AuxStruct302 C W D) (W := fun π => W π × B) (r := complexDef_18 C W D)
    (h := aux_exists_lem_161 C W D) (R := fun π x a => R π x a.down.1) h1 h2) fun π x =>
    ⟨fun ⟨f, hf⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨f', hf', hr⟩ := hb π x f hf
  exact ⟨⟨⟨f', fun w => (hR _ _ (hn π x)).2 _ _ (h_step_19628 π _ (hf' w))⟩⟩, hr⟩

end
end AuxNs1076
end aux_sym_5167.aux_sym_7037

