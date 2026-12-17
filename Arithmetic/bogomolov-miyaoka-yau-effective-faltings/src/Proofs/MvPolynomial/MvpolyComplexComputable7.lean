import Proofs.MvPolynomial.MvpolyComplexComputable13
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs1537
open aux_sym_5167.aux_sym_7037 MvPolynomial AuxNs5782 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem of_complex_lem_68 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) (SL : aux_decl_493) {Γ : AuxStruct121} {W : Γ.P → Type}
    {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a : ∀ π, Γ.X π → W π → ℂ}
    (h : AuxNs111 (Γ.aux_sym_373 W) fun π x => R π x.1 x.2) (ha : AuxNs3301 Γ W a) : AuxNs111 Γ fun π x => R π x (a π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, ha⟩ := ha
  obtain ⟨d', hd', le⟩ := hd.aux_sym_250
  have hb : AuxNs5212 fun π => max (max (G 0) (d' π)) (c π) := ((AuxNs5212.const _).max hd').max hc
  refine ⟨fun π => G (G (max (G (max (max (G 0) (d' π)) (c π))) (c π) + 2)),
    hG.comp (hG.comp (((hG.comp hb).max hc).add (.const 2))), fun π => ?_⟩
  obtain ⟨aux_sym_6736, ⟨E, v, hE, hR1⟩, e1⟩ := h π
  choose T aux_sym_3391 eT using fun j : W π => ha ⟨π, j⟩
  have hQ : AuxNs680 (G (max (max (G 0) (d' π)) (c π))) fun y : Γ.V π ⊕ Fin (c π) → ℂ => ∀ i, complexOptionDef_18 v T i y :=
    L.all _ _ _ _ (by simp) fun i => of_complex_option_lem_8 L (fun j => of_complex_lem_506 (aux_sym_3391 j)
      (le_max_of_le_left (le_max_of_le_right (le π j)))) (le_max_of_le_left (le_max_left _ _)) i
  have hS : AuxNs680 (c π) fun y : Γ.V π ⊕ Fin (c π) → ℂ => auxDef_258 E fun i => (aux_sym_23 (c π) v i).elim 0 y :=
    ⟨E, aux_sym_23 (c π) v, hE, fun _ => Iff.rfl⟩
  refine ⟨fun y => ∃ u : Fin (c π) → ℂ, (∀ i, complexOptionDef_18 v T i (Sum.elim y u)) ∧
      auxDef_258 E fun i => (aux_sym_23 (c π) v i).elim 0 (Sum.elim y u),
    L.ex _ _ _ _ (of_complex_lem_199 L (of_complex_lem_506 hQ (le_max_left _ _)) (of_complex_lem_506 hS (le_max_right _ _))), fun x y hr => ?_⟩
  have key : ∀ (j : W π) (t : ℂ), T j (Sum.elim y fun _ => t) ↔ t = a π x j := fun j t =>
    (eT j (x, fun _ => t) (Sum.elim y fun _ => t) ⟨hr, rfl⟩).symm
  refine (e1 (x, a π x) (Sum.elim y (a π x)) ⟨hr, rfl⟩).trans ((hR1 _).trans ?_)
  constructor
  · intro hs
    refine ⟨fun i => (v i).elim 0 (Sum.elim (fun _ => 0) (a π x)), fun i => of_complex_option_lem_2 fun j aux_sym_6589 =>
      (key j _).2 (by simp [aux_sym_6589]), SL.aux_sym_3679 E _ _ (fun i hi =>
        (eq_of_complex_option_lem_6 (lt_of_lt_of_le hi hE) fun j aux_sym_6589 => by simp [aux_sym_6589]).symm) hs⟩
  · rintro ⟨u, hw, hs⟩
    refine SL.aux_sym_3679 E _ _ (fun i hi => eq_of_complex_option_lem_6 (lt_of_lt_of_le hi hE) fun j aux_sym_6589 => ?_) hs
    exact (key j _).1 ((iff_of_complex_option_lem_3 (i := ⟨i, lt_of_lt_of_le hi hE⟩) aux_sym_6589).1 (hw _))

theorem of_complex_lem_851 (aux_sym_2321 : aux_decl_904) {P : Type} [AuxNs32 P] {V : P → Type} {R : ∀ π, (V π → ℂ) → Prop} (h : complexDef_57 V R)
    (π : P) (y y' : V π → ℂ) (hs : aux_sym_7859 y y') (hy : R π y) : R π y' := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨R', ⟨E, v, -, hR'⟩, e⟩ := h π
  have key : ∀ z : V π → ℂ, R π z ↔ auxDef_258 E fun i => (v i).elim 0 (Sum.elim Empty.elim z) := fun z =>
    (e (PUnit.unit, z) (Sum.elim Empty.elim z) ⟨trivial, rfl⟩).trans (hR' _)
  have hf : ∀ z : V π → ℂ, (fun i => (v i).elim 0 (Sum.elim Empty.elim z)) =
      fun i => aeval z ((v i).elim 0 (Sum.elim Empty.elim X : Empty ⊕ V π → MvPolynomial (V π) ℤ)) := by
    intro z
    funext i
    cases v i with
    | none => simp
    | some s =>
      cases s with
      | inl k => exact k.elim
      | inr k => simp
  refine (key y').2 (aux_sym_2321.shadow E _ _ (fun p => ?_) ((key y).1 hy))
  rw [hf y, hf y', ← aeval_bind₁, ← aeval_bind₁]
  exact hs _

abbrev auxDef_174 {Γ : AuxStruct121} (R : ∀ π, Γ.X π → Prop) : AuxStruct121 :=
  Γ.ext (fun π x => ULift.{1} (PLift (R π x))) (fun _ => Empty) (fun _ _ _ _ => True)
    fun _ _ _ => ⟨fun e => e.elim, trivial⟩

theorem aux_exists_lem_115 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R : ∀ π, Γ.X π → Prop} (hR : AuxNs111 Γ R)
    {S : ∀ π x, R π x → Prop} (h : AuxNs111 (auxDef_174 R) fun π x => S π x.1 x.2.down.down) :
    AuxNs111 Γ fun π x => ∃ h, S π x h :=
  (exists_of_complex_lem_27 hG L (R := fun π x a => S π x a.down.down) ((hR.pull (.auxDef_9289 Γ _)).congr fun _ _ =>
      ⟨fun ⟨a, _⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩, trivial⟩⟩) h).congr fun _ _ =>
    ⟨fun ⟨h, hs⟩ => ⟨⟨⟨h⟩⟩, hs⟩, fun ⟨a, hs⟩ => ⟨a.down.down, hs⟩⟩

theorem aux_exists_lem_245 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R : ∀ π, Γ.X π → Prop} {S : ∀ π x, R π x → Prop}
    (hR : AuxNs111 Γ R) (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)),
      AuxNs111 Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) : AuxNs111 Γ fun π x => ∃ h, S π x h :=
  aux_exists_lem_115 hG L hR (h _ (.auxDef_13928 _ _ _ _ _) fun _ x => x.2.down.down)

theorem aux_lem_1795 (hG : AuxNs5212 G) (L : MvpolyComplexCardStruct G) {Γ : AuxStruct121} {R S : ∀ π, Γ.X π → Prop} (hR : AuxNs111 Γ R)
    (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ), (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) →
      AuxNs111 Γ' fun π x => S (ρ.par π) (ρ.pt x)) : AuxNs111 Γ fun π x => R π x ∧ S π x :=
  (aux_exists_lem_115 hG L (S := fun π x _ => S π x) hR (h _ (.auxDef_13928 _ _ _ _ _) fun _ x => x.2.down.down)).congr
    fun _ _ => ⟨fun ⟨h, hs⟩ => ⟨h, hs⟩, fun ⟨h, hs⟩ => ⟨h, hs⟩⟩

end aux_sym_5167.aux_sym_7037.AuxNs1537
