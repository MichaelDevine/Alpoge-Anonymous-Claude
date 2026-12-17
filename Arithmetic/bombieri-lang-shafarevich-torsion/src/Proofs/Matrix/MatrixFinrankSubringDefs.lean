import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open Matrix Module
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open Fintype (card)

structure AuxNs5464 : Prop where
  aux_sym_7347 : aux_sym_8266
  aux_sym_720 : AuxNs4434
  avg : auxDef_9628
  key : aux_sym_4376
  aux_sym_5337 : auxDef_295
  aux_sym_9431 : auxDef_9964
  tor : auxDef_11570
  sub : auxDef_6731
  aux_sym_4418 : AuxNs5142
  iso : auxDef_388
  ord : auxDef_6686
  num : AuxNs1720
  aux_sym_7266 : auxDef_12990
  aux_sym_1716 : auxDef_2683
  aux_sym_3763 : auxDef_3040
  aux_sym_4448 : matrixDef_70
  aux_sym_5776 : auxDef_727
  aux_sym_8773 : auxDef_493
  aux_sym_7614 : auxDef_7068
  aux_sym_4294 : auxDef_5343

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ}
  {X Y R h : ℕ} {k : AuxStruct297} {r : aux_sym_4831 k →* Γ} {χ : Γ → aux_sym_6885} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem aux_sym_270.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : aux_sym_270 X S) : aux_sym_270 Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem aux_sym_2482.mono {x} (l : X ≤ Y) (s : aux_sym_2482 (ι := ι) X x) : aux_sym_2482 Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem aux_sym_142.mono (l : X ≤ Y) (s : aux_sym_142 L Δ X) : aux_sym_142 L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem aux_sym_83.mono (l : X ≤ Y) : aux_sym_83 L Δ X → aux_sym_83 L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem AuxStruct228.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : AuxStruct228 j X → AuxStruct228 j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem AuxNs199.mono (l : X ≤ Y) (s : AuxNs199 L L' Δ X) : AuxNs199 L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem AuxNs118.mono {c} (l : X ≤ Y) (p : AuxNs118 L L' r c X) : AuxNs118 L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.aux_sym_4448.mono l, fun Δ => (p.iso Δ).mono l, p.aux_sym_8081.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.aux_sym_9431 n H s a (l.trans_lt b), fun n => (p.aux_sym_4418 n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem aux_eq_lem_5612 : Hom L L' ⊥ = Hom (.matrixDef_266 L.j) (.matrixDef_266 L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem AuxNs4167.aux_sym_254 (i : AuxNs4167 L L') : AuxNs4167 (L.aux_sym_254 r) (L'.aux_sym_254 r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem Sc.mono {h'} (s : Sc h R) (l : h' ≤ h) : Sc h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace AuxNs5464
variable (o : AuxNs5464) (s : Sc h R) (f : FiniteDimensional ℚ k)
include o s f

theorem aux_sym_216 {L : aux_sym_10109 (aux_sym_4831 k) ι} (l : 4 * card ι ≤ h) (m : aux_sym_7954 k L) :
    (∃ N ≤ aux_sym_9569 18 R (finrank ℚ k), Proj (Hom (.matrixDef_266 L.j) (.matrixDef_266 L.j) ⊥) N) ∧ AuxStruct228 L.j (aux_sym_9569 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.aux_sym_4294 k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.aux_sym_7266 _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.aux_sym_3763 ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.aux_sym_1716 _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.aux_sym_3763 ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.aux_sym_4448 ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem aux_sym_21 (l : 4 * card ι ≤ h) (g : aux_sym_8606 k r χ L) (Δ) : aux_sym_142 L Δ (aux_sym_9569 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.aux_sym_216 s f l ((o.aux_sym_7614 k ι ι _).1 _ i.aux_sym_254 g.aux_sym_1274)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.aux_sym_7347 _ _ _ L₁ L).2.2.1 i).2.2 χ g.aux_sym_5331) ((o.aux_sym_720 _ _ _ L₁ L).1 i g.aux_sym_9307)
    (aux_eq_lem_5612 (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem aux_sym_39 (g : aux_sym_8606 k r χ L) (g' : aux_sym_8606 k r χ L') (n : aux_sym_5787 L L') (n' : aux_sym_5787 L' L) : aux_sym_8606 k r χ (L.aux_sym_39 L') :=
  let ⟨E, e⟩ := g.aux_sym_5331; let ⟨E', e'⟩ := g'.aux_sym_5331
  ⟨⟨_, (o.aux_sym_7347 _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.aux_sym_720 _ _ _ L L').2.1 g.aux_sym_9307 n n' g'.aux_sym_9307, o.aux_sym_5776 k ι κ _ _ g.aux_sym_1274 g'.aux_sym_1274⟩

theorem aux_lem_3530 (l : 8 * card ι ≤ h) (g : aux_sym_8606 k r χ L) : Sub L (aux_sym_9569 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.aux_sym_21 s f (by rw [Fintype.card_sum]; omega) (o.aux_sym_39 g g g.aux_sym_9307 g.aux_sym_9307) ⊤
  have b := (o.aux_sym_7347 _ _ _ L L).2.2.2.1 L L₁ (o.aux_sym_7347 _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.aux_sym_5331 (((o.aux_sym_7347 _ _ _ L₁ L).2.2.1 i).2.2 χ g.aux_sym_5331)
    fun L₂ c => a L₂ (((o.aux_sym_7347 _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end AuxNs5464

theorem aux_lem_17330 (o : AuxNs5464) : auxDef_12031 := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, aux_sym_9569 a R (finrank ℚ k) ≤ aux_sym_9569 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.aux_sym_21 s f (by rw [Fintype.card_sum]; omega) (o.aux_sym_39 G G' n n')
  have aux_sym_6682 : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : aux_sym_10109 Γ μ}, Sub M (aux_sym_9569 20 R (finrank ℚ k)) →
      Sub M (aux_sym_9569 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have aux_sym_874 := (o.aux_sym_720 _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.aux_sym_5331 (o.aux_sym_21 s f (by omega) G Δ)).mono u,
    (o.aux_sym_216 s f (by omega) G.aux_sym_1274).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.aux_sym_5331 G'.aux_sym_5331 (two Δ)).mono u,
    o.aux_sym_5337 _ _ _ L L' χ _ G.aux_sym_5331 G'.aux_sym_5331 (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    aux_sym_6682 (o.aux_lem_3530 s f (by omega) G), o.aux_sym_9431 _ _ L χ _ G.aux_sym_5331 (o.key _ _ _ _ _ ((o.aux_sym_21 s f
      (by rw [Fintype.card_sum]; omega) (o.aux_sym_39 G G G.aux_sym_9307 G.aux_sym_9307) ⊤).mono (up _ (by omega)))),
    o.aux_sym_4418 _ _ L _ (aux_sym_6682 (o.aux_lem_3530 s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨aux_sym_874.2 χ G.aux_sym_5331, aux_sym_874.1 G.aux_sym_9307, (o.aux_sym_7614 k ι ι _).2 G.aux_sym_1274⟩)),
    o.tor _ _ _ c _ G.aux_sym_5331.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.aux_sym_216 s f (by rw [Fintype.card_sum]; omega)
    ((o.aux_sym_7614 k _ _ _).1 L₁ i (o.aux_sym_5776 k ι ι _ _ G.aux_sym_1274 (o.aux_sym_8773 k ι _ c hc G.aux_sym_1274)))).1
  exact ⟨N, a.trans (up _ (by omega)), aux_eq_lem_5612 (L := L₁) (L' := L₁) ▸ b⟩

end aux_sym_9716
