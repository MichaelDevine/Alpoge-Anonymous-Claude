module

public import Proofs.Measure.MeasureEventuallyFilterLe24

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Θ}

theorem aux_lem_30143 (hX : AuxNs2909 X) (hi : Indep X Z) (f : Θ → ℤ) :
    AuxNs2909 (aux_sym_76 X fun ω => f (Z ω)) ∧ Indep (aux_sym_76 X fun ω => f (Z ω)) Z :=
  hi.aux_sym_4519 hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem aux_lem_1050 (f : Θ → ℤ) : auxDef_10189 (aux_sym_76 X fun ω => f (Z ω)) (aux_sym_352 X Z) := fun _ _ e => by
  simp only [aux_sym_76, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem aux_sym_10186 {A : aux_sym_1797 → Γ} : auxDef_10189 A (aux_sym_352 A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem aux_sym_2975 {A : aux_sym_1797 → Γ} : auxDef_10189 Z (aux_sym_352 A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem aux_lem_22342 : auxDef_10189 Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : AuxStruct14 W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F} {Θ : Type} {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Θ}

theorem dist_le_of_zmod_lem_19 (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z) {X' : aux_sym_1797 → ZMod q} (hX' : AuxNs2909 X')
    (hi' : Indep X' (aux_sym_352 X Z)) {g : auxDef_4947} (aux_sym_3776 : aux_decl_574 g X = fun ω => X ω + X' ω) (h_step_430 : aux_decl_574 g X' = X') (aux_sym_2350 : aux_decl_574 g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : aux_sym_34 Z y) :
    dist (g • (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ y)))
      (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := aux_lem_30143 hX hi f
  have aux_sym_1778 : aux_sym_34 X' (aux_sym_11024 η lam • aux_sym_9505 W X') := of_nnreal_lem_478 (aux_sym_9660 hX'.1) _
  have aux_sym_864 : aux_decl_574 g (aux_sym_76 X fun ω => f (Z ω)) = fun ω => (aux_sym_76 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun aux_sym_3776 ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun aux_sym_2350 ω
    simp only [aux_sym_76, Function.comp, e₁, e₂, add_right_comm]
  rw [(dist_eq_lem_62 hi' ((aux_lem_13361 hX'.1).smul _) aux_sym_1778 ((h.eqv.aux_sym_35 hV).mono (aux_lem_1050 f)) (hy.mono aux_sym_2975)).2,
    aux_sym_5795, aux_sym_5795, aux_sym_1778 g h_step_430, hy g aux_sym_2350, h.eqv g _ hV, aux_sym_864]
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero, aux_sym_7494, aux_sym_7494 _ (yo (aux_sym_76 _ _))]
  exact h.up _ _ (aux_sym_3104.2 ⟨hV, hX', (hi'.mono aux_lem_22342 (aux_lem_1050 f)).symm⟩)

theorem aux_lem_19579 (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : aux_sym_34 Z y) {L : AuxNs2646 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : aux_sym_34 (aux_sym_352 X Z) u) (hs : AuxNs55 L ν ϑ R τ D (aux_sym_352 X Z) (fun i => yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (aux_sym_11024 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : aux_sym_1797 → ZMod q, AuxNs2909 X' → aux_sym_11024 η lam * dist (aux_sym_9505 W X') ((aux_sym_9505 W X').aux_decl_133 a) ≤ τ) :
    distDef_23 (δ + 2 * τ + D) (auxDef_13770 X (aux_decl_921 X u)) fun X => aux_sym_11024 η lam • aux_sym_9505 W X := by
  obtain ⟨X', hX', hi'⟩ := aux_lem_9289 (ZMod q) (hX.1.aux_sym_352 hi.2.1)
  obtain ⟨g, aux_sym_3776, aux_sym_2350⟩ := aux_lem_23983 hX (hi'.aux_lem_58 hi).2 fun c => Equiv.addRight c.1
  have h_step_430 : aux_decl_574 g X' = X' := congrArg (Prod.fst ∘ ·) aux_sym_2350
  set x := aux_sym_11024 η lam • aux_sym_9505 W X'
  set aux_sym_10735 := aux_sym_11024 η lam • (aux_sym_9505 W X').aux_decl_133 a
  have aux_sym_3123 : AuxNs3846 x := (aux_lem_13361 hX'.1).smul _
  have fix : aux_sym_34 X' x := of_nnreal_lem_478 (aux_sym_9660 hX'.1) _
  have range : aux_sym_740 aux_sym_10735 R := ((of_nnreal_lem_88 a _).smul _).mono ha
  have aux_sym_3679 : dist aux_sym_10735 x ≤ τ := by rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]; exact clip X' hX'
  have aux_sym_864 := hs X' (fun _ => x) (fun _ => aux_sym_10735) x (L.aux_decl_623 aux_sym_10735) g (δ + 2 * τ) hX' hi' (fun _ => ⟨aux_sym_3123, fix, range, aux_sym_3679⟩)
    aux_sym_3123 fix ((L.aux_iff_lem_856 0).1 (by rwa [L.aux_eq_lem_8088])) (by simp [L.aux_eq_zero_lem_672]) (by simp [L.aux_eq_zero_lem_672])
    (fun _ => by rw [L.aux_eq_lem_8088]; linarith) (by rw [L.aux_eq_lem_8088]; linarith) fun i => by
      have h_step_25637 := dist_lem_19 aux_sym_10735 (yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y) x (yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at h_step_25637
      linarith [dist_le_lem_183 g (aux_sym_10735 ⊞₂ (yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y)),
        dist_le_of_zmod_lem_19 h hX hi hX' hi' aux_sym_3776 h_step_430 (congrArg (Prod.snd ∘ ·) aux_sym_2350) (f i) hy]
  have h_step_9144 : aux_decl_574 g (aux_sym_352 X' X) = aux_sym_352 X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun h_step_430 ω) (congrFun aux_sym_3776 ω)
  have proj := (dist_le_lem_225 (g := g) (Z := aux_sym_352 X' X) (h_step_9144 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (h_step_9144 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans aux_sym_864
  obtain ⟨eqv, self⟩ := aux_eq_lem_10563 hX (aux_lem_12094 X u)
  rw [aux_eq_lem_11515 hi' aux_sym_10186 aux_sym_3123 fix hu, aux_sym_5795, fix g h_step_430, ← self, eqv g X hX, aux_sym_3776, aux_sym_7494, aux_sym_7494 x] at proj
  exact of_dist_lem_5 eqv (fun g E hE => by rw [smul_comm, aux_sym_7913 g hE.1])
    (aux_sym_3104.2 ⟨hX, hX', (hi'.mono aux_lem_22342 aux_sym_10186).symm⟩) proj

end aux_sym_4249.aux_sym_1256.AuxNs4126
