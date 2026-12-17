module

public import Proofs.Measure.MeasureEventuallyFilterLe56

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
export _root_.aux_sym_4249.aux_sym_1256.AuxNs4126 (aux_eq_lem_9995 dist_le_lem_225 aux_lem_12094 of_nnreal_lem_478 of_dist_lem_5 aux_eq_lem_15845)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (of_nnreal_lem_88)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Θ}

theorem aux_lem_30143 (hX : AuxNs2909 X) (hi : Indep X Z) (f : Θ → ℤ) :
    AuxNs2909 (aux_sym_76 X fun ω => f (Z ω)) ∧ Indep (aux_sym_76 X fun ω => f (Z ω)) Z :=
  hi.aux_sym_4519 hX fun t => Equiv.addRight (f t : ZMod q)

omit [NeZero q] in
theorem aux_lem_1050 (f : Θ → ℤ) : auxDef_10189 (aux_sym_76 X fun ω => f (Z ω)) (aux_sym_352 X Z) := fun ω ω' e => by
  simp only [aux_sym_76, show X ω = X ω' from congrArg Prod.fst e, show Z ω = Z ω' from congrArg Prod.snd e]
theorem aux_sym_10186 {A : aux_sym_1797 → Γ} : auxDef_10189 A (aux_sym_352 A Z) := fun _ _ e => congrArg Prod.fst e
theorem aux_sym_2975 {A : aux_sym_1797 → Γ} : auxDef_10189 Z (aux_sym_352 A Z) := fun _ _ e => congrArg Prod.snd e
theorem aux_lem_22342 : auxDef_10189 Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : AuxStruct14 W n lam η} {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F} {Θ : Type}
  {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Θ}

theorem dist_le_of_zmod_lem_19 (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z) {X' : aux_sym_1797 → ZMod q}
    (hX' : AuxNs2909 X') (hi' : Indep X' (aux_sym_352 X Z)) {g : auxDef_4947} (aux_sym_3776 : aux_decl_574 g X = fun ω => X ω + X' ω)
    (h_step_430 : aux_decl_574 g X' = X') (aux_sym_2350 : aux_decl_574 g Z = Z) (f : Θ → ℤ) {y : W.M.F} (hy : aux_sym_34 Z y) :
    dist (g • (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ y)))
      (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  have aux_sym_1326 := (aux_lem_30143 hX hi f).1
  have aux_sym_9634 := aux_lem_1050 (X := X) (Z := Z) f
  have aux_sym_3303 : aux_decl_574 g (aux_sym_76 X fun ω => f (Z ω)) = fun ω => aux_sym_76 X (fun ω => f (Z ω)) ω + X' ω :=
    funext fun ω => by simp only [aux_decl_574, Function.comp_apply, aux_sym_76, show X (g.1.symm ω) = _ from
      congrFun aux_sym_3776 ω, show Z (g.1.symm ω) = _ from congrFun aux_sym_2350 ω, add_right_comm]
  have fb : aux_sym_34 (aux_sym_352 X Z) (yo (aux_sym_76 X fun ω => f (Z ω))) := fun g' hg => by
    rw [h.eqv g' _ aux_sym_1326, aux_eq_lem_15845 aux_sym_9634 hg]
  have aux_sym_10730 : aux_sym_34 (aux_sym_352 X Z) y := fun g' hg => hy g' (aux_eq_lem_15845 aux_sym_2975 hg)
  rw [(dist_eq_lem_62 hi' ((aux_lem_13361 hX'.1).smul _) (of_nnreal_lem_478 (aux_sym_9660 hX'.1) _) fb aux_sym_10730).2, aux_sym_5795,
    aux_sym_5795, smul_comm, aux_sym_7913 g hX'.1, h_step_430, h.eqv g _ aux_sym_1326, aux_sym_3303, hy g aux_sym_2350]
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero, aux_sym_7494 (aux_sym_11024 η lam • aux_sym_9505 W X'), aux_sym_7494 (aux_sym_11024 η lam • aux_sym_9505 W X')]
  exact h.up _ _ (aux_sym_3104.2 ⟨aux_sym_1326, hX', (hi'.mono aux_lem_22342 aux_sym_9634).symm⟩)

theorem aux_lem_19579 (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z) {ι : Type} [Fintype ι]
    (f : ι → Θ → ℤ) {y : W.M.F} (hy : aux_sym_34 Z y) {L : AuxNs2646 W.M W.mass}
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F} (hu : aux_sym_34 (aux_sym_352 X Z) u)
    (hs : AuxNs55 L ν ϑ R τ D (aux_sym_352 X Z) (fun i => yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (aux_sym_11024 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : aux_sym_1797 → ZMod q, AuxNs2909 X' → aux_sym_11024 η lam * dist (aux_sym_9505 W X') ((aux_sym_9505 W X').aux_decl_133 a) ≤ τ) :
    distDef_23 (δ + 2 * τ + D) (auxDef_13770 X (aux_decl_921 X u)) fun X => aux_sym_11024 η lam • aux_sym_9505 W X := by
  obtain ⟨X', h_step_31261, h_step_28884⟩ := aux_lem_9289 (ZMod q) (hX.1.aux_sym_352 hi.2.1)
  have i₂ : Indep X (aux_sym_352 X' Z) := (h_step_28884.aux_lem_58 hi).2
  obtain ⟨uS, aux_sym_6936⟩ := i₂.aux_sym_4519 hX fun w => Equiv.addRight w.1
  obtain ⟨g, aux_sym_3776, aux_sym_10767⟩ := aux_eq_lem_9995 hX uS i₂ aux_sym_6936
  have aux_sym_3776 : aux_decl_574 g X = fun ω => X ω + X' ω := aux_sym_3776
  have h_step_430 : aux_decl_574 g X' = X' := funext fun ω => congrArg Prod.fst (congrFun aux_sym_10767 ω)
  have aux_sym_2350 : aux_decl_574 g Z = Z := funext fun ω => congrArg Prod.snd (congrFun aux_sym_10767 ω)
  have aux_sym_2268 : AuxNs3846 (aux_sym_11024 η lam • aux_sym_9505 W X') := (aux_lem_13361 h_step_31261.1).smul _
  have fa : aux_sym_34 X' (aux_sym_11024 η lam • aux_sym_9505 W X') := of_nnreal_lem_478 (aux_sym_9660 h_step_31261.1) _
  have aux_sym_3679 : dist (aux_sym_11024 η lam • (aux_sym_9505 W X').aux_decl_133 a) (aux_sym_11024 η lam • aux_sym_9505 W X') ≤ τ := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]; exact clip X' h_step_31261
  have rc : aux_sym_740 (aux_sym_11024 η lam • (aux_sym_9505 W X').aux_decl_133 a) R := ((of_nnreal_lem_88 a _).smul _).mono ha
  generalize aux_sym_11024 η lam • (aux_sym_9505 W X').aux_decl_133 a = c at aux_sym_3679 rc
  have mv : ∀ z, dist (g • (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ z)) (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ z) ≤ δ →
      dist (g • (c ⊞₂ z)) (c ⊞₂ z) ≤ δ + 2 * τ := fun z hz => by
    linarith [dist_le_lem_183 g (c ⊞₂ z) (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ z),
      show dist (c ⊞₂ z) (_ ⊞₂ z) ≤ _ by simpa using dist_lem_19 c z (aux_sym_11024 η lam • aux_sym_9505 W X') z]
  have move := hs X' (fun _ => _) (fun _ => c) _ (L.aux_decl_623 c) g
    (δ + 2 * τ) h_step_31261 h_step_28884 (fun _ => ⟨aux_sym_2268, fa, rc, aux_sym_3679⟩) aux_sym_2268 fa
    ((L.aux_iff_lem_856 0).1 (by rwa [L.aux_eq_lem_8088])) (by simp [L.aux_eq_zero_lem_672]) (by simp [L.aux_eq_zero_lem_672])
    (fun _ => by rw [L.aux_eq_lem_8088]; linarith) (by rw [L.aux_eq_lem_8088]; linarith)
    fun i => mv _ (dist_le_of_zmod_lem_19 h hX hi h_step_31261 h_step_28884 aux_sym_3776 h_step_430 aux_sym_2350 (f i) hy)
  have h_step_5165 : aux_decl_574 g (aux_sym_352 X' X) = aux_sym_352 X' fun ω => X ω + X' ω := by
    show aux_sym_352 (aux_decl_574 g X') (aux_decl_574 g X) = _; rw [h_step_430, aux_sym_3776]
  have f₁ : auxDef_10189 (aux_sym_352 X' X) (aux_sym_352 X' fun ω => X ω + X' ω) := fun _ _ e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e; beta_reduce at h₂; rw [h₁] at h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  have pm := dist_le_lem_225 (g := g) (Z := aux_sym_352 X' X) (by rw [h_step_5165]; exact f₁)
    (by rw [h_step_5165]; exact fun _ _ e => by simp_all) (aux_sym_11024 η lam • aux_sym_9505 W X' ⊞₂ u)
  rw [aux_eq_lem_11515 h_step_28884 aux_sym_10186 aux_sym_2268 fa hu, aux_sym_5795, smul_comm, aux_sym_7913 g h_step_31261.1, h_step_430] at pm
  obtain ⟨eq, aux_sym_6150⟩ := aux_eq_lem_10563 hX (aux_lem_12094 X u)
  refine of_dist_lem_5 eq (fun g' E hE => by rw [smul_comm, aux_sym_7913 g' hE.1])
    (aux_sym_3104.2 ⟨hX, h_step_31261, i₂.mono aux_lem_22342 aux_sym_10186⟩) ?_
  rw [← aux_sym_3776, aux_eq_lem_8032 (aux_lem_12094 X u), aux_sym_6150, aux_sym_7494 _ (aux_sym_11024 η lam • aux_sym_9505 W X'), aux_sym_7494 (aux_decl_921 X u)]
  exact pm.trans move

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
