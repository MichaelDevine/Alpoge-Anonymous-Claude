module

public import Proofs.Topology.TendstoNhdsFilter

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs148
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem of_zmod_finset_lem_13 {Z : aux_sym_1797 → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, aux_sym_34 Z (y v)) (s) : aux_sym_34 Z (aux_sym_312 p C y s) := fun g hg => by
  rw [eq_of_zmod_lem_330]
  exact aux_sym_2444.aux_eq_lem_16612 C (fun v aux_sym_6589 => hy v aux_sym_6589 g hg) s

def aux_sym_3472 (x y : aux_sym_6687 W n) (s : OnePoint (ZMod p)) (E : aux_sym_1797 → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  aux_sym_5829 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem aux_lem_52 (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : aux_sym_6687 W n, aux_sym_3472 x y s = fun E => aux_sym_105 x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : aux_sym_6687 W n}
theorem aux_lem_17251 (hx : Eqv x) (hy : Eqv y) (s) : Eqv (aux_sym_3472 x y s) := by
  obtain ⟨e, he⟩ := aux_lem_52 (W := W) n s
  rw [he]
  exact (aux_lem_15649 hx hy).comp (aux_lem_18682 e.toEquiv)

variable [W.IsDense]
theorem aux_lem_1544 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (s) {E} (hE : AuxNs2909 E) : AuxNs3846 (aux_sym_3472 x y s E) := by
  obtain ⟨e, he⟩ := aux_lem_52 (W := W) n s
  rw [he]
  exact (aux_lem_9981 hx hy).aux_sym_3123 _ (hE.comp (aux_lem_18682 e.toEquiv))
theorem aux_lem_19460 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') (s) :
    Le (aux_sym_3472 x y s) (aux_sym_3472 x' y' s) := by
  obtain ⟨e, he⟩ := aux_lem_52 (W := W) n s
  rw [he, he]
  exact aux_lem_8828 e (aux_lem_4465 hx hy hx' hy' h₁ h₂)
theorem aux_lem_2190 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : AuxStruct273 y') {s}
    (h : Le (aux_sym_3472 x y s) (aux_sym_3472 x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := aux_lem_52 (W := W) n s
  rw [he, he] at h
  exact aux_lem_30150 hx hy hx' hy' (aux_lem_7060 e h)

theorem aux_lem_20811 [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (aux_sym_1797 → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', AuxNs2909 (aux_sym_352 E E') →
      aux_sym_312 p C (fun v => X v E ⊞₂ Y v E') s = aux_sym_312 p C (fun v => X v E) s ⊞₂ aux_sym_312 p C (fun v => Y v E') s)
    {Φ Ψ : (aux_sym_1797 → Γ) → W.M.F} (aux_sym_6063 : ∀ E, AuxNs2909 E → AuxNs3846 (Φ E)) (h_step_53606 : ∀ E, AuxNs2909 E → AuxNs3846 (Ψ E))
    (aux_sym_8599 : ∀ E, AuxNs2909 E → AuxNs3846 (aux_sym_312 p C (fun v => X v E) s) ∧ aux_sym_23 W θ (aux_sym_312 p C (fun v => X v E) s) = Φ E)
    (aux_sym_2906 : ∀ E, AuxNs2909 E → aux_sym_23 W θ (aux_sym_312 p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) : Le Φ Ψ := by
  have split : ∀ E E', AuxNs2909 (aux_sym_352 E E') →
      aux_sym_23 W θ (aux_sym_312 p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨aux_sym_3123, h_step_39785⟩ := aux_sym_8599 E hE.aux_decl_90
    have aux_sym_3679 := dist_le_of_nnreal_lem_48 hE.aux_decl_90 hE.aux_lem_150 (of_zmod_finset_lem_13 (fun v _ => (hX v).aux_sym_35 hE.aux_decl_90) s)
      (of_zmod_finset_lem_13 (C := C) (fun v _ => (hY v).aux_sym_35 hE.snd) s) θ aux_sym_3123 (h_step_39785 ▸ aux_sym_6063 E hE.aux_decl_90)
    rw [h_step_39785, aux_sym_2906 E' hE.snd, (aux_iff_lem_2107 _).1 (h_step_53606 E' hE.snd), aux_eq_zero_lem_2150, mul_zero, ← add E E' hE] at aux_sym_3679
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm aux_sym_3679 (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.aux_lem_5600 fun c => c)]
  exact congrArg (fun z => aux_sym_23 W θ (aux_sym_312 p C z s)) (funext fun v => le v E E' hE)

end aux_sym_4249.AuxNs4096.AuxNs148
