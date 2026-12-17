module

public import Proofs.Topology.TendstoNhdsFilter34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem of_zmod_finset_lem_13 {Z : aux_sym_1797 → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, aux_sym_34 Z (y v)) (s) : aux_sym_34 Z (aux_sym_312 p C y s) :=
  (aux_lem_10354 Z).fib C y s hy

def aux_sym_3472 (x y : aux_sym_6687 W n) (s : OnePoint (ZMod p)) (E : aux_sym_1797 → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  aux_sym_5829 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem aux_lem_52 (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : aux_sym_6687 W n, aux_sym_3472 x y s = fun E => aux_sym_105 x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : aux_sym_6687 W n}
theorem aux_lem_17251 (hx : Eqv x) (hy : Eqv y) (s) : Eqv (aux_sym_3472 x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := aux_lem_52 (W := W) n s
  rw [he]
  exact aux_lem_15649 hx hy g _ (hE.comp (aux_lem_18682 e.toEquiv))

variable [W.IsDense]
theorem aux_lem_1544 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (s) {E} (hE : AuxNs2909 E) : AuxNs3846 (aux_sym_3472 x y s E) := by
  obtain ⟨e, he⟩ := aux_lem_52 (W := W) n s
  rw [he]
  exact (aux_lem_9981 hx hy).aux_sym_3123 _ (hE.comp (aux_lem_18682 e.toEquiv))

theorem aux_lem_19460 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (aux_sym_3472 x y s) (aux_sym_3472 x' y' s) := by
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
    (aux_sym_2906 : ∀ E, AuxNs2909 E → aux_sym_23 W θ (aux_sym_312 p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, AuxNs2909 (aux_sym_352 A B) →
      aux_sym_23 W θ (aux_sym_312 p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := aux_sym_8599 A h.aux_decl_90
    have sq := dist_le_of_nnreal_lem_48 h.aux_decl_90 h.aux_lem_150 (of_zmod_finset_lem_13 (C := C) (fun v _ => (hX v).aux_sym_35 h.aux_decl_90) s)
      (of_zmod_finset_lem_13 (C := C) (fun v _ => (hY v).aux_sym_35 h.snd) s) θ n₁ (c₁ ▸ aux_sym_6063 A h.aux_decl_90)
    rw [aux_sym_2906 B h.snd, (aux_iff_lem_2107 _).1 (h_step_53606 B h.snd), aux_eq_zero_lem_2150, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.aux_lem_5600 id)]
  exact congrArg (fun z => aux_sym_23 W θ (aux_sym_312 p C z s)) (funext fun v => le v E E' hE)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
