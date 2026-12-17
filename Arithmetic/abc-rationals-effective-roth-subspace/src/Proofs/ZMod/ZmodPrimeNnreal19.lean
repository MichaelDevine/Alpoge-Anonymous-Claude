import Proofs.Metric.ZmodPrimeDist9
import Proofs.ZMod.ZmodPrimeNnreal3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.aux_sym_4366 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

private theorem of_zmod_lem_62 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs2909 (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ∧ AuxNs2909 (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) ∧
      Indep (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) :=
  aux_sym_3104.1 ((aux_lem_29502 hL ((zmod_bijective_lem_7 j).prodMap (zmod_bijective_lem_7 j))).comp
    (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _)))

private theorem of_zmod_nnreal_lem_18 [W.IsDense] (c : ℝ≥0) {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L'))
    {x y : W.M.F} (hx : aux_sym_34 (aux_sym_5456 p j ∘ L) x) (hy : aux_sym_34 (aux_sym_5456 p j ∘ L') y) :
    (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ x) ⊞₂ (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L') ⊞₂ y) =
      c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := of_zmod_lem_62 hL
  obtain ⟨e, e', aux_sym_6283⟩ := aux_sym_3104.1 low
  have hx := hx.mono (aux_sym_10186 _ (aux_sym_5456 p j ∘ L'))
  have hy := hy.mono (aux_sym_2975 (aux_sym_5456 p j ∘ L) _)
  have aux_sym_10448 : c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) =
      c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L') := by
    rw [(aux_sym_9780 aux_sym_6283).1, aux_sym_7451]
  refine ⟨?_, (dist_eq_lem_62 ind ((aux_lem_13361 low.1).smul c) (of_nnreal_lem_478 (aux_sym_9660 low.1) c) hx hy).2⟩
  rw [aux_sym_10448]
  exact (dist_eq_lem_155 ind ((aux_lem_13361 e.1).smul c) ((aux_lem_13361 e'.1).smul c) (aux_sym_10448 ▸ (aux_lem_13361 low.1).smul c)
    (of_nnreal_lem_478 ((aux_sym_9660 e.1).mono (aux_sym_10186 _ _)) c) (of_nnreal_lem_478 ((aux_sym_9660 e'.1).mono (aux_sym_2975 _ _)) c) hx hy).2.2

private theorem zmod_lem_132 (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    aux_sym_5456 p j (x + (s : ZMod (p ^ (j + 1))) * y) = aux_sym_5456 p j x + (s : ZMod (p ^ j)) * aux_sym_5456 p j y + κ (aux_sym_1611 p 0 x, aux_sym_1611 p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := zmod_eq_lem_19 (p := p) j
  obtain ⟨κ₂, h₂⟩ := zmod_eq_lem_162 (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (aux_sym_1611 p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, aux_sym_2518, zmod_eq_lem_170 (Nat.le_succ j), map_intCast]
  ring

private theorem of_zmod_lem_243 (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) (s : ℤ) :
    aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ aux_decl_292 A₁ A₂ s) (aux_sym_1611 p 0 ∘ A₂)) = aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) := by
  refine aux_eq_lem_12077 (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [aux_sym_352, aux_decl_292, Prod.mk.injEq, Function.comp, aux_sym_1907, aux_sym_2518] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem aux_lem_8708 : primeNnrealDef_7 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := aux_lem_31063 hA s
  obtain ⟨-, h_step_39723, -⟩ := of_zmod_lem_62 hL
  obtain ⟨h_step_54936, aux_sym_2424, -⟩ := aux_sym_3104.1 h_step_39723
  obtain ⟨low, high, ind⟩ := of_zmod_lem_62 hA
  obtain ⟨-, h_step_49254, -⟩ := aux_sym_3104.1 high
  obtain ⟨s₁, s₂⟩ := of_zmod_nnreal_lem_18 c hL (hx.eqv.aux_sym_35 h_step_54936) (hx'.eqv.aux_sym_35 aux_sym_2424)
  obtain ⟨κ, hκ⟩ := zmod_lem_132 (p := p) (j := j) s
  set aux_sym_5249 := aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)
  set H := aux_decl_292 (aux_sym_5456 p j ∘ A₁) (aux_sym_5456 p j ∘ A₂) s
  have uH : AuxNs2909 H := (aux_sym_3104.1 (aux_lem_31063 high s)).1
  have aux_sym_3413 : auxDef_10189 H (aux_sym_352 (aux_sym_5456 p j ∘ A₁) (aux_sym_5456 p j ∘ A₂)) := aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) s
  have aux_sym_2954 : aux_sym_5456 p j ∘ aux_decl_292 A₁ A₂ s = fun ω => H ω + κ (aux_sym_5249 ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • aux_sym_9505 W aux_sym_5249 ⊞₂ x (fun ω => H ω + κ (aux_sym_5249 ω)) = c • aux_sym_9505 W aux_sym_5249 ⊞₂ x H := by
    rw [aux_sym_7494, eq_of_nnreal_lem_301 hx.eqv hxF uH (ind.symm.mono aux_sym_3413 fun _ _ e => e) κ, aux_sym_7494]
  show (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ aux_decl_292 A₁ A₂ s) ⊞₂ x (aux_sym_5456 p j ∘ aux_decl_292 A₁ A₂ s)) ⊞₂
      (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ A₂) ⊞₂ x' (aux_sym_5456 p j ∘ A₂)) = _
  rw [s₁, s₂, of_zmod_lem_243, aux_sym_2954, carry]
  exact (dist_eq_lem_62 ind ((aux_lem_13361 low.1).smul c) (of_nnreal_lem_478 (aux_sym_9660 low.1) c) ((hx.eqv.aux_sym_35 uH).mono aux_sym_3413)
    ((hx'.eqv.aux_sym_35 h_step_49254).mono (aux_sym_2975 _ _))).2.symm

end aux_sym_5167.E.AuxNs6906
