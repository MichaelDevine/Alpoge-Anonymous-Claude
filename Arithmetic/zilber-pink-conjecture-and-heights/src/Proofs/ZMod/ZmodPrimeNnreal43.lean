module
public import Proofs.General.Nnreal47
public import Proofs.Finset.NnrealFinsetCardLe20
public import Proofs.ZMod.ZmodCardLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

def auxDef_13368 (H N' : ℕ) (v : ℤ) : aux_sym_1797 → ℤ := fun o => auxDef_3995 H N' o + v * auxDef_10829 N' o

def finsetDef_12 (H N' : ℕ) : Finset aux_sym_247 := {aux_sym_225 H 0, aux_sym_225 N' 1, aux_sym_225 N' 2}

def auxDef_13054 (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure AuxNs5480 (p n H N' : ℕ) [NeZero p] (v : ℤ) (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : aux_sym_1797 → ZMod (p ^ (n + 1))
  E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))
  R : aux_sym_1797 → Fin (auxDef_13054 p n H N')
  R' : aux_sym_1797 → Fin (auxDef_13054 p n H N')
  aux_sym_4795 : AuxNs2909 fun o => (E₁ o, E₂ o, R o, R' o)
  aux_sym_3282 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o
  aux_sym_1497 : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_step_26997 o
  dec : aux_sym_297 (fun o => auxDef_13368 H N' v o ≠ ((E₁ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R o : ℕ) : ℤ)) ≤ τ
  aux_sym_10547 : aux_sym_297 (fun o => auxDef_13368 H N' (v + p) o ≠
    ((E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R' o : ℕ) : ℤ)) ≤ τ
  top : ∃ (f : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (auxDef_13054 p n H N') × Fin (auxDef_13054 p n H N') →
      ((m : finsetDef_12 H N') → Fin (AuxClass.size (m : aux_sym_247))))
    (g : ((m : finsetDef_12 H N') → Fin (AuxClass.size (m : aux_sym_247))) →
      ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (auxDef_13054 p n H N') × Fin (auxDef_13054 p n H N')),
    aux_sym_297 (fun o => aux_sym_9859 (finsetDef_12 H N') o ≠ f (E₁ o, h_step_26997 o, R o, R' o)) ≤ τ ∧
      aux_sym_297 (fun o => (E₁ o, h_step_26997 o, R o, R' o) ≠ g (aux_sym_9859 (finsetDef_12 H N') o)) ≤ τ

theorem nonempty_of_zmod_prime_lem {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (aux_sym_6589 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)}
    {τ₀ : ℝ} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) (hi : Indep h_step_26997 (aux_sym_352 (auxDef_3995 H N') h_step_36706))
    (h₁ : aux_sym_297 (fun o => h_step_36706 o ≠ aux_sym_4713 (p ^ n) (auxDef_3995 H N') o) ≤ τ₀)
    (h₂ : aux_sym_297 (fun o => h_step_26997 o ≠ aux_sym_4713 (p ^ n) (auxDef_10829 N') o) ≤ τ₀) :
    Nonempty (AuxNs5480 p n H N' v h_step_36706 h_step_26997
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : AuxNs2909 (aux_sym_9859 (finsetDef_292 H N')) := of_finset_lem_335 _
  have h_step_25479 := card_le_of_finset_lem_20 hTU (zmodDef_232 p n H N' v) (aux_lem_9198 hH) (zmod_card_le_lem_8 hH hN hHp)
  have h_step_25688 : Loc fun o => zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o) :=
    (aux_sym_1069.of_finset_lem_390 _).comp (zmodDef_232 p n H N' v)
  have h_step_5175 : AuxNs2909 fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) :=
    aux_sym_1069.aux_lem_17925 h_step_53101
      ⟨fun aux_sym_1303 => (aux_sym_1303.1 + (v : ZMod (p ^ n)) * aux_sym_1303.2, aux_sym_1303.2), fun aux_sym_1303 => (aux_sym_1303.1 - (v : ZMod (p ^ n)) * aux_sym_1303.2, aux_sym_1303.2),
        fun aux_sym_1303 => by simp, fun aux_sym_1303 => by simp⟩
  have h0 : aux_sym_297 (fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) ≠
      (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (AuxNs325.aux_le_lem_2945 ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [aux_sym_4713] at hb1 hb2
    rw [aux_eq_lem_14223 hH hN] at hb1
    rw [aux_eq_lem_10440 (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o = ((aux_sym_2083 v (aux_sym_9859 (finsetDef_292 H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold aux_sym_2083
    push_cast
    ring
  obtain ⟨Z, aux_sym_5944, h_step_14523⟩ := le_of_finset_card_lem_12 h_step_25688 h_step_25479 h_step_5175 h0
  obtain ⟨e, he, h_step_15621⟩ := aux_lem_9289 (ZMod p) aux_sym_5944.1
  have h_step_4066 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o)) Z) e) :=
    aux_sym_3104.2 ⟨aux_sym_5944, he, h_step_15621.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (zmodDef_240 p n t.1.1.1 t.1.2.1, zmodDef_240 p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have aux_sym_5336 := zmod_injective_lem_4 (p := p) (n := n)
        (show (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (x, d) =
          (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (x₂, d₂) from h1)
      have aux_sym_5555 := zmod_injective_lem_4 (p := p) (n := n)
        (show (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (y, d') =
          (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at aux_sym_5336 aux_sym_5555
      obtain ⟨rfl, rfl⟩ := aux_sym_5336
      obtain ⟨rfl, rfl⟩ := aux_sym_5555
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have h_step_29993 := aux_sym_1069.aux_lem_17925 h_step_4066 (Equiv.ofBijective F hF)
  have hg := aux_le_lem_6451 (n := n) hH hN aux_sym_6589 hv'
  have h_step_20399 : aux_sym_297 (fun o => Z o ≠ (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).2) ≤
      aux_sym_297 (fun o => ¬ auxDef_9807 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)) + (τ₀ + τ₀) := h_step_14523
  have key : ∀ A : aux_sym_1797 → Prop, (∀ o, (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) =
      (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).1 → Z o = (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).2 →
      auxDef_9807 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o) → ¬ A o) →
      aux_sym_297 A ≤ 4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H := by
    intro A hA
    have s1 : aux_sym_297 A ≤ aux_sym_297 (fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) ≠
        (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).1) +
        aux_sym_297 (fun o => Z o ≠ (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).2 ∨
          ¬ auxDef_9807 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)) := by
      refine AuxNs325.aux_le_lem_2945 ?_
      intro o h1 h2 h_step_42651
      refine hA o (not_not.mp h1) ?_ ?_ h_step_42651
      · by_contra h
        exact h2 (Or.inl h)
      · by_contra h
        exact h2 (Or.inr h)
    have s2 : aux_sym_297 (fun o => Z o ≠ (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).2 ∨
        ¬ auxDef_9807 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)) ≤
        aux_sym_297 (fun o => Z o ≠ (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).2) +
        aux_sym_297 (fun o => ¬ auxDef_9807 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)) := by
      refine AuxNs325.aux_le_lem_2945 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    have e1 : 6 * (H' : ℝ) / H = 6 * ((H' : ℝ) / H) := by ring
    have e2 : 16 * (H' : ℝ) / H = 16 * ((H' : ℝ) / H) := by ring
    have aux_sym_7858 : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have aux_sym_755 : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, aux_sym_7858] at hg
    rw [e2, aux_sym_755]
    linarith
  have hL : ∀ o w, auxDef_13368 H N' w o = aux_sym_2083 w (aux_sym_9859 (finsetDef_292 H N') o) := by
    intro o w
    unfold auxDef_13368 aux_sym_2083
    rw [aux_eq_lem_14223 hH hN, aux_eq_lem_10440 hN]
  have h_step_38019 : ∀ o, (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) = (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).1 →
      Z o = (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).2 → auxDef_9807 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o) →
      (zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1, h_step_26997 o, (Z o).2.1, (Z o).2.2) =
        zmodDef_258 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o) := by
    intro o hA hB hG
    have hA1 : h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o = (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : h_step_26997 o = (zmodDef_232 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, zmod_eq_lem_154 hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1
    E₂ := fun o => zmodDef_240 p n (h_step_26997 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    aux_sym_4795 := h_step_29993
    aux_sym_3282 := fun o => zmod_eq_lem_188 _ _
    aux_sym_1497 := fun o => zmod_eq_lem_188 _ _
    dec := ?_
    aux_sym_10547 := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG aux_sym_8036
    apply aux_sym_8036
    have h := congrArg (fun t => t.1) (h_step_38019 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (h_step_38019 o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := zmod_eq_lem_239 (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG aux_sym_8036
    apply aux_sym_8036
    have h := congrArg (fun t => t.1) (h_step_38019 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (h_step_38019 o hA hB hG)
    have hY : h_step_26997 o = (auxDef_6355 (aux_sym_9859 (finsetDef_292 H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * zmodDef_240 p n (h_step_26997 o) (e o) =
        (aux_sym_2083 (v + p) (aux_sym_9859 (finsetDef_292 H N') o) : ZMod (p ^ (n + 1))) := by
      rw [h, zmod_eq_lem_153 hY, aux_eq_lem_5684]
      unfold zmodDef_258
      push_cast
      ring
    rw [hsum, h', hL o (v + p)]
    have := zmod_eq_lem_239 (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.2.2.1 hG.2.2.2
    push_cast at this
    exact this.symm
  · refine ⟨zmodDef_300 p n H N' v, zmodDef_258 p n H N' v, key _ ?_, key _ ?_⟩
    · intro o hA hB hG aux_sym_8036
      apply aux_sym_8036
      exact ((congrArg (zmodDef_300 p n H N' v) (h_step_38019 o hA hB hG)).trans (aux_eq_lem_4353 hH hG)).symm
    · intro o hA hB hG aux_sym_8036
      exact aux_sym_8036 (h_step_38019 o hA hB hG)

end aux_sym_9833
