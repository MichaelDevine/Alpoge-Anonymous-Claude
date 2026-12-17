module

public import Proofs.Matrix.MatrixTendstoEventually11
public import Proofs.Topology.FilterLogFinsetInjective2
import Proofs.Matrix.MatrixTendstoEventuallyInjective2
import Proofs.Topology.TendstoEventuallyNhds16

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

section context
open AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem aux_lem_26103 {Q : aux_sym_1917 auxDef_9505 → Prop} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'}
    (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q :=
  AuxNs4474.aux_lem_26103 hs hs'

private theorem aux_lem_5263 (hE : ∀ a ∈ E, 0 < a) : aux_sym_141 I E aux_sym_1917.aux_sym_256 :=
  ⟨⟨⟨∅, AuxNs2836.aux_lem_14245⟩, fun t ht => by simp [AuxNs2836.aux_sym_24, ht]⟩,
    AuxNs2836.aux_lem_14577 AuxNs2836.aux_lem_14245 (empty_subset I), hE,
    fun s t hs hst _ => by simp [AuxNs2836.aux_sym_24, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem aux_eq_lem_6917 (x : aux_sym_1917 auxDef_9505) : x.add aux_sym_1917.aux_sym_256 = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [aux_sym_1917.add, AuxNs2836.aux_sym_24, ht]

private theorem AuxNs6462.aux_lem_6953 (Φ : AuxNs6462 F I E) (p : ℕ × ℕ) : AuxNs4902 (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.aux_sym_3134 p S).trans (F.aux_eq_lem_6618 _)

private theorem AuxNs6462.tendsto_nhds_of_finset_lem_3 {I₁ I₂ : Finset auxDef_9505} (hd : Disjoint I₁ I₂)
    (Φ : AuxNs6462 F (I₁ ∪ I₂) E) {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'}
    (hs : s.AuxNs91 (aux_sym_141 (I₁ ∪ I₂) E)) (hs' : s'.AuxNs91 (aux_sym_141 (I₁ ∪ I₂) E))
    (h : s.aux_sym_7508 I₁) {x' x'' : aux_sym_1917 auxDef_9505} (hx' : aux_sym_141 (I₁ ∪ I₂) E x') (h' : x'.AuxNs6217 I₂)
    (hx'' : aux_sym_141 (I₁ ∪ I₂) E x'') (h'' : x''.AuxNs6217 I₂) :
    Tendsto (fun p : ℕ × ℕ =>
      logFinsetCardDef_15 (Φ.Φ p) ((s.auxDef_11642 fun x => x.add x').aux_sym_39 s') (I₁ ∪ I₂) p.2 p.1 -
      logFinsetCardDef_15 (Φ.Φ p) ((s.auxDef_11642 fun x => x.add x'').aux_sym_39 s') (I₁ ∪ I₂) p.2 p.1)
      aux_sym_7389 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p => by simp [logFinsetCardDef_15]
  have aux_sym_8036 : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (aux_sym_8238.aux_nonempty_lem hj).some), by simp [aux_sym_3600, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(Fintype.card (ρ ⊕ ρ') : ℝ) * (a - X) - Fintype.card (ρ ⊕ ρ') * (b - X)‖ ≤
        Fintype.card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := aux_le_lem_700 (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := aux_le_lem_700 (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((tendsto_nhds_lem_63 K₁ K₁').add (tendsto_nhds_lem_63 K₂ K₂')).const_mul
    (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_le_lem_15 (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (aux_lem_27698 _ (s.auxDef_11642 fun x => x.add x') s' hj' (aux_sym_8036 _ hj'))
    (aux_lem_27698 _ (s.auxDef_11642 fun x => x.add x'') s' hj' (aux_sym_8036 _ hj'))
    (h₁ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.aux_lem_6953 p))
    (h₂ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.aux_lem_6953 p))

end context

theorem AuxNs6462.aux_lem_4057 (Φ : AuxNs6462 F I E) : finsetDef_429 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.auxDef_11642 (fun x => x.add aux_sym_1917.aux_sym_256) = s := by
    cases s
    simp [aux_sym_10109.auxDef_11642, aux_eq_lem_6917]
  have aux_sym_6589 : (s.auxDef_11642 fun x => x.add x').AuxNs91 (aux_sym_141 (K ∪ I₂) E) :=
    ⟨fun i => aux_lem_18312 (hs.1 i) hx', hs.2⟩
  have t := Φ.tendsto_nhds_of_finset_lem_3 hK hs hs' (fun i => AuxNs2836.aux_lem_14577 (h i) hK') hx' h'
    (aux_lem_5263 hx'.2.2.1) (AuxNs2836.aux_lem_14577 AuxNs2836.aux_lem_14245 (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 aux_sym_6589 hs')).sub
    (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end aux_sym_4249.AuxNs65
