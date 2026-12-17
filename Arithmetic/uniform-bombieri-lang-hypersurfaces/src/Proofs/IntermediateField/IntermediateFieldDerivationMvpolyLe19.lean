import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.Valuation.ValuationDerivationMvpolyIff
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly57
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs776.W
open MvPolynomial IntermediateField Set Module AuxNs2186.W
open aux_sym_9017 (AuxStruct77 aux_sym_4644 ht aux_lt_lem_574 aux_lem_31587 aux_ne_zero_lem_662 aux_le_lem_338)
open aux_sym_10583 (Over)
open Fintype (card)
open scoped Classical
theorem aux_sym_10951 {a R W B : ℕ → ℕ} (ha : ∀ s, a s ≤ E (100 ^ 1) s) (hR : ∀ s, R s ≤ E (100 ^ 1) s) (hW : ∀ s, W s ≤ E (100 ^ 1) s) (hB : ∀ s, B s ≤ E (100 ^ 5) s) (s : ℕ) :
    ∃ c₁ s₁ s₂ s₃ s₄, (s + 2 + a s) * (a s + 1) = c₁ ∧ s * c₁ + s = s₁ ∧ s + 2 + a s + R s₁ = s₂ ∧ s * (c₁ * (W s₂ + 1)) + s = s₃ ∧ W s₂ + s₃ + R s₃ + 1 = s₄ ∧ B s₄ ≤ E (100 ^ 6) s := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have aux_sym_8407 : aux_sym_5701 7 100 s (a s) := aux_sym_5701.mono (ha s)
  have n1 : aux_sym_5701 7 102 s (s + 2 + a s) := .add (.aux_decl_289 .aux_decl_256) aux_sym_8407.mono
  have c1 : aux_sym_5701 7 103 s ((s + 2 + a s) * (a s + 1)) := .mul n1 (.aux_decl_289 aux_sym_8407.mono)
  generalize (s + 2 + a s) * (a s + 1) = c₁ at c1 ⊢
  have s1 : aux_sym_5701 7 105 s (s * c₁ + s) := .add (.mul .aux_decl_256 c1) .aux_decl_256
  have r1 : aux_sym_5701 7 205 s (R (s * c₁ + s)) := aux_sym_5701.mono (aux_sym_5701.aux_sym_387 (hR _) s1)
  have s2 : aux_sym_5701 7 206 s (s + 2 + a s + R (s * c₁ + s)) := .add n1.mono r1
  generalize s + 2 + a s + R (s * c₁ + s) = s₂ at s2 ⊢
  have w : aux_sym_5701 7 306 s (W s₂) := aux_sym_5701.mono (aux_sym_5701.aux_sym_387 (hW _) s2)
  have aux_sym_7098 : aux_sym_5701 7 310 s (s * (c₁ * (W s₂ + 1)) + s) := .add (.mul .aux_decl_256 (.mul c1.mono (.aux_decl_289 w))) .aux_decl_256
  generalize s * (c₁ * (W s₂ + 1)) + s = s₃ at aux_sym_7098 ⊢
  have aux_sym_1252 : aux_sym_5701 7 410 s (R s₃) := aux_sym_5701.mono (aux_sym_5701.aux_sym_387 (hR _) aux_sym_7098)
  have aux_sym_9858 : aux_sym_5701 7 413 s (W s₂ + s₃ + R s₃ + 1) := .aux_decl_289 (.add (.add w.mono aux_sym_7098.mono) aux_sym_1252.mono)
  exact aux_sym_5701.mono (aux_sym_5701.aux_sym_387 (hB _) aux_sym_9858)
section
variable {k K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem aux_sym_2231 {s s' l c : ℕ} {z : ι → K} {x : κ → K} {u : K} (h : aux_sym_7121 D s l z u) (d : aux_sym_9049 k z c x) (c0 : 0 < c) (e : s * c ≤ s') : ∃ u', aux_sym_7121 D s' (l * c) x u' := by
  obtain ⟨aux_sym_7933, u0, aux_sym_9835, v⟩ := h
  obtain ⟨φ, aux_sym_5027, hφ⟩ := d
  refine ⟨φ * u ^ c, Nat.mul_pos aux_sym_7933 c0, mul_ne_zero aux_sym_5027 (pow_ne_zero _ u0), AuxNs758.aux_sym_1573 aux_sym_9835 φ c fun O o => ?_, fun j aux_sym_3336 => ?_⟩
  · rw [inv_pow, mul_inv_le_iff₀ (pow_pos (aux_lt_lem_574 z O) c), mul_comm, le_mul_inv_iff₀ (aux_lt_lem_574 x O)]
    exact hφ O o
  · rw [mul_assoc]
    refine (v _ (Nat.mul_pos c0 aux_sym_3336)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ e
theorem aux_sym_572 {n s : ℕ} {z : Fin (n + 1) → K} (aux_sym_1793 : n ≤ s) (tb : IsTranscendenceBasis k (z ∘ Fin.succ)) (top : adjoin k (range z) = ⊤) {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0)
    (Ps : P.totalDegree ≤ s) (aux_sym_5771 : aeval z P = 0) : AuxNs2186.W.aux_sym_9090 k s (z ∘ Fin.succ) (z 0) ∅ := by
  have t : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤ := (congrArg (adjoin k) (Fin.range_fin_succ z).symm).trans top
  obtain ⟨f, φ, aux_sym_5027, h⟩ := hyp tb.1 t P0 Ps aux_sym_5771
  refine ⟨aux_sym_1793, tb, t, f, Nat.zero_le _, Finset.notMem_empty _, fun τ m => ⟨φ, aux_sym_5027, fun O o => ?_⟩⟩
  obtain rfl : τ = z 0 := (Finset.mem_insert.1 m).resolve_right (Finset.notMem_empty _)
  obtain ⟨a, b⟩ := h O _ fun q e => AuxNs758.aux_lem_102 o (z ∘ Fin.succ) e
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := aux_ne_zero_lem_662 ![z 0] O
  · rwa [← e, map_one, mul_one]
  · rwa [← e, Matrix.cons_val_fin_one]
theorem aux_sym_6499 (aux_sym_10414 : finsetCardProdDef) [CharZero k] {n B : ℕ} (z : Fin (n + 1) → K) (Ξ : Finset K) (h : ∀ ξ ∈ Ξ, aux_sym_9049 k (z ∘ Fin.succ) B ![ξ]) : ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → K),
    card ι = n + 2 + Ξ.card ∧ 1 ∈ range ξ ∧ range z ⊆ range ξ ∧ (Ξ : Set K) ⊆ range ξ ∧ aux_sym_9049 k z (card ι * (B + 1)) ξ := by
  refine ⟨Option (Fin (n + 1)) ⊕ Ξ, inferInstance, Sum.elim (·.elim 1 z) Subtype.val, by simp, ⟨.inl none, rfl⟩, range_subset_iff.2 fun i => ⟨.inl (some i), rfl⟩,
    fun a m => ⟨.inr ⟨a, m⟩, rfl⟩, ((aux_sym_10414 k K _ _ z _ (B + 1) 0).2.2.1 fun i => ?_).1⟩
  have o : ∀ a ∈ insert 1 (range z), aux_sym_9049 k z (B + 1) ![a] := fun a m =>
    ((aux_sym_10414 k K _ _ z ![a] 1 (B + 1)).2.1 ((aux_sym_10414 k K _ _ z ![a] 0 0).1 (range_subset_iff.2 fun i => by rwa [Matrix.cons_val_fin_one]))).1 (Nat.le_add_left 1 B)
  rcases i with (_ | i) | ⟨a, m⟩
  · exact o _ (.inl rfl)
  · exact o _ (.inr ⟨i, rfl⟩)
  · exact ((aux_sym_10414 k K _ _ z ![a] (1 * B) (B + 1)).2.1 (((aux_sym_10414 k K _ _ z (z ∘ Fin.succ) 1 B).2.1 ((aux_sym_10414 k K _ _ z _ 0 0).1
      ((range_comp_subset_range _ z).trans (subset_insert _ _)))).2.2 _ _ (h a m))).1 (by omega)
end
theorem aux_sym_5757 (aux_sym_10414 : AuxNs2186.W.finsetCardProdDef) (aux_sym_1979 : AuxNs2186.W.auxDef_1839) (aux_sym_4265 : AuxNs2186.W.cardDef_58) (aux_sym_4356 : AuxNs2186.W.cardDef_10) (core : AuxNs2186.W.auxDef_11668) : AuxNs2186.W.complexDef_42 := by
  obtain ⟨a, aux_sym_10261, ha⟩ := aux_sym_1979
  obtain ⟨R, h_step_33566, hR⟩ := aux_sym_4265
  obtain ⟨W, aux_sym_2422, hW⟩ := aux_sym_4356
  obtain ⟨B, aux_sym_5718, hB⟩ := core
  refine ⟨_, fun _ => le_rfl, ?_⟩
  rintro s K _ _ - n aux_sym_1793 z D l u n0 aux_sym_4243 top ⟨P, P0, Ps, aux_sym_5771⟩ v aux_sym_8261
  obtain ⟨c₁, s₁, s₂, s₃, s₄, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, fin⟩ := aux_sym_10951 aux_sym_10261 h_step_33566 aux_sym_2422 aux_sym_5718 s
  obtain ⟨Ξ, h_step_36382, h_step_29214, aux_sym_3836⟩ := ha s n ℂ K _ _ _ (aux_sym_572 aux_sym_1793 aux_sym_4243.tb top P0 Ps aux_sym_5771)
  obtain ⟨ι, _, ξ, h_step_16895, aux_sym_9003, h_step_4681, h_step_8746, d1⟩ := aux_sym_6499 aux_sym_10414 z Ξ h_step_29214
  have c0 : 0 < c₁ := e1 ▸ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have cn : card (Fin n) ≤ s := (Fintype.card_fin n).trans_le aux_sym_1793
  replace d1 : aux_sym_9049 ℂ z c₁ ξ := ((aux_sym_10414 ℂ K _ _ z ξ _ c₁).2.1 d1).1 (e1 ▸ Nat.mul_le_mul_right _ (by omega))
  have aux_sym_5862 : ∀ {T : Set K}, range z ⊆ T → adjoin ℂ T = ⊤ := fun h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ h))
  obtain ⟨u₁, v₁⟩ := aux_sym_2231 v d1 c0 (Nat.le.intro e2)
  obtain ⟨M, aux_sym_4702, x, h_step_48968, d2, tm⟩ := hW s₂ ℂ K aux_sym_4243.fg _ _ D aux_sym_4243 ι ξ (aux_sym_5862 h_step_4681) (by omega) aux_sym_9003
    (AuxNs758.rel (hR s₁ ℂ K aux_sym_4243.fg _ _ D aux_sym_4243 ι ξ (aux_sym_5862 h_step_4681) (by omega) _ _ v₁) (by omega) subset_rfl le_rfl) fun O o => by
      obtain ⟨A, β, h, p, q, r⟩ := aux_sym_3836 O o
      rw [Finset.coe_empty] at r
      exact ⟨A, β, h, p.trans h_step_8746, q, r⟩
  have d3 : aux_sym_9049 ℂ z (c₁ * (W s₂ + 1)) x := ((aux_sym_10414 ℂ K _ _ z ξ c₁ _).2.1 d1).2.2 _ x (((aux_sym_10414 ℂ K _ _ ξ x _ _).2.1 d2).1 (Nat.le_succ _))
  have aux_sym_10146 : 0 < c₁ * (W s₂ + 1) := Nat.mul_pos c0 (Nat.succ_pos _)
  generalize c₁ * (W s₂ + 1) = c₃ at d3 aux_sym_10146 aux_sym_755
  obtain ⟨u₃, v₃⟩ := aux_sym_2231 v d3 aux_sym_10146 (Nat.le.intro aux_sym_755)
  obtain ⟨u₄, h_step_5194⟩ := aux_sym_2231 (s' := s₄) v d3 aux_sym_10146 (by omega)
  refine (Nat.le_mul_of_pos_right l aux_sym_10146).trans (le_trans (hB s₄ ℂ K aux_sym_4243.fg _ _ D aux_sym_4243 inferInstance aux_decl_679 ⟨⟨0, n0⟩⟩ M (by omega) x _ u₄ (h_step_48968 aux_sym_9003) (aux_sym_5862 (h_step_4681.trans h_step_48968)) tm
    (AuxNs758.rel (hR s₃ ℂ K aux_sym_4243.fg _ _ D aux_sym_4243 _ x (aux_sym_5862 (h_step_4681.trans h_step_48968)) (by omega) _ _ v₃) (by omega) subset_rfl le_rfl) h_step_5194 fun m m0 => ?_) fin)
  obtain ⟨g, aux_sym_6713, hg⟩ := aux_sym_8261 trivial m m0
  exact ⟨g, aux_sym_6713, fun O o => (hg O o).mono ((pow_le_pow_left' (aux_lem_31587 (h_step_4681.trans h_step_48968)) _).trans (pow_le_pow_right' (aux_le_lem_338 x O) (by omega)))⟩
end AuxNs2186.AuxNs776.W
