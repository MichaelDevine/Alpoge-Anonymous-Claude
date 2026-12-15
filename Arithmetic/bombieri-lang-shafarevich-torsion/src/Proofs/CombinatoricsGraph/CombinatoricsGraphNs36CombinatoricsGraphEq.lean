module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs36TensorLiouville128

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlaneR2)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem combinatorics_graph_eq_lem_3608 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem sum_eq_lem_132 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    coreArithmeticDef_2098 S q (fun _ a => Quotient.mk σ a.out) (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [coreArithmeticDef_2098, tensorLiouvilleDef_128]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine core_arithmetic_eq_lem_6280 ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, combinatorics_graph_eq_lem_3608 (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, combinatorics_graph_eq_lem_3608 (h o ho)]

omit [Fintype P] in
theorem combinatorics_graph_eq_lem_658 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = convex_measure_eq_lem_7024 y S := by
  have := hS.coe_sort
  rw [G.convex_measure_eq_lem_3028, core_arithmetic_le_lem_4262]

private theorem combinatorics_graph_le_lem_2048 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ {q} σ) ≤ coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (insert q S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ := by
  classical
  have tell := G.log_card_le_lem_140 (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v core_arithmetic_eq_lem_15176 => by
      obtain ⟨x, hx⟩ := core_arithmetic_exists_lem_832 hz
      rw [hx u, hx v, combinatorics_graph_eq_lem_3608 (h u hu), combinatorics_graph_eq_lem_3608 (h v core_arithmetic_eq_lem_15176)]) q
  rw [combinatorics_graph_eq_lem_658 G y hS, combinatorics_graph_eq_lem_658 G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun p (a : Quotient (combinatorics_graph_le_lem_2692 κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (sum_eq_lem_132 w hS h q _).trans (sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280 (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ combinatorics_graph_le_lem_2692 κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [core_arithmetic_eq_lem_13632 κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [core_arithmetic_eq_lem_1892 κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem combinatorics_graph_le_lem_1806 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ N σ) ≤ coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (N ∪ S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ := by
  induction N using Finset.induction_on with
  | empty => simp [core_arithmetic_eq_lem_7972]
  | insert q N _ ih =>
    have step := combinatorics_graph_le_lem_2048 G w y (κ := combinatorics_graph_le_lem_2692 κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [combinatorics_graph_le_lem_2692, hN]) fun hu => (core_arithmetic_le_lem_6464 ..).trans (h u hu)) q
    rw [core_arithmetic_eq_lem_18508, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def CombinatoricsGraphNs352 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def CombinatoricsGraphNs28 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem combinatorics_graph_eq_lem_1028 : CombinatoricsGraphNs352 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem CombinatoricsGraphNs352.convex_measure_prop_lem_8 {s s' : Setoid Ω} (h : CombinatoricsGraphNs352 Γ s) (h' : CombinatoricsGraphNs352 Γ s') : CombinatoricsGraphNs352 Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem CombinatoricsGraphNs352.combinatorics_graph_le_lem_2692 (h : ∀ p, CombinatoricsGraphNs352 Γ (κ p)) (hσ : CombinatoricsGraphNs352 Γ σ) (N : Finset P) (p : P) : CombinatoricsGraphNs352 Γ (combinatorics_graph_le_lem_2692 κ N σ p) := by
  unfold CombinatoricsGraphNs36.combinatorics_graph_le_lem_2692
  split_ifs
  exacts [(h p).convex_measure_prop_lem_8 hσ, h p]

omit [Fintype Ω] in
theorem CombinatoricsGraphNs28.mono {s s' : Setoid Ω} (h : CombinatoricsGraphNs28 Γ s) (hs : s ≤ s') : CombinatoricsGraphNs28 Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def CombinatoricsGraphNs352.matrixLinearDef_30 {s : Setoid Ω} (h : CombinatoricsGraphNs352 Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def CombinatoricsGraphNs352.combinatoricsGraphDef_24 {s : Setoid Ω} (h : CombinatoricsGraphNs352 Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.matrixLinearDef_30
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem CombinatoricsGraphNs352.combinatorics_graph_eq_lem_4 {s : Setoid Ω} (h : CombinatoricsGraphNs352 Γ s) (g : Γ) (x : Ω) :
    h.combinatoricsGraphDef_24 g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem combinatorics_graph_le_lem_2034 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, CombinatoricsGraphNs352 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : CombinatoricsGraphNs352 Γ σ) (hσ' : CombinatoricsGraphNs28 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (insert q S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ ≤ coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ {q} σ) := by
  classical
  let := hσ.matrixLinearDef_30
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := combinatorics_graph_eq_lem_3722 G (I := Quotient σ) (fun p => (hκ p).combinatoricsGraphDef_24) (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p))
    (core_arithmetic_ne_zero_lem_68 h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [core_arithmetic_le_lem_4262, core_arithmetic_le_lem_4262, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_sum_lem_32 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (core_arithmetic_le_lem_6464 κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : combinatorics_graph_le_lem_2692 κ {q} σ p ≤ σ := by simp [combinatorics_graph_le_lem_2692, hp]
      exact hle hx'
    · rw [sum_eq_lem_132 w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280 Iff.rfl
  · rw [tensorLiouvilleDef_128, tensorLiouvilleDef_128, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact core_arithmetic_eq_lem_6280 (forall_congr' fun p => by rw [← (hκ p).combinatorics_graph_eq_lem_4, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).combinatorics_graph_eq_lem_4, combinatorics_graph_eq_lem_3608 h, combinatorics_graph_eq_lem_3608 h]
    rfl

theorem combinatorics_graph_le_lem_1938 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, CombinatoricsGraphNs352 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : CombinatoricsGraphNs352 Γ σ) (hσ' : CombinatoricsGraphNs28 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (N ∪ S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ ≤ coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [core_arithmetic_eq_lem_7972]
  | insert q N _ ih =>
    have step := combinatorics_graph_le_lem_2034 G y (κ := combinatorics_graph_le_lem_2692 κ N σ) hw h0 (CombinatoricsGraphNs352.combinatorics_graph_le_lem_2692 hκ hσ N)
      (fun x x' hx => hsep x x' fun p => core_arithmetic_le_lem_6464 κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [combinatorics_graph_le_lem_2692, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((core_arithmetic_le_lem_6464 ..).trans h) q
    rw [core_arithmetic_eq_lem_18508, insert_union]
    linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
