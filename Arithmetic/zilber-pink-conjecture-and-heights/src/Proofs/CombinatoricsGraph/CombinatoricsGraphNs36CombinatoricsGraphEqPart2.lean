module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs36TensorLiouville128Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → EuclideanPlaneR2) {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem combinatorics_graph_eq_lem_3608 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem sum_eq_lem_132 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    coreArithmeticDef_2098 S q (fun _ a => Quotient.mk σ a.out) (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [coreArithmeticDef_2098, tensorLiouvilleDef_128]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280 ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, combinatorics_graph_eq_lem_3608 (h o ho)]
  · refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
    rw [(hx u).1, combinatorics_graph_eq_lem_3608 (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem combinatorics_graph_eq_lem_658 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = convex_measure_eq_lem_7024 y S := by
  haveI := hS.to_subtype
  exact (G.convex_measure_eq_lem_3028 _).trans (core_arithmetic_le_lem_4262 y S)

omit [Fintype Ω] [Fintype P] in
private theorem combinatorics_graph_le_lem_1466 {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    combinatorics_graph_le_lem_2692 κ N σ u ≤ σ := by
  by_cases hN : u ∈ N
  · rw [core_arithmetic_eq_lem_13632 κ σ hN]; exact inf_le_right
  · rw [core_arithmetic_eq_lem_1892 κ σ hN]; exact h hN

private theorem combinatorics_graph_le_lem_2048 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ {q} σ) ≤ coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (insert q S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ := by
  classical
  have key := LogPlacedTensorCost.log_card_le_lem_140 G.toLogPlacedTensorCost (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p)) y S hS
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun x hx u hu v core_arithmetic_eq_lem_15176 => by
      obtain ⟨x₀, hx₀⟩ := core_arithmetic_exists_lem_832 hx
      simp only [hx₀, combinatorics_graph_eq_lem_3608 (h u hu), combinatorics_graph_eq_lem_3608 (h v core_arithmetic_eq_lem_15176)]) q
  rw [combinatorics_graph_eq_lem_658 G y (insert_nonempty q S), combinatorics_graph_eq_lem_658 G y hS, Fintype.card_eq_nat_card] at key
  refine (G.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun p a => (Quotient.mk (κ p) a.out, Quotient.mk σ a.out))
    fun z => ?_) y).trans key
  refine Eq.trans ?_ (sum_eq_lem_132 w hS h q _).symm
  refine sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280 (forall_congr' fun p => ?_)
  rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
  generalize (z p).out = a
  by_cases hp : p = q
  · subst hp
    rw [core_arithmetic_eq_lem_13632 κ σ (mem_singleton_self p)]
    exact Setoid.inf_iff_and.trans (by simp)
  · rw [core_arithmetic_eq_lem_1892 κ σ (by simpa using hp)]
    exact (and_iff_left fun hq => (hp hq).elim).symm

theorem combinatorics_graph_le_lem_1806 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ N σ) ≤ coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (N ∪ S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ := by
  induction N using Finset.induction_on with
  | empty => simp [core_arithmetic_eq_lem_7972]
  | insert q N hq ih =>
    have step := combinatorics_graph_le_lem_2048 G w y (κ := combinatorics_graph_le_lem_2692 κ N σ) (hS.mono subset_union_right)
      (fun u hu => combinatorics_graph_le_lem_1466 fun hN => h u ((mem_union.1 hu).resolve_left hN)) q
    rw [← core_arithmetic_eq_lem_18508, ← insert_union] at step
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def CombinatoricsGraphNs352 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def CombinatoricsGraphNs28 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem combinatorics_graph_eq_lem_1028 : CombinatoricsGraphNs352 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem CombinatoricsGraphNs352.combinatorics_graph_le_lem_2692 (h : ∀ p, CombinatoricsGraphNs352 Γ (κ p)) (hσ : CombinatoricsGraphNs352 Γ σ) (N : Finset P) (p : P) :
    CombinatoricsGraphNs352 Γ (combinatorics_graph_le_lem_2692 κ N σ p) := by
  unfold CombinatoricsGraphNs36.combinatorics_graph_le_lem_2692
  split_ifs
  · exact fun g x x' hx => Setoid.inf_iff_and.2
      ⟨h p g x x' (Setoid.inf_iff_and.1 hx).1, hσ g x x' (Setoid.inf_iff_and.1 hx).2⟩
  · exact h p

omit [Fintype Ω] in
theorem CombinatoricsGraphNs28.mono {s s' : Setoid Ω} (h : CombinatoricsGraphNs28 Γ s) (hs : s ≤ s') : CombinatoricsGraphNs28 Γ s' :=
  fun x x' => let ⟨g, hg⟩ := h x x'; ⟨g, hs hg⟩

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

private theorem combinatorics_graph_le_lem_2034 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, CombinatoricsGraphNs352 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : CombinatoricsGraphNs352 Γ σ)
    (hσ' : CombinatoricsGraphNs28 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (q : P) :
    coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (insert q S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ ≤ coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ {q} σ) := by
  classical
  letI := hσ.matrixLinearDef_30
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
      let ⟨g, hg⟩ := hσ' x x'; ⟨g, Quotient.sound hg⟩⟩
  have hg := combinatorics_graph_eq_lem_3722 G (fun p => (hκ p).combinatoricsGraphDef_24) (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p))
    (core_arithmetic_ne_zero_lem_68 h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g x => by
    unfold tensorLiouvilleDef_128
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x' _ => ?_
    simp only [MulAction.toPerm_apply, hw, ← CombinatoricsGraphNs352.combinatorics_graph_eq_lem_4 (hκ _), EmbeddingLike.apply_eq_iff_eq]
    exact core_arithmetic_eq_lem_6280 Iff.rfl) S (fun v core_arithmetic_eq_lem_15176 x a => by
    rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
      Quotient.sound (Setoid.eq_top_iff.1 (hS v core_arithmetic_eq_lem_15176) b c))]) hu
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
      (combinatorics_graph_eq_lem_3608 h (g • b)).trans (congrArg (g • ·) (combinatorics_graph_eq_lem_3608 h b)).symm) y q
  rw [core_arithmetic_le_lem_4262, core_arithmetic_le_lem_4262, Fintype.card_eq_nat_card] at hg
  refine hg.trans (G.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_sum_lem_32 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
    z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' e hz => ?_)
    fun z => (sum_eq_lem_132 w (singleton_nonempty u)
      (fun v core_arithmetic_eq_lem_15176 => by rw [mem_singleton.1 core_arithmetic_eq_lem_15176]; exact h) q z).trans
        (sum_congr rfl fun _ _ => core_arithmetic_eq_lem_6280 Iff.rfl)) y)
  have hl := Quotient.exact e
  refine ⟨hz.1.trans (Quotient.sound (core_arithmetic_le_lem_6464 κ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
  rw [core_arithmetic_eq_lem_13632 κ σ (mem_singleton.2 hp)] at hl
  exact Quotient.sound (Setoid.inf_iff_and.1 hl).2

theorem combinatorics_graph_le_lem_1938 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, CombinatoricsGraphNs352 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : CombinatoricsGraphNs352 Γ σ)
    (hσ' : CombinatoricsGraphNs28 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    coreArithmeticDef_842 G w y κ + (convex_measure_eq_lem_7024 y (N ∪ S) - convex_measure_eq_lem_7024 y S) * core_arithmetic_prop_lem_58 σ ≤ coreArithmeticDef_842 G w y (combinatorics_graph_le_lem_2692 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [core_arithmetic_eq_lem_7972]
  | insert q N hq ih =>
    have step := combinatorics_graph_le_lem_2034 G y hw h0 (CombinatoricsGraphNs352.combinatorics_graph_le_lem_2692 hκ hσ N) (fun x x' hx =>
      hsep x x' fun p => core_arithmetic_le_lem_6464 κ N σ p (hx p)) hσ hσ' (S := N ∪ S) (fun p hp => by
        rw [mem_union, not_or] at hp; rw [core_arithmetic_eq_lem_1892 κ σ hp.1, hS p hp.2])
      (mem_union_right N hu) (combinatorics_graph_le_lem_1466 fun _ => h) q
    rw [← core_arithmetic_eq_lem_18508, ← insert_union] at step
    linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
