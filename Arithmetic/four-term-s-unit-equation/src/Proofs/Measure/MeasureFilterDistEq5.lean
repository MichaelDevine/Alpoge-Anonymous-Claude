module

public import Proofs.Measure.MeasureFilterDist10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

variable {Γ Δ : Type}

theorem aux_lem_17624 [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') : ∃ g : auxDef_4947, aux_decl_574 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem aux_eq_lem_9995 [Fintype Γ] {E E' : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : AuxNs2909 E) (h' : AuxNs2909 E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : auxDef_4947, aux_decl_574 g E = E' ∧ aux_decl_574 g Z = Z := by
  have law : AuxNs2429 (aux_sym_352 E Z) (aux_sym_352 E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.aux_sym_352 i.2.1) (h'.1.aux_sym_352 i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem aux_eq_lem_15845 {g : auxDef_4947} {Z : aux_sym_1797 → Γ} {E : aux_sym_1797 → Δ} (h : auxDef_10189 E Z) (hg : aux_decl_574 g Z = Z) : aux_decl_574 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  fun _ _ h => funext fun n => h n n.2

theorem finset_exists_lem_20 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset aux_sym_247) :
    ∃ (E : aux_sym_1797 → Γ) (J : Finset aux_sym_247), Disjoint I J ∧ AuxNs2909 E ∧ DependsOn E (J : Set aux_sym_247) := by
  obtain ⟨E, J, hd, hE, hB⟩ := aux_lem_31689 Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (aux_sym_9859 J) := hB.trans (aux_eq_lem_11065 1 (aux_sym_9859 J)).symm
  have : Setoid.ker E ω ω' := ker ▸ of_finset_lem_354 J h
  exact this

theorem aux_lem_412 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (hi : Indep E Z) :
    ∃ (aux_sym_9454 : ℕ → aux_sym_1797 → Γ) (g : ℕ → auxDef_4947), aux_sym_9454 0 = E ∧ AuxStruct139 Z aux_sym_9454 g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.aux_sym_352 hi.2.1
  obtain ⟨f, hf, aux_sym_9193⟩ := exists_seq_of_forall_finset_exists
    (fun x : (aux_sym_1797 → Γ) × Finset aux_sym_247 => AuxNs2909 x.1 ∧ DependsOn x.1 (x.2 : Set aux_sym_247) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, h_step_42058, dep⟩ := finset_exists_lem_20 Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨h_step_42058, dep, hd.1⟩, hd.2⟩
  let aux_sym_9454 : ℕ → aux_sym_1797 → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have aux_sym_4795 : ∀ l, AuxNs2909 (aux_sym_9454 l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (aux_sym_9454 i) (aux_sym_352 Z fun ω (l : Fin i) => aux_sym_9454 l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine of_finset_lem_76 (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (aux_sym_9193 l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => aux_eq_lem_9995 hE (aux_sym_4795 l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨aux_sym_9454, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : AuxStruct53 K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem of_dist_lem_5 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : distDef_23 δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := aux_lem_17624 h hF
  obtain rfl : aux_decl_574 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : aux_decl_574 g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, h_step_42058, hi⟩ := aux_sym_3104.1 h
  have sum : AuxNs2909 fun ω => E ω + E' ω := (hi.aux_sym_4519 hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, aux_sym_5795, aux_sym_5795, hx g _ sum, hx g _ hE, hy g _ h_step_42058] at hd
  exact hd

theorem of_dist_lem_8 [Fintype Δ] {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : aux_sym_1797 → Δ) (hX' : AuxNs2909 X') :
    AuxNs1023 δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := aux_lem_17624 h (aux_sym_3104.2 ⟨hF, hX', hi'⟩)
  obtain rfl : aux_decl_574 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : aux_decl_574 g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := aux_sym_3104.1 h
  have sum : AuxNs2909 fun ω => E ω + f (X ω) := (hi.aux_sym_4519 hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, aux_sym_5795, aux_sym_5795, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem dist_le_lem_225 {g : auxDef_4947} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 Z (aux_decl_574 g Z)) (h' : auxDef_10189 (aux_decl_574 g Z) Z) (v : W.M.F) :
    dist (g • aux_decl_921 Z v) (aux_decl_921 Z v) ≤ dist (g • v) v := by
  rw [aux_eq_lem_10587, ← aux_eq_lem_9214 h h']
  simpa [aux_decl_921] using (AuxNs355.aux_lem_19695 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2)).dist_le_mul (g • v) v

theorem aux_lem_12094 (Z : aux_sym_1797 → Δ) (v : W.M.F) : aux_sym_34 Z (aux_decl_921 Z v) := (dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 v).1

theorem aux_eq_lem_10327 {Z : aux_sym_1797 → Δ} {v : W.M.F} (h : aux_sym_34 Z v) : aux_decl_921 Z v = v :=
  AuxNs355.aux_eq_lem_16652 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) h

theorem aux_sym_459 {Z : aux_sym_1797 → Δ} {x y : W.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : aux_sym_34 Z (x ⊞₂ y) :=
  (aux_lem_5172 Z).1.box x hx y hy

theorem of_nnreal_lem_478 {Z : aux_sym_1797 → Δ} {x : W.M.F} (hx : aux_sym_34 Z x) (c : ℝ≥0) : aux_sym_34 Z (c • x) := (aux_lem_5172 Z).1.smul c x hx

end aux_sym_4249.aux_sym_1256.AuxNs4126
