module

public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

variable {Γ Δ : Type}

theorem aux_lem_17624 [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') :
    ∃ g : auxDef_4947, aux_decl_574 g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem aux_eq_lem_9995 [Fintype Γ] {E E' : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : AuxNs2909 E) (h' : AuxNs2909 E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : auxDef_4947, aux_decl_574 g E = E' ∧ aux_decl_574 g Z = Z :=
  aux_sym_1069.aux_lem_2523 (i.1.aux_sym_352 i.2.1) (i'.1.aux_sym_352 i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem aux_eq_lem_15845 {g : auxDef_4947} {Z : aux_sym_1797 → Γ} {E : aux_sym_1797 → Δ} (h : auxDef_10189 E Z) (hg : aux_decl_574 g Z = Z) :
    aux_decl_574 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  aux_sym_1069.of_finset_lem_354 I

theorem finset_exists_lem_20 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset aux_sym_247) :
    ∃ (E : aux_sym_1797 → Γ) (J : Finset aux_sym_247), Disjoint I J ∧ AuxNs2909 E ∧ DependsOn E (J : Set aux_sym_247) :=
  let ⟨E, J, hd, hE, aux_sym_5952⟩ := aux_lem_31689 Γ I
  ⟨E, J, hd, hE, aux_sym_1069.aux_sym_10659 aux_sym_5952⟩

theorem aux_lem_412 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (hi : Indep E Z) :
    ∃ (aux_sym_9454 : ℕ → aux_sym_1797 → Γ) (g : ℕ → auxDef_4947), aux_sym_9454 0 = E ∧ AuxStruct139 Z aux_sym_9454 g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF aux_sym_5952 using finset_exists_lem_20 Γ
  let U : ℕ → Finset aux_sym_247 := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let aux_sym_9454 : ℕ → aux_sym_1797 → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, AuxNs2909 (aux_sym_9454 i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (aux_sym_9454 i) (aux_sym_352 Z fun ω (l : Fin i) => aux_sym_9454 l ω) := fun i => by
    cases i with
    | zero => exact hi.mono (fun _ _ e => e) fun _ _ e => Prod.ext e (funext fun l => l.elim0)
    | succ k =>
      have hU : A ∪ B ⊆ U k := mono (Nat.zero_le k)
      refine of_finset_lem_76 (aux_sym_5952 (U k)) (fun x y hxy => Prod.ext ?_ (funext fun l => ?_))
        (hd _).symm
      · exact hA fun n hn => hxy n (hU (Finset.mem_union_left _ hn))
      · obtain ⟨_ | m, hm⟩ := l
        · exact hB fun n hn => hxy n (hU (Finset.mem_union_right _ hn))
        · exact aux_sym_5952 (U m) fun n hn =>
            hxy n (mono (show m + 1 ≤ k by omega) (Finset.mem_union_right _ hn))
  choose g hg using fun i =>
    aux_eq_lem_9995 hE (hu i) hi ((ind i).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e)
  exact ⟨aux_sym_9454, g, rfl, fun i => (hg i).2, fun i => (hg i).1, ind⟩

private theorem aux_lem_19588 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ}
    (f : Δ → Γ) (h : AuxNs2909 (aux_sym_352 E X)) : AuxNs2909 fun ω => E ω + f (X ω) :=
  aux_sym_1069.aux_sym_9113 (E' := X) (aux_sym_1069.aux_lem_17925 h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : AuxStruct53 K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem of_dist_lem_5 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : aux_sym_1797 → Γ}
    (h : AuxNs2909 (aux_sym_352 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : distDef_23 δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := aux_sym_1069.aux_lem_2523 h.1 hF.1 fun c => by rw [h.2, hF.2]
  have aux_sym_4847 : aux_decl_574 g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← aux_sym_4847, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (aux_lem_19588 id h),
    ← hx g _ (aux_sym_1069.aux_sym_9113 h), ← hy g _ (aux_sym_1069.aux_sym_10511 h), ← aux_sym_5795,
    ← aux_sym_5795, _root_.dist_smul]
  exact hd

theorem of_dist_lem_8 [Fintype Δ] {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : aux_sym_1797 → Δ)
    (hX' : AuxNs2909 X') : AuxNs1023 δ x X' f (y X') := by
  intro F hF hi
  have hp : AuxNs2909 (aux_sym_352 F X') := ⟨hF.1.aux_sym_352 hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := aux_sym_1069.aux_lem_2523 h.1 hp.1 fun c => by rw [h.2, hp.2]
  have aux_sym_4847 : aux_decl_574 g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← aux_sym_4847, ← e1, ← e2, ← hx g _ (aux_lem_19588 f h), ← hx g _ (aux_sym_1069.aux_sym_9113 h),
    ← hy g _ (aux_sym_1069.aux_sym_10511 h), ← aux_sym_5795, ← aux_sym_5795, _root_.dist_smul]
  exact hd

theorem dist_le_lem_225 {g : auxDef_4947} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 Z (aux_decl_574 g Z)) (h' : auxDef_10189 (aux_decl_574 g Z) Z)
    (v : W.M.F) : dist (g • aux_decl_921 Z v) (aux_decl_921 Z v) ≤ dist (g • v) v := by
  rw [aux_eq_lem_10587, aux_eq_lem_9214 h' h]
  simpa [aux_decl_921] using (AuxNs355.aux_lem_19695 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2)).dist_le_mul (g • v) v

theorem aux_lem_12094 (Z : aux_sym_1797 → Δ) (v : W.M.F) : aux_sym_34 Z (aux_decl_921 Z v) :=
  AuxNs355.aux_sym_5184 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) v

theorem aux_eq_lem_10327 {Z : aux_sym_1797 → Δ} {v : W.M.F} (h : aux_sym_34 Z v) : aux_decl_921 Z v = v :=
  AuxNs355.aux_eq_lem_16652 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) h

theorem aux_sym_459 {Z : aux_sym_1797 → Δ} {x y : W.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : aux_sym_34 Z (x ⊞₂ y) :=
  fun g hg => by rw [aux_sym_5795, hx g hg, hy g hg]

theorem of_nnreal_lem_478 {Z : aux_sym_1797 → Δ} {x : W.M.F} (hx : aux_sym_34 Z x) (c : ℝ≥0) : aux_sym_34 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end aux_sym_4249.aux_sym_1256.AuxNs4126
