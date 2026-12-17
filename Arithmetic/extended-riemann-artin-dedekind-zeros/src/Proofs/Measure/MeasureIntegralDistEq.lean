module

public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureDistNnrealEq8
public import Proofs.Measure.MeasureNnrealFinset3
public import Proofs.Measure.MeasureIntegralExpEq
public import Proofs.Finset.SubgroupFinsetIff
public import Proofs.Finset.FinsetExists5
public import Proofs.Metric.DistNnrealFinsetEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3096

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_eq_lem_137 (g : auxDef_4947) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [aux_sym_4249.AuxStruct53.aux_eq_lem_22, aux_sym_4249.AuxStruct53.aux_eq_lem_22]
  exact (w.A.toAuxStruct53.aux_lem_11934 g).dist_eq a b

theorem of_finset_lem_97 {Δ : Type} {g : auxDef_4947} {I I' : Finset aux_sym_247} (hg : AuxNs4454 g I I') {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) : DependsOn (aux_decl_574 g Z) (I' : Set aux_sym_247) := by
  obtain ⟨τ, hτ, -, h_step_5657, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply aux_sym_5944
  intro n hn
  rw [aux_sym_1069.aux_eq_lem_13566, aux_sym_1069.aux_eq_lem_13566]
  apply hω
  rw [← h_step_5657, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

theorem list_lem {σ : Type} (u : σ → w.A.M.F) {R : ℝ} (h : ∀ i, aux_sym_740 (u i) R) :
    ∀ l : List σ, aux_sym_740 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R)
  | [] => by simpa using (IsRat.aux_sym_256 w.aux_sym_8186).range
  | a :: l => by
    have := aux_sym_740.box (h a) (list_lem u h l)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    convert this using 1
    push_cast
    ring

theorem aux_lem_27331 {σ : Type} (u : σ → w.A.M.F) (h : ∀ i, (u i).aux_sym_181 = 0) :
    ∀ l : List σ, ((l.map u).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0
  | [] => by
    simp only [List.map_nil, List.foldr_nil]
    exact aux_sym_6440.aux_sym_8397
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons]
    rw [aux_sym_6440.aux_eq_lem_2289, h a, aux_lem_27331 u h l, add_zero]

theorem integral_dist_eq_zero_lem {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R D o : ℝ} {N : ℕ} {X : aux_sym_1797 → (Fin N → Γ)}
    (hX : AuxNs2909 X) {J : Fin N → Finset aux_sym_247} (aux_sym_5952 : Pairwise fun i j => Disjoint (J i) (J j))
    (h_step_23792 : ∀ i, DependsOn (fun ω => X ω i) (J i : Set aux_sym_247)) {u : Fin N → w.A.M.F}
    (hu : ∀ i, IsRat w.d (u i) R D)
    (hw : ∀ i a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F (J i)) Unit ((u i).step a))
    (hd : ∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) :
    aux_sym_740 (aux_sym_4518 Finset.univ u) (N * R) ∧ (aux_sym_4518 Finset.univ u).aux_sym_181 = 0 ∧
      dist (aux_sym_4518 Finset.univ u) ((AuxStruct302.aux_decl_151 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(aux_sym_4518 Finset.univ u).aux_decl_3 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).aux_decl_3 := by
  have hU := (aux_iff_lem_1763 (E := fun i ω => X ω i)).1 hX
  refine ⟨?_, aux_lem_27331 u (fun i => (hu i).mean) _, ?_,
    AuxNs6714.integral_exp_eq_lem_2 aux_sym_5952 (fun i => (hu i).fin) (fun i => (hu i).range) hw⟩
  · have := list_lem u (fun i => (hu i).range) (Finset.univ : Finset (Fin N)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hx : ∀ i, AuxNs6681 (J i) (u i) ∧ (u i).aux_sym_181 = 0 :=
      fun i => ⟨of_finset_lem_191 fun a => aux_sym_3844.aux_sym_7752 (hw i a), (hu i).mean⟩
    have hx' : ∀ i, AuxNs6681 (J i) (y.Y fun ω => X ω i) ∧ (y.Y fun ω => X ω i).aux_sym_181 = 0 := fun i =>
      ⟨aux_sym_34.aux_sym_7447 (fun g hg => y.fix _ (hU.1 i) g hg) (h_step_23792 i), y.mean _ (hU.1 i)⟩
    have hb := AuxNs6714.dist_finset_eq_lem_7 aux_sym_5952 hx hx'
    change dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => y.Y fun ω => X ω α) ≤ _
    have hsum : ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ N * o ^ 2 := by
      calc ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ ∑ _i : Fin N, o ^ 2 :=
            Finset.sum_le_sum fun i _ => by gcongr; exact hd i
        _ = N * o ^ 2 := by simp
    have hle : dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => y.Y fun ω => X ω α) ≤
        Real.sqrt N * |o| := by
      calc _ ≤ |dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => y.Y fun ω => X ω α)| := le_abs_self _
        _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
        _ = Real.sqrt N * |o| := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using hle
    · rwa [abs_of_nonneg (dist_nonneg.trans (hd ⟨0, hN⟩))] at hle

theorem aux_sym_5050 {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R D o : ℝ} (h : AuxNs243 y R D o) (N : ℕ)
    (X₀ : aux_sym_1797 → (Fin N → Γ)) (h_step_36059 : AuxNs2909 X₀) :
    ∃ X : aux_sym_1797 → (Fin N → Γ), AuxNs2909 X ∧ ∃ u : Fin N → w.A.M.F,
      (∀ i, IsRat w.d (u i) R D) ∧ (∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) ∧
      (∀ i, aux_sym_2804 (u i) ≤ aux_sym_1607 y + o) ∧ aux_sym_740 (aux_sym_4518 Finset.univ u) (N * R) ∧
      (aux_sym_4518 Finset.univ u).aux_sym_181 = 0 ∧
      dist (aux_sym_4518 Finset.univ u) ((AuxStruct302.aux_decl_151 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(aux_sym_4518 Finset.univ u).aux_decl_3 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).aux_decl_3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hR, hm, hd, h_step_54409⟩ := integral_dist_eq_zero_lem (y := y) (R := R) (D := D) (o := o) h_step_36059
      (J := fun i => i.elim0) (by intro i; exact i.elim0) (fun i => i.elim0) (u := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨X₀, h_step_36059, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hR, hm, hd, h_step_54409⟩
  · have hU := (aux_iff_lem_1763 (E := fun i ω => X₀ ω i)).1 h_step_36059
    have hX₁ : AuxNs2909 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
    obtain ⟨u₀, h_step_22970, hd₀⟩ := h _ hX₁
    obtain ⟨I, hI⟩ := h_step_22970.fin.aux_lem_3492
    obtain ⟨I₂, hI₂⟩ := hX₁.1
    obtain ⟨σ, J, hσ, -, aux_sym_5952⟩ := AuxNs811.finset_exists_lem_5 (I ∪ I₂) ∅
    have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
    have aux_sym_5944 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) := fun ω ω' h' =>
      hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
    have h_step_23792 : ∀ i : Fin N, DependsOn (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set aux_sym_247) :=
      fun i => of_finset_lem_97 (hσ i) aux_sym_5944
    have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => aux_sym_5952 (Fin.val_injective.ne hij)
    have hX : AuxNs2909 fun ω (i : Fin N) => aux_decl_574 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
      (aux_iff_lem_1763 (E := fun (i : Fin N) => aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
        ⟨fun i => hX₁.aux_decl_574 (σ i), aux_sym_1069.of_finset_lem_367 h_step_23792 hJ'⟩
    have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
      rw [← y.eqv (σ i) _ hX₁, dist_eq_lem_137]
      exact hd₀
    obtain ⟨hR, hm, hd, h_step_54409⟩ := integral_dist_eq_zero_lem hX hJ' h_step_23792 (u := fun i => σ i • u₀)
      (fun i => IsRat.g w.aux_sym_8186 h_step_22970 (σ i)) (fun i => AuxNs6714.of_finset_lem_77 (hσ i) hw₀) hdist
    refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.aux_sym_8186 h_step_22970 (σ i), hdist, fun i => ?_, hR, hm, hd, h_step_54409⟩
    have h0 : aux_sym_2804 (σ i • u₀) = aux_sym_2804 u₀ := by
      have e := dist_eq_lem_137 (w := w) (σ i) u₀ 0
      rw [aux_sym_4249.aux_sym_1256.aux_sym_9332] at e
      simpa only [aux_sym_2804] using e
    rw [h0, AuxNs207.aux_eq_lem_14495 y _ hX₁]
    simp only [aux_sym_2804]
    linarith [dist_triangle u₀ (y.Y fun ω => X₀ ω ⟨0, hN⟩) 0]

end aux_sym_10207.AuxNs3096
