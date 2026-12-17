module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Metric.DistNnrealLe17
public import Proofs.Topology.PrimeFilterDistEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem list_eq_of_finset_lem_4 {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} {Γ : ι → Type}
    {Z : ∀ j, aux_sym_1797 → Γ j} {I : ι → Finset aux_sym_247} (h_step_32633 : ∀ j, DependsOn (Z j) (I j : Set aux_sym_247))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    aux_sym_9505 W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => aux_sym_9505 W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← aux_eq_zero_lem_579 (W := W) ()]
    exact aux_eq_lem_12077 (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set aux_sym_247) := by
      intro x y hxy
      funext j
      exact h_step_32633 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (aux_sym_9780 (W := W) (of_finset_lem_76 (h_step_32633 a) hdl hdis)).1]
    apply aux_eq_lem_12077
    · intro ω ω' e
      simp only [aux_sym_352, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem aux_lem_15055 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

private theorem dist_of_nnreal_lem (w : AuxNs1686 L) (p : aux_sym_360 L) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392)
    (t : ℝ≥0) : dist ((w.aux_sym_195 p).aux_sym_344 (t • w.W.F x)) ((w.aux_sym_195 p).aux_sym_344 (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.aux_sym_195 p).dist_nnreal_eq_zero_lem (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.aux_sym_195 p).dist_nnreal_eq_zero_lem (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have h_step_12154 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.aux_sym_226 t).AuxNs392 := ⟨K, hK.aux_sym_226 h_step_12154⟩
    have hxs' : (x'.aux_sym_226 t).AuxNs392 := ⟨K', hK'.aux_sym_226 h_step_12154⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have h_step_56158 := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← h_step_56158, w.toAuxStruct6.dist_eq_lem_26 p hxs hxs', aux_eq_lem_12444 (w.W.aux_eq_zero_lem_665 hxs).1,
      aux_eq_lem_12444 (w.W.aux_eq_zero_lem_665 hxs').1, hsx, h_step_56158, aux_sym_10020.dist_eq_of_nnreal_lem]

private theorem sum_le_of_finset_list_lem (w : AuxNs1686 L) (p : aux_sym_360 L) {n : (w.aux_sym_195 p).T.toAuxStruct262.X}
    (hn : (w.aux_sym_195 p).aux_sym_10069 n = 0) {N : ℕ} {Γ : Type} {Z : Fin N → aux_sym_1797 → Γ} {I : Fin N → Finset aux_sym_247}
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (h_step_32633 : ∀ j, DependsOn (Z j) (I j : Set aux_sym_247))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j => (w.aux_sym_195 p).b (aux_sym_9505 w.W (Z j)) n).sum ≤
      (w.aux_sym_195 p).b ((l.map fun j => aux_sym_9505 w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [aux_sym_9762.aux_sym_4556]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht : aux_sym_9505 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) =
        (l.map fun j => aux_sym_9505 w.W (Z j)).foldr (· ⊞₂ ·) 0 := list_eq_of_finset_lem_4 w.W h_step_32633 hd l hl'.2
    have h_step_20551 : Loc (Z a) := ⟨I a, h_step_32633 a⟩
    have h_step_2181 : Loc (fun ω (j : {j // j ∈ l}) => Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => h_step_32633 j.1 fun i hi => hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := le_of_dist_nnreal_lem_14 (w.aux_sym_195 p) (w.W.aux_eq_zero_lem_665 (aux_lem_15041 h_step_20551)).1 (w.W.aux_eq_zero_lem_665 (aux_lem_15041 h_step_2181)).1
      (dist_of_nnreal_lem w p (aux_lem_15041 h_step_20551) (aux_lem_15041 h_step_2181)) hn
    have hb' : (w.aux_sym_195 p).b (aux_sym_9505 w.W (Z a)) n + (w.aux_sym_195 p).b (aux_sym_9505 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n ≤
        (w.aux_sym_195 p).b (aux_sym_9505 w.W (Z a) ⊞₂ aux_sym_9505 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n := hb
    have h_step_38333 := ih hl'.2
    rw [← ht] at h_step_38333
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

theorem dist_log_le_of_card_lem (w : AuxNs1686 L) (p : aux_sym_360 L) (n : (w.aux_sym_195 p).T.toAuxStruct262.X) (hn : (w.aux_sym_195 p).aux_sym_10069 n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → aux_sym_1797 → Γ) (hY : AuxNs2909 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.aux_sym_195 p).b (aux_sym_9505 w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n AuxNs423.o +
      10 ^ 6 * w.aux_sym_9065 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_step_7917, h_step_23585⟩ := aux_iff_lem_1763.mp hY
  have h_step_46249 : ∀ j, Loc (Y j) := fun j => (h_step_7917 j).1
  have h_step_44441 : Loc (fun ω j => Y j ω) := aux_lem_15055 h_step_46249
  have h_step_42719 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have aux_sym_903 : aux_sym_4518 (Finset.univ : Finset (Fin N)) (fun j => aux_sym_9505 w.W (Y j)) = aux_sym_9505 w.W (fun ω j => Y j ω) := by
    rw [← aux_eq_lem_4154 w.W h_step_23585 h_step_46249]
    unfold aux_sym_4646
    simp
  obtain ⟨g, I, hd, h_step_32633⟩ := h_step_23585.aux_lem_24768
  set n' := (w.aux_sym_2198 p).aux_decl_812 g n
  have hn' : (w.aux_sym_195 p).aux_sym_10069 n' = 0 := by
    rw [← hn]
    exact (w.aux_sym_2198 p).aux_sym_10069 g n.pt.2
  have hlist := sum_le_of_finset_list_lem w p hn' hd h_step_32633 (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 g (Y j))) n' = (w.aux_sym_195 p).b (aux_sym_9505 w.W (Y j)) n := fun j => by
    rw [← aux_sym_7913 g (h_step_46249 j), AuxStruct53.aux_eq_lem_22]
    exact w.toAuxStruct6.aux_sym_1591 p g _ n
  have e2 : g • aux_sym_4518 Finset.univ (fun j => aux_sym_9505 w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j => aux_sym_9505 w.W (aux_decl_574 g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [eq_of_finset_lem_52]
    unfold aux_sym_4518
    congr 1
    apply List.map_congr_left
    intro j _
    exact aux_sym_7913 g (h_step_46249 j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, AuxStruct53.aux_eq_lem_22, w.toAuxStruct6.aux_sym_1591 p g _ n, aux_sym_903] at hlist
  have h0 : (aux_sym_9505 w.W (fun ω j => Y j ω)).aux_sym_181 = 0 := (w.W.aux_eq_zero_lem_665 (aux_lem_15041 h_step_44441)).1
  have hnb : aux_sym_2804 (aux_sym_9505 w.W (fun ω j => Y j ω)) ≤ √(N * T) := by
    have h2 := aux_eq_lem_12804 (W := w.W) hY.1
    rw [h_step_42719] at h2
    rw [← Real.sqrt_sq (aux_sym_6881 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n AuxNs423.o := dist_nonneg
  have hbv : (w.aux_sym_195 p).b (aux_sym_9505 w.W (fun ω j => Y j ω)) n ≤ √(N * T) * dist n AuxNs423.o := by
    calc (w.aux_sym_195 p).b (aux_sym_9505 w.W (fun ω j => Y j ω)) n ≤ |(w.aux_sym_195 p).b (aux_sym_9505 w.W (fun ω j => Y j ω)) n| :=
          le_abs_self _
      _ ≤ aux_sym_2804 (aux_sym_9505 w.W (fun ω j => Y j ω)).aux_sym_2728 * dist n AuxNs423.o := (w.aux_sym_195 p).dist_le_lem_175 _ n
      _ = aux_sym_2804 (aux_sym_9505 w.W (fun ω j => Y j ω)) * dist n AuxNs423.o := by rw [aux_eq_lem_12444 h0]
      _ ≤ √(N * T) * dist n AuxNs423.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.aux_sym_195 p).b (aux_sym_9505 w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := le_trans (by positivity) w.card_le_lem_138
  have h_step_46152 : 0 < ε ^ 2 := by positivity
  have aux_sym_5417 : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_step_46152]
    nlinarith
  have h_step_9086 : 0 ≤ 10 ^ 6 * w.aux_sym_9065 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) aux_sym_10160) (by positivity))
      (by linarith)) hε.le) aux_sym_5417
  have hε0 : 0 ≤ 10 * N * ε * dist n AuxNs423.o := by positivity
  have aux_sym_4200 : (√(N * T) + 10 * N * ε) * dist n AuxNs423.o = √(N * T) * dist n AuxNs423.o + 10 * N * ε * dist n AuxNs423.o := by
    ring
  linarith

end aux_sym_9833.Field.AuxNs305
