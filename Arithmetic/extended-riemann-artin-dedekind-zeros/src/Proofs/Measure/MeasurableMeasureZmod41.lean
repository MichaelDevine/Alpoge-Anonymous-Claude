module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurableMeasureZmod36
public import Proofs.Measure.MeasureZmodPrimeLe62
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Measure.MeasurableMeasureIntegrable107
public import Proofs.Measure.MeasureIntegrableIntegralLe67
public import Proofs.Measure.MeasureZmodPrimeLe68
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

def zmodDef_156 (L : NnrealStruct2 p n) (B : Set ℝ) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (s : AuxNs269) (u : ℕ → AuxNs269) :
    W.M.F :=
  zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s ⊞₂
    (aux_sym_4518 (finsetDef_406 L.a L.lo) fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) ⊞₂
    zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s

namespace aux_sym_8278

theorem sum_le_of_list_lem_4 (z : W.M.F) (l : List W.M.F) :
    (l.map (aux_sym_6129 z)).sum ≤ aux_sym_6129 z (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h := aux_lem_27896 z x (l.foldr (· ⊞₂ ·) 0)
    linarith

theorem sum_le_of_finset_lem_24 {σ : Type} (z : W.M.F) (s : Finset σ) (u : σ → W.M.F) :
    ∑ i ∈ s, aux_sym_6129 z (u i) ≤ aux_sym_6129 z (aux_sym_4518 s u) := by
  have h := sum_le_of_list_lem_4 z (s.toList.map u)
  rw [List.map_map, Finset.sum_map_toList] at h
  exact h

theorem eq_zero_of_list_lem_13 {G : Set W.M.F} (l : List W.M.F) (hl : ∀ x ∈ l, x ∈ G) :
    l.foldr (· ⊞₂ ·) 0 = 0 ∨ AuxInd G (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have hx : x ∈ G := hl x (by simp)
    right
    rcases ih (fun y hy => hl y (by simp [hy])) with h | h
    · simp only [List.foldr_cons]
      rw [h, aux_sym_4274]
      exact AuxInd.pt hx
    · exact AuxInd.box (AuxInd.pt hx) h

theorem aux_sym_5938 {σ : Type} {G : Set W.M.F} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ G) : aux_sym_4518 s u = 0 ∨ AuxInd G (aux_sym_4518 s u) := by
  refine eq_zero_of_list_lem_13 (s.toList.map u) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem aux_lem_22016 {I J : Set ℝ} (hIJ : I ⊆ J) {t : aux_decl_584 r} (ht : auxDef_826 I t) : auxDef_826 J t :=
  fun i j μ hμ => ht i j μ fun h => hμ (hIJ h)

theorem of_finset_lem_301 (a : ℝ) (B : Set ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) fun e => auxDef_12375 a B e := by
  intro e _ e' _ aux_sym_8036
  show Disjoint (auxDef_12375 a B e) (auxDef_12375 a B e')
  refine Set.disjoint_left.2 fun μ h1 h2 => ?_
  have h_step_48525 : |a - e * μ| < μ / 3 := h1.2
  have h2' : |a - e' * μ| < μ / 3 := h2.2
  have hμ : 0 < μ := by
    have := abs_nonneg (a - e * μ)
    linarith
  rcases abs_lt.1 h_step_48525 with ⟨h_step_55372, h1b⟩
  rcases abs_lt.1 h2' with ⟨h_step_30231, h2b⟩
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith

end aux_sym_8278

theorem zmod_dist_le_of_finset_lem (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {B : Set ℝ} (hB : measurableDef L B)
    (s : AuxNs269) :
    ∃ u : ℕ → AuxNs269, ∀ Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 Z →
      dist (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s)
        (zmodDef_156 S L B Z s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ^ 2 ≤ aux_decl_862 p r n := by
  classical
  have h_step_6216 := AuxNs4331.aux_lem_10648 (r := r) L
  have h_step_16490 := fun e => AuxNs4331.of_measurable_lem_25 (r := r) L hB.1 e
  have h_step_13241 := AuxNs4331.of_measurable_lem_18 (r := r) L hB.1
  have aux_sym_10268 : ∀ e : ℕ, ∃ v : AuxNs269, Odd e → ∀ Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 Z →
      aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z v) ^ 2 ≤
        aux_sym_6129 (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s) (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z v) := by
    intro e
    by_cases he : Odd e
    · have hfix : ∀ v ∈ N, aux_sym_34 (fun _ : aux_sym_1797 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ g _ => aux_sym_9332 g
      obtain ⟨v, aux_sym_6589⟩ := zmod_le_of_finset_card_lem S hW hn hp hrp L hN ℓ hℓ hB he s
      exact ⟨v, fun _ Z aux_sym_5944 => aux_sym_6589 Z hfix aux_sym_5944 (AuxNs325.aux_lem_29309 aux_sym_5944.1)⟩
    · exact ⟨s, fun h => absurd h he⟩
  choose u hu' using aux_sym_10268
  refine ⟨u, fun Z aux_sym_5944 => ?_⟩
  have hu : ∀ e : ℕ, Odd e → aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) ^ 2 ≤
      aux_sym_6129 (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s) (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) :=
    fun e he => hu' e he Z aux_sym_5944
  rw [zmodDef_156, AuxNs5099.aux_eq_zero_lem_2115 N (s.aux_sym_205 p), aux_sym_4274]
  have h_step_51623 : MeasurableSet (auxDef_1974 (L.a : ℝ)) := by
    unfold auxDef_1974
    exact measurableSet_le measurable_const measurable_id
  have h_step_16022 : ∀ e : ℕ, MeasurableSet (auxDef_12375 (L.a : ℝ) B e) := fun e =>
    (hB.1.diff h_step_51623).inter (measurableSet_lt
      ((by fun_prop : Continuous fun μ : ℝ => |(L.a : ℝ) - e * μ|).measurable)
      ((by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable))
  have h_step_2275 : MeasurableSet (iUnionDef_2 (L.a : ℝ) L.lo B) :=
    (h_step_51623.union (Finset.measurableSet_biUnion _ fun e _ => h_step_16022 e)).compl
  have h_step_1032 : auxDef_826 (auxDef_1974 (L.a : ℝ)) (nnrealIndicatorDef_4 r L.a L.b L.c) := by
    intro i j μ hμ
    simp [nnrealIndicatorDef_4, Set.indicator, hμ]
  have h_step_29446 : ∀ e, auxDef_826 (auxDef_12375 (L.a : ℝ) B e) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) := by
    intro e i j μ hμ
    simp [nnrealIndicatorDef_2, Set.indicator, hμ]
  have h_step_25166 : auxDef_826 (iUnionDef_2 (L.a : ℝ) L.lo B) (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) := by
    intro i j μ hμ
    simp [nnrealIndicatorDef_8, Set.indicator, hμ]
  have h_step_2969 : ∀ e, auxDef_12375 (L.a : ℝ) B e ⊆ (auxDef_1974 (L.a : ℝ))ᶜ := fun e μ hμ => hμ.1.2
  have h_step_16237 : auxDef_1974 (L.a : ℝ) ⊆ (iUnionDef_2 (L.a : ℝ) L.lo B)ᶜ := fun μ hμ hr => hr (Or.inl hμ)
  have h_step_33484 : ∀ e ∈ finsetDef_406 (L.a : ℝ) L.lo, auxDef_12375 (L.a : ℝ) B e ⊆ (iUnionDef_2 (L.a : ℝ) L.lo B)ᶜ :=
    fun e he μ hμ hr => hr (Or.inr (Set.mem_biUnion he hμ))
  have hsq : ∀ {t : aux_decl_584 r}, auxDef_3059 n t → ∀ v : AuxNs269, aux_sym_2804 (zmodDef_159 S n t Z v) ^ 2 = primeSumDef p n t t := by
    intro t ht v
    rw [← aux_sym_2604]
    exact aux_eq_lem_2989 S ht ht aux_sym_5944 v
  have hnorm := AuxNs4331.sum_le_of_zmod_finset_lem_6 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : aux_sym_1797 => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => aux_sym_9332 g) aux_sym_5944 (AuxNs325.aux_lem_29309 aux_sym_5944.1) hB s
  have h0 : aux_sym_2804 (aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ^ 2 = 0 := by
    rw [AuxNs5099.aux_eq_zero_lem_2115 N (s.aux_sym_205 p), aux_eq_zero_lem_2150]; norm_num
  rw [h0, add_zero] at hnorm
  rw [← hsq h_step_6216 s, ← hsq h_step_13241 s,
    Finset.sum_congr rfl fun e _ => (hsq (h_step_16490 e) (u e)).symm] at hnorm
  have h_step_4416 := AuxNs4331.le_of_zmod_finset_lem_8 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : aux_sym_1797 => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => aux_sym_9332 g) aux_sym_5944 (AuxNs325.aux_lem_29309 aux_sym_5944.1) s
  have h_step_18375 := AuxNs4331.le_of_zmod_finset_lem_7 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : aux_sym_1797 => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => aux_sym_9332 g) aux_sym_5944 (AuxNs325.aux_lem_29309 aux_sym_5944.1) hB s
  set h := zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s with hh
  set A := zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s with hA
  set X := aux_sym_4518 (finsetDef_406 L.a L.lo) fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e) with hX
  set C := zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s with hC
  have h_step_13688 : X = 0 ∨ AuxInd (zmodDef_283 S n Z (auxDef_1974 (L.a : ℝ))ᶜ) X :=
    aux_sym_8278.aux_sym_5938 _ _ fun e _ =>
      ⟨_, u e, h_step_16490 e, aux_sym_8278.aux_lem_22016 (h_step_2969 e) (h_step_29446 e), rfl⟩
  have h_step_34477 : aux_sym_6129 A X ≤ 0 := by
    rcases h_step_13688 with h0 | hw
    · rw [h0, aux_eq_zero_lem_235]
    · exact le_of_measurable_lem_10 S hW hn aux_sym_5944 h_step_51623 h_step_6216 h_step_1032 s hw
  have h_step_28371 : AuxInd (zmodDef_283 S n Z (iUnionDef_2 (L.a : ℝ) L.lo B)ᶜ) (A ⊞₂ X) := by
    have h_step_4170 : A ∈ zmodDef_283 S n Z (iUnionDef_2 (L.a : ℝ) L.lo B)ᶜ :=
      ⟨_, s, h_step_6216, aux_sym_8278.aux_lem_22016 h_step_16237 h_step_1032, rfl⟩
    rcases aux_sym_8278.aux_sym_5938 (G := zmodDef_283 S n Z (iUnionDef_2 (L.a : ℝ) L.lo B)ᶜ)
        (finsetDef_406 L.a L.lo) (fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e))
        (fun e he => ⟨_, u e, h_step_16490 e, aux_sym_8278.aux_lem_22016 (h_step_33484 e he) (h_step_29446 e), rfl⟩) with h0 | hw
    · rw [← hX] at h0
      rw [h0, aux_sym_4274]
      exact AuxInd.pt h_step_4170
    · exact AuxInd.box (AuxInd.pt h_step_4170) hw
  have h_step_21288 : aux_sym_6129 (A ⊞₂ X) C ≤ 0 := by
    rw [aux_sym_876]
    exact le_of_measurable_lem_10 S hW hn aux_sym_5944 h_step_2275 h_step_13241 h_step_25166 s h_step_28371
  have h_step_49382 : aux_sym_2804 X ^ 2 = ∑ e ∈ finsetDef_406 L.a L.lo, aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) ^ 2 :=
    sum_eq_of_measurable_finset_lem S hW hn aux_sym_5944 (finsetDef_406 L.a L.lo) (fun e => auxDef_12375 (L.a : ℝ) B e) h_step_16022
      (aux_sym_8278.of_finset_lem_301 _ _ _) (fun e => nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) h_step_16490 h_step_29446 u
  have h_step_30236 : aux_sym_2804 (A ⊞₂ X ⊞₂ C) ^ 2 ≤ aux_sym_2804 A ^ 2 +
      ∑ e ∈ finsetDef_406 L.a L.lo, aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) ^ 2 + aux_sym_2804 C ^ 2 := by
    rw [aux_eq_lem_15214 (A ⊞₂ X) C, aux_eq_lem_15214 A X, h_step_49382]
    linarith
  have h_step_25049 : ∑ e ∈ finsetDef_406 L.a L.lo, aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) ^ 2 ≤ aux_sym_6129 h X := by
    refine le_trans (Finset.sum_le_sum fun e he => hu e (Finset.mem_filter.1 he).2) ?_
    exact aux_sym_8278.sum_le_of_finset_lem_24 h _ _
  have h_step_1232 : aux_sym_6129 h A + aux_sym_6129 h X + aux_sym_6129 h C ≤ aux_sym_6129 h (A ⊞₂ X ⊞₂ C) := by
    have h1 := aux_lem_27896 h (A ⊞₂ X) C
    have h2 := aux_lem_27896 h A X
    linarith
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 x' ^ 2 - 2 * aux_sym_6129 x x' := by
    intro x x'
    unfold aux_sym_6129
    ring
  rw [hd]
  linarith

end aux_sym_10207.AuxNs4689
