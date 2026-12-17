module
public import Proofs.Measure.MeasureZmodPrimeDefs17
public import Proofs.Measure.MeasurableMeasureZmod30
public import Proofs.Measure.MeasureZmodPrimeLe41
public import Proofs.Measure.MeasurableMeasureZmodEq14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem aux_eq_lem_2518 (x y : W.M.F) :
    AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (x ⊞₂ y) = AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) x ⊞₂ AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) y := by
  refine AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_
  rw [AuxNs4528.aux_eq_lem_12057, AuxNs4528.aux_eq_lem_11007]
  · rw [AuxNs4528.aux_eq_lem_12057, AuxNs4528.aux_eq_lem_12057]
  · rw [AuxNs4528.aux_eq_lem_12057, AuxNs4528.aux_eq_lem_12057, AuxNs4528.aux_eq_lem_8995]

theorem dist_eq_lem_114 (x y : W.M.F) :
    dist (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) x) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) y) = dist x y := by
  have hn : ∀ z : W.M.F, aux_sym_2804 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) z) = aux_sym_2804 z := fun z => by
    rw [← AuxNs4528.aux_eq_lem_8989 (ξ := AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) z) (s := OnePoint.infty), AuxNs4528.aux_eq_lem_12057]
  have h := dist_lem (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) x) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) y)
  rw [hn, hn, AuxNs4528.aux_eq_lem_8995, ← dist_lem x y] at h
  calc dist (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) x) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) y)
      = √(dist (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) x) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) y) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ = √(dist x y ^ 2) := by rw [h]
    _ = dist x y := Real.sqrt_sq dist_nonneg

theorem aux_eq_zero_lem_1184 : AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (0 : W.M.F) = 0 := by
  have h := AuxNs4528.eq_of_nnreal_lem_331 (Λ := AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (z := (0 : W.M.F)) 0
  simpa using h

theorem dist_le_lem_7 (X X' Y Y' : W.M.F) :
    aux_sym_6129 X Y - aux_sym_6129 X' Y' ≤ dist X X' * aux_sym_2804 Y + aux_sym_2804 X' * dist Y Y' := by
  have h1 := aux_le_lem_3977 Y X X'
  have h2 := aux_le_lem_3977 X' Y Y'
  rw [aux_sym_876 Y X, aux_sym_876 Y X'] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  linarith

theorem sum_le_of_list_lem_11 {α : Type} (m : List α) (x : α → W.M.F) (ξ : aux_sym_3096 p W.M) :
    (m.map fun k => aux_sym_6129 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (x k)) ξ).sum ≤
      aux_sym_6129 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) ((m.map x).foldr (· ⊞₂ ·) 0)) ξ := by
  induction m with
  | nil => simp [aux_eq_zero_lem_1184]
  | cons a m ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [aux_eq_lem_2518]
    have h := aux_lem_27896 ξ (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (x a))
      (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) ((m.map x).foldr (· ⊞₂ ·) 0))
    rw [aux_sym_876 ξ, aux_sym_876 ξ, aux_sym_876 ξ] at h
    linarith

theorem aux_nonempty_lem_11 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {σ : aux_decl_584 r}
    (hσ : auxDef_3059 n σ) (h_step_5365 : auxDef_13596 p σ) {J : Type} [Fintype J] (y : J → aux_decl_584 r) (hy : ∀ j, auxDef_3059 n (y j))
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (AuxNs2557 S n σ Z y δ) := by
  classical
  have hloc : Loc Z := aux_sym_5944.1
  have h_step_14260 : ∀ {b : aux_decl_584 r}, auxDef_3059 n b → ∀ v w : AuxNs269, aux_sym_2804 (zmodDef_159 S n b Z v) = aux_sym_2804 (zmodDef_159 S n b Z w) := by
    intro b hb v w
    have h1 := aux_eq_lem_2989 S hb hb aux_sym_5944 v
    have h2 := aux_eq_lem_2989 S hb hb aux_sym_5944 w
    rw [aux_sym_2604] at h1 h2
    have h3 := h1.trans h2.symm
    calc aux_sym_2804 (zmodDef_159 S n b Z v) = √(aux_sym_2804 (zmodDef_159 S n b Z v) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
      _ = √(aux_sym_2804 (zmodDef_159 S n b Z w) ^ 2) := by rw [h3]
      _ = aux_sym_2804 (zmodDef_159 S n b Z w) := Real.sqrt_sq (aux_sym_6881 _)
  have h_step_52280 : auxDef_3059 n (σ ∘ Fin.rev) := fun i => hσ (Fin.rev i)
  set h_step_22479 : ℝ := aux_sym_2804 (zmodDef_159 S n σ Z none) with h_step_6495
  set h_step_48386 : ℝ := aux_sym_2804 (zmodDef_159 S n (σ ∘ Fin.rev) Z none) with h_step_32906
  set aux_eq_zero_lem_1386 : ℝ := ∑ j, aux_sym_2804 (zmodDef_159 S n (y j) Z none) with h_step_43492
  have h_step_26962 : 0 ≤ h_step_22479 := aux_sym_6881 _
  have h_step_22212 : 0 ≤ h_step_48386 := aux_sym_6881 _
  have h_step_50139 : 0 ≤ aux_eq_zero_lem_1386 := Finset.sum_nonneg fun j _ => aux_sym_6881 _
  have hny : ∀ j (v : AuxNs269), aux_sym_2804 (zmodDef_159 S n (y j) Z v) ≤ aux_eq_zero_lem_1386 := fun j v => by
    rw [h_step_14260 (hy j) v none]
    exact Finset.single_le_sum (f := fun j => aux_sym_2804 (zmodDef_159 S n (y j) Z none)) (fun j _ => aux_sym_6881 _)
      (Finset.mem_univ j)
  obtain ⟨aux_sym_9073, h_step_38397, h_step_38958⟩ := sum_le_of_prime_lem_3 p n r
  obtain ⟨aux_sym_2821, h_step_588, h_step_13652⟩ := sum_le_of_prime_lem_7 p n r
  set M : ℝ := aux_sym_9073 + aux_sym_2821 + 2 * h_step_22479 + h_step_48386 + 2 * aux_eq_zero_lem_1386 + 4 with hM
  have aux_sym_7333 : 0 < M := by rw [hM]; linarith
  set δ₀ : ℝ := min 1 ((δ / M) ^ 2) with hδ₀
  have h_step_41755 : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hδ aux_sym_7333) 2)
  set ε : ℝ := √δ₀ with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have aux_sym_3785 : ε ≤ 1 := by
    rw [hε, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have h_step_13855 : ε * M ≤ δ := by
    have h : ε ≤ δ / M := by
      rw [hε]
      calc √δ₀ ≤ √((δ / M) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / M := Real.sqrt_sq (div_pos hδ aux_sym_7333).le
    calc ε * M ≤ δ / M * M := mul_le_mul_of_nonneg_right h aux_sym_7333.le
      _ = δ := div_mul_cancel₀ _ aux_sym_7333.ne'
  have aux_sym_9897 : ∀ x, x ≤ M → ε * x ≤ δ := fun x hx => (mul_le_mul_of_nonneg_left hx hε0).trans h_step_13855
  have h_step_13664 : ε * ε ≤ ε := mul_le_of_le_one_right hε0 aux_sym_3785
  let a : Option J → aux_decl_584 r := fun o => o.elim σ y
  have ha : ∀ o, auxDef_3059 n (a o) := by
    rintro (_ | j)
    · exact hσ
    · exact hy j
  obtain ⟨ι, hι, U, μ, hUp, aux_sym_6465, -, hμU, happ⟩ := aux_lem_14989 (p := p) hW a ha h_step_41755
  have h_step_14736 : ∀ k, MeasurableSet (U k) := fun k => (hUp k).1.measurableSet
  have hUI : ∀ k, U k ⊆ aux_decl_165 p := fun k => (hUp k).2.1
  have h_step_33305 : ∀ k, μ k ∈ aux_decl_165 p := fun k => hUI k (hμU k)
  set cf : Option J → ι → Fin (r + 1) → ℕ → ℝ≥0 := fun o k => auxDef_1910 (a o) (μ k) with hcf
  have h_step_14040 : ∀ o k, nnrealDef_51 n (cf o k) := fun o k => aux_lem_20156 (ha o) (μ k)
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have h_step_19976 : l.Nodup := Finset.nodup_toList _
  have h_step_55058 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k') := fun k _ k' _ h => aux_sym_6465 h
  have h_step_53037 : ∀ e : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, nnrealDef_51 n (e k)) → auxDef_3059 n (nnrealListSumDef l e U) := fun e he =>
    of_measurable_nnreal_lem_13 l (fun k _ => he k) (fun k _ => h_step_14736 k) (fun k _ => hUI k)
  have h_step_39567 : ∀ e : Fin (r + 1) → ℕ → ℝ≥0, nnrealDef_51 n e → ∀ k, auxDef_3059 n (aux_sym_10075 e (U k)) := fun e he k =>
    of_measurable_nnreal_lem_25 he (h_step_14736 k) (hUI k)
  have h_step_31584 : ∀ {β : Type} [AddCommMonoid β] (s : Finset ι) (f : ι → β),
      (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  have h_step_9408 : ∀ (s : Finset ι) (f : ι → ℝ), (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => h_step_31584 s f
  have h_step_28296 : ∀ o, ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (a o i) (nnrealListSumDef l (cf o) U i) ≤ δ₀ := fun o => by
    have h := happ o
    have e : ∀ i, nnrealListSumDef l (cf o) U i = ∑ k, aux_sym_10075 (cf o k) (U k) i := fun i => by
      show ((l.map fun k => aux_sym_10075 (cf o k) (U k)).sum) i = _
      rw [hl, h_step_31584, Finset.sum_apply]
    simp only [e]
    exact h
  have hdist : ∀ o (v : AuxNs269), dist (zmodDef_159 S n (a o) Z v) (zmodDef_159 S n (nnrealListSumDef l (cf o) U) Z v) ≤ ε := fun o v => by
    have h := dist_sum_eq_lem_9 S aux_sym_5944 (ha o) (h_step_53037 _ (h_step_14040 o)) v
    calc dist (zmodDef_159 S n (a o) Z v) (zmodDef_159 S n (nnrealListSumDef l (cf o) U) Z v)
        = √(dist (zmodDef_159 S n (a o) Z v) (zmodDef_159 S n (nnrealListSumDef l (cf o) U) Z v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = √(∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (a o i) (nnrealListSumDef l (cf o) U i)) := by rw [h]
      _ ≤ ε := Real.sqrt_le_sqrt (h_step_28296 o)
  have hdiag : ∀ e e' : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, nnrealDef_51 n (e k)) → (∀ k, nnrealDef_51 n (e' k)) →
      primeSumDef p n (nnrealListSumDef l e U) (nnrealListSumDef l e' U) = ∑ k, primeSumDef p n (aux_sym_10075 (e k) (U k)) (aux_sym_10075 (e' k) (U k)) := by
    intro e e' he aux_sym_7719
    rw [sum_eq_of_measurable_nnreal_lem_3 l (fun k _ => he k) (fun k _ => h_step_14736 k) (fun k _ => hUI k) (h_step_53037 e' aux_sym_7719), hl, h_step_9408]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_eq_of_measurable_nnreal_lem_6 l (fun k _ => aux_sym_7719 k) (fun k _ => h_step_14736 k) (fun k _ => hUI k) (h_step_39567 _ (he k) k), hl,
      h_step_9408]
    refine Finset.sum_eq_single k (fun k' _ hk' => eq_zero_of_nnreal_lem_57 (aux_sym_6465 (Ne.symm hk')) _ _) (by simp)
  have h_step_41141 : ∀ k, ∃ F : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → aux_sym_3096 p W.M,
      (∀ v₀ c, nnrealDef_51 n c → ZmodNnrealStruct2 S n (U k) Z v₀ c (F v₀ c)) ∧
      ∀ v₀ c h_step_36150 c', nnrealDef_51 n c → nnrealDef_51 n c' → auxDef_13596 p (aux_sym_10075 c' (U k)) →
        aux_sym_6129 (F v₀ c) (F h_step_36150 c') = primeSumDef p n (aux_sym_10075 c (U k)) (aux_sym_10075 c' (U k)) := fun k => by
    obtain ⟨lam, ok⟩ := (hUp k).2.2
    exact aux_lem_30667 S hW (hUp k).1 (hUI k) ok aux_sym_5944 hn
  choose F h_step_14620 hFi using h_step_41141
  set c : ι → Fin (r + 1) → ℕ → ℝ≥0 := cf none with hc
  have h_step_51065 : ∀ k, auxDef_13596 p (aux_sym_10075 (c k) (U k)) := fun k => aux_lem_22496 h_step_5365 (h_step_33305 k) (U k)
  set T : ι → aux_sym_3096 p W.M := fun k => F k 0 (c k) with hT
  have h_step_23726 : ∀ k, ZmodNnrealStruct2 S n (U k) Z 0 (c k) (T k) := fun k => h_step_14620 k 0 (c k) (h_step_14040 none k)
  obtain ⟨hfin, aux_sym_4448, hfix, h_step_54765, h_step_15651⟩ := sum_le_of_nnreal_list_lem_2 S aux_sym_5944 l h_step_19976 (fun k _ => (hUp k).1) (fun k _ => hUI k)
    h_step_55058 (fun k _ => h_step_14040 none k) (fun k _ => h_step_51065 k) (fun k _ => h_step_23726 k)
  set η := listDef_49 l T with hη
  have h_step_8755 : ∀ ξ : aux_sym_3096 p W.M, ∑ k, aux_sym_6129 ξ (T k) ≤ aux_sym_6129 ξ η := fun ξ => by
    have h := h_step_15651 ξ
    rwa [hl, h_step_9408] at h
  have h_step_41466 : ∀ k (u : W.M.F), AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) (T k) := fun k => (h_step_23726 k).pos
  have h_step_6479 : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η := fun u hu =>
    (Finset.sum_nonneg fun k _ => h_step_41466 k u hu).trans (h_step_8755 _)
  have h_step_30893 : aux_sym_2804 η ≤ h_step_22479 + ε := by
    have h1 : dist (zmodDef_159 S n σ Z none) (zmodDef_159 S n (nnrealListSumDef l c U) Z none) ≤ ε := hdist none none
    rw [← AuxNs4528.aux_eq_lem_8989 (ξ := η) (s := AuxNs269.aux_sym_283 p none), h_step_54765 none]
    have h2 := dist_triangle (zmodDef_159 S n (nnrealListSumDef l c U) Z none) (zmodDef_159 S n σ Z none) 0
    have e1 : aux_sym_2804 (zmodDef_159 S n (nnrealListSumDef l c U) Z none) = dist (zmodDef_159 S n (nnrealListSumDef l c U) Z none) 0 := rfl
    have e2 : h_step_22479 = dist (zmodDef_159 S n σ Z none) 0 := rfl
    rw [dist_comm] at h1
    linarith
  have aux_sym_2202 : ∀ (e : Fin (r + 1) → ℕ → ℝ≥0), nnrealDef_51 n e → ∀ k (v : AuxNs269), AuxNs3134 (zmodDef_159 S n (aux_sym_10075 e (U k)) Z v) :=
    fun e he k v => (aux_lem_4526 S (h_step_39567 e he k) aux_sym_5944 v).aux_lem_32935 hloc
  have h_step_1048 : ∀ (b b' : aux_decl_584 r), auxDef_3059 n b → auxDef_3059 n b' → ∀ j,
      primeSumDef p n (y j) b - primeSumDef p n (nnrealListSumDef l (cf (some j)) U) b' ≤
        ε * aux_sym_2804 (zmodDef_159 S n b Z none) + (aux_eq_zero_lem_1386 + ε) * dist (zmodDef_159 S n b Z none) (zmodDef_159 S n b' Z none) := by
    intro b b' hb hb' j
    rw [← aux_eq_lem_2989 S (hy j) hb aux_sym_5944 none, ← aux_eq_lem_2989 S (h_step_53037 _ (h_step_14040 (some j))) hb' aux_sym_5944 none]
    have h1 := dist_le_lem_7 (zmodDef_159 S n (y j) Z none) (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z none)
      (zmodDef_159 S n b Z none) (zmodDef_159 S n b' Z none)
    have h2 : dist (zmodDef_159 S n (y j) Z none) (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z none) ≤ ε := hdist (some j) none
    have h3 : aux_sym_2804 (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z none) ≤ aux_eq_zero_lem_1386 + ε := by
      have h4 := dist_triangle (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z none) (zmodDef_159 S n (y j) Z none) 0
      have e1 : aux_sym_2804 (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z none) =
          dist (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z none) 0 := rfl
      have e2 : aux_sym_2804 (zmodDef_159 S n (y j) Z none) = dist (zmodDef_159 S n (y j) Z none) 0 := rfl
      rw [dist_comm] at h2
      linarith [hny j none]
    have h5 := mul_le_mul_of_nonneg_right h2 (aux_sym_6881 (zmodDef_159 S n b Z none))
    have aux_sym_10106 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := zmodDef_159 S n b Z none) (y := zmodDef_159 S n b' Z none))
    linarith
  refine ⟨⟨η, hfin, hfix, ?_, h_step_6479, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro v
    have h1 : dist (zmodDef_159 S n σ Z v) (zmodDef_159 S n (nnrealListSumDef l c U) Z v) ≤ ε := hdist none v
    have h2 : η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (v.aux_sym_205 p)) = zmodDef_159 S n (nnrealListSumDef l c U) Z v := h_step_54765 v
    rw [h2, dist_comm]
    exact h1.trans ((le_mul_of_one_le_right hε0 (by rw [hM]; linarith)).trans h_step_13855)
  ·
    intro B
    have h1 := h_step_8755 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W))
    have h2 : ∑ k, -aux_sym_8858 p n (aux_sym_10075 (c k) (U k)) ≤ ∑ k, aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) (T k) :=
      Finset.sum_le_sum fun k _ => (h_step_23726 k).neg B
    have h3 : aux_sym_8858 p n (nnrealListSumDef l c U) = ∑ k, aux_sym_8858 p n (aux_sym_10075 (c k) (U k)) := by
      rw [sum_eq_of_measurable_nnreal_lem_4 l (fun k _ => h_step_14040 none k) (fun k _ => h_step_14736 k) (fun k _ => hUI k), hl, h_step_9408]
    have h4 := h_step_38958 (nnrealListSumDef l c U) σ (h_step_53037 _ (h_step_14040 none)) hσ
    have h5 : √(∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (σ i) (nnrealListSumDef l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_step_28296 none)
    have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 h_step_38397
    have h7 := aux_sym_9897 aux_sym_9073 (by rw [hM]; linarith)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  ·
    have h1 : ∑ k, (T k).aux_sym_92 ≤ ∑ k, primeFinsetSumDef_8 p n (aux_sym_10075 (c k) (U k)) :=
      Finset.sum_le_sum fun k _ => (h_step_23726 k).dg (h_step_51065 k).1
    have h0 : (l.map fun k => (T k).aux_sym_92).sum = ∑ k, (T k).aux_sym_92 := by rw [hl, h_step_9408]
    have h3 : primeFinsetSumDef_8 p n (nnrealListSumDef l c U) = ∑ k, primeFinsetSumDef_8 p n (aux_sym_10075 (c k) (U k)) := by
      rw [sum_eq_of_measurable_nnreal_lem_2 l (fun k _ => h_step_14040 none k) (fun k _ => h_step_14736 k) (fun k _ => hUI k), hl, h_step_9408]
    have h4 := h_step_13652 (nnrealListSumDef l c U) σ (h_step_53037 _ (h_step_14040 none)) hσ
    have h5 : √(∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (σ i) (nnrealListSumDef l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_step_28296 none)
    have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 h_step_588
    have h7 := aux_sym_9897 aux_sym_2821 (by rw [hM]; linarith)
    rw [h0] at aux_sym_4448
    linarith
  ·
    intro j h_step_43154 v
    have h_step_23571 : ∀ k, AuxNs3837 p (aux_sym_10075 (cf (some j) k) (U k)) := fun k => aux_lem_5542 h_step_43154 (h_step_33305 k) (U k)
    have h_step_16517 : dist (zmodDef_159 S n (y j) Z v) (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    have h1 : aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z v)) η -
        aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (y j) Z v)) η ≤ aux_sym_2804 η * ε := by
      have h := aux_le_lem_3977 η (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z v))
        (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodDef_159 S n (y j) Z v))
      rw [dist_eq_lem_114, aux_sym_876 η, aux_sym_876 η, dist_comm] at h
      have h' := (abs_le.1 h).2
      have h'' := mul_le_mul_of_nonneg_left h_step_16517 (aux_sym_6881 η)
      linarith
    have h_step_10498 := eq_of_measurable_nnreal_lem_6 S aux_sym_5944 l (fun k _ => h_step_14040 (some j) k) (fun k _ => h_step_14736 k) (fun k _ => hUI k) v
    have h2 : ∀ k, primeDef_70 p n (aux_sym_10075 (cf (some j) k) (U k)) (aux_sym_10075 (c k) (U k)) ≤
        aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z v)) (T k) := fun k => by
      rw [h_step_10498]
      refine le_trans ?_ (sum_le_of_list_lem_11 l (fun k' => zmodDef_159 S n (aux_sym_10075 (cf (some j) k') (U k')) Z v) (T k))
      rw [hl, h_step_9408]
      have hg := (h_step_23726 k).gen (h_step_51065 k).1 (cf (some j) k) (h_step_14040 (some j) k) (h_step_23571 k) v
      rw [← hg]
      exact Finset.single_le_sum
        (f := fun k' => aux_sym_6129 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodDef_159 S n (aux_sym_10075 (cf (some j) k') (U k')) Z v)) (T k))
        (fun k' _ => h_step_41466 k _ (aux_sym_2202 _ (h_step_14040 (some j) k') k' v)) (Finset.mem_univ k)
    have h3 := h_step_8755 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z v))
    have h4 : primeDef_70 p n (nnrealListSumDef l (cf (some j)) U) (nnrealListSumDef l c U) =
        ∑ k, primeDef_70 p n (aux_sym_10075 (cf (some j) k) (U k)) (aux_sym_10075 (c k) (U k)) := by
      have h_step_36781 : ∀ k, nnrealDef_51 n (c k ∘ Fin.rev) := fun k =>
        ⟨fun i => (h_step_14040 none k).1 (Fin.rev i), fun i m hm => (h_step_14040 none k).2 (Fin.rev i) m hm⟩
      show primeSumDef p n (nnrealListSumDef l (cf (some j)) U) (nnrealListSumDef l c U ∘ Fin.rev) = _
      rw [eq_of_nnreal_list_lem_4, hdiag _ _ (h_step_14040 (some j)) h_step_36781]
      rfl
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    have h_step_28251 : auxDef_3059 n (nnrealListSumDef l c U ∘ Fin.rev) := fun i => h_step_53037 _ (h_step_14040 none) (Fin.rev i)
    have aux_sym_10106 := h_step_1048 (σ ∘ Fin.rev) (nnrealListSumDef l c U ∘ Fin.rev) h_step_52280 h_step_28251 j
    rw [← h_step_32906] at aux_sym_10106
    have h7 : dist (zmodDef_159 S n (σ ∘ Fin.rev) Z none) (zmodDef_159 S n (nnrealListSumDef l c U ∘ Fin.rev) Z none) ≤ ε := by
      have h := dist_sum_eq_lem_9 S aux_sym_5944 h_step_52280 h_step_28251 none
      have e : ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n ((σ ∘ Fin.rev) i) ((nnrealListSumDef l c U ∘ Fin.rev) i) =
          ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (σ i) (nnrealListSumDef l c U i) :=
        Equiv.sum_comp Fin.revPerm (fun i => aux_sym_9833.Cone.aux_sym_6029 p n (σ i) (nnrealListSumDef l c U i))
      calc dist (zmodDef_159 S n (σ ∘ Fin.rev) Z none) (zmodDef_159 S n (nnrealListSumDef l c U ∘ Fin.rev) Z none)
          = √(dist (zmodDef_159 S n (σ ∘ Fin.rev) Z none) (zmodDef_159 S n (nnrealListSumDef l c U ∘ Fin.rev) Z none) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ = √(∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (σ i) (nnrealListSumDef l c U i)) := by rw [h, e]
        _ ≤ ε := Real.sqrt_le_sqrt (h_step_28296 none)
    have h_step_21241 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ aux_eq_zero_lem_1386 + ε)
    have h_step_256 := mul_le_mul_of_nonneg_right h_step_30893 hε0
    have h_step_42554 := aux_sym_9897 (h_step_48386 + aux_eq_zero_lem_1386 + h_step_22479 + 2) (by rw [hM]; linarith)
    show primeDef_70 p n (y j) σ - δ ≤ _
    have e1 : primeDef_70 p n (y j) σ = primeSumDef p n (y j) (σ ∘ Fin.rev) := rfl
    have e2 : primeDef_70 p n (nnrealListSumDef l (cf (some j)) U) (nnrealListSumDef l c U) =
        primeSumDef p n (nnrealListSumDef l (cf (some j)) U) (nnrealListSumDef l c U ∘ Fin.rev) := rfl
    rw [e1]
    rw [e2] at h4
    linarith
  ·
    intro j aux_sym_3898 v aux_sym_6589
    show primeSumDef p n (y j) σ - δ ≤ AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p v) (zmodDef_159 S n (y j) Z v) η
    have h_step_33161 : ∀ k, c k ≠ 0 → nnrealDef_23 p (aux_sym_9676 (U k)) (aux_sym_10075 (cf (some j) k) (U k)) := fun k hk => by
      apply aux_lem_21612 (h_step_33305 k)
      intro i m
      apply aux_sym_3898 i m (μ k) (h_step_33305 k)
      by_contra aux_sym_8036
      simp only [not_exists, ne_eq, not_not] at aux_sym_8036
      apply hk
      funext i' m'
      show σ i' m' (μ k) / (μ k).toNNReal = 0
      rw [aux_sym_8036 i' m', zero_div]
    have hτ : ∀ (v' : ℤ) k, primeSumDef p n (aux_sym_10075 (cf (some j) k) (U k)) (aux_sym_10075 (c k) (U k)) ≤ aux_sym_6129 (F k v' (cf (some j) k)) η :=
      fun v' k => by
        have h1 := h_step_8755 (F k v' (cf (some j) k))
        have h2 : ∀ k', 0 ≤ aux_sym_6129 (F k v' (cf (some j) k)) (T k') := fun k' =>
          aux_le_lem_5971 hloc (h_step_14620 k v' (cf (some j) k) (h_step_14040 (some j) k)).fix (h_step_41466 k')
        have h3 := Finset.single_le_sum (f := fun k' => aux_sym_6129 (F k v' (cf (some j) k)) (T k'))
          (fun k' _ => h2 k') (Finset.mem_univ k)
        have h4 := hFi k v' (cf (some j) k) 0 (c k) (h_step_14040 (some j) k) (h_step_14040 none k) (h_step_51065 k)
        have h5 : aux_sym_6129 (F k v' (cf (some j) k)) (T k) = primeSumDef p n (aux_sym_10075 (cf (some j) k) (U k)) (aux_sym_10075 (c k) (U k)) := h4
        linarith
    set P : Finset ι := Finset.univ.filter fun k => c k ≠ 0 with hP
    set Q : Finset ι := Finset.univ.filter fun k => ¬ c k ≠ 0 with hQ
    have hPc : ∀ k ∈ P.toList, c k ≠ 0 := fun k hk => (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
    have h_step_27752 : ∑ k ∈ P, primeSumDef p n (aux_sym_10075 (cf (some j) k) (U k)) (aux_sym_10075 (c k) (U k)) ≤
        AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p v) (zmodDef_159 S n (nnrealListSumDef P.toList (cf (some j)) U) Z v) η := by
      rcases v with _ | v'
      · have hfy := aux_sym_6589 rfl
        have h_step_23571 : ∀ k, AuxNs3837 p (aux_sym_10075 (cf (some j) k) (U k)) := fun k => aux_lem_5542 hfy (h_step_33305 k) (U k)
        have h := sum_le_of_nnreal_list_lem_4 S hW aux_sym_5944 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => aux_sym_6465 h) (fun k _ => h_step_14040 (some j) k) (fun k _ => h_step_23571 k)
          (fun k hk => h_step_33161 k (hPc k hk)) (v := 0) (τ := fun k => F k 0 (cf (some j) k))
          (fun k _ => h_step_14620 k 0 (cf (some j) k) (h_step_14040 (some j) k)) hfin
        rw [h_step_9408] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ 0 k) h
      · have h := sum_le_of_nnreal_list_lem_3 S hW aux_sym_5944 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => aux_sym_6465 h) (fun k _ => h_step_14040 (some j) k)
          (fun k hk => h_step_33161 k (hPc k hk)) (v := v') (τ := fun k => F k v' (cf (some j) k))
          (fun k _ => h_step_14620 k v' (cf (some j) k) (h_step_14040 (some j) k)) hfin
        rw [h_step_9408] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ v' k) h
    have hsplit : nnrealListSumDef l (cf (some j)) U = nnrealListSumDef P.toList (cf (some j)) U + nnrealListSumDef Q.toList (cf (some j)) U := by
      simp only [nnrealListSumDef]
      rw [hl, h_step_31584, h_step_31584, h_step_31584]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h_step_16443 : ∀ s : Finset ι, auxDef_3059 n (nnrealListSumDef s.toList (cf (some j)) U) := fun s =>
      of_measurable_nnreal_lem_13 _ (fun k _ => h_step_14040 (some j) k) (fun k _ => h_step_14736 k) (fun k _ => hUI k)
    have h_step_44540 := h_step_16443 P
    have h_step_49029 := h_step_16443 Q
    have aux_sym_1264 := aux_eq_lem_12746 S h_step_44540 h_step_49029 aux_sym_5944 v
    have aux_sym_903 := AuxNs4528.aux_le_lem_10053 (ξ := η) (s := AuxNs269.aux_sym_283 p v) (z := zmodDef_159 S n (nnrealListSumDef P.toList (cf (some j)) U) Z v)
      (z' := zmodDef_159 S n (nnrealListSumDef Q.toList (cf (some j)) U) Z v)
    have h_step_18664 := h_step_6479 _ ((aux_lem_4526 S h_step_49029 aux_sym_5944 v).aux_lem_32935 hloc)
    rw [← aux_sym_1264, ← hsplit] at aux_sym_903
    have h_step_27684 : ∑ k ∈ P, primeSumDef p n (aux_sym_10075 (cf (some j) k) (U k)) (aux_sym_10075 (c k) (U k)) =
        primeSumDef p n (nnrealListSumDef l (cf (some j)) U) (nnrealListSumDef l c U) := by
      rw [hdiag _ _ (h_step_14040 (some j)) (h_step_14040 none), hP]
      refine Finset.sum_filter_of_ne fun k _ aux_sym_8036 => ?_
      intro h_step_54076
      apply aux_sym_8036
      rw [h_step_54076]
      simp [primeSumDef, aux_sym_9833.Cone.aux_decl_156, aux_sym_10075, integralPrimeNnrealDef, aux_sym_9833.aux_sym_23]
    have hlip := AuxNs4528.dist_le_lem_345 (ξ := η) (s := AuxNs269.aux_sym_283 p v) (z := zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z v)
      (z' := zmodDef_159 S n (y j) Z v)
    have h_step_16517 : dist (zmodDef_159 S n (y j) Z v) (zmodDef_159 S n (nnrealListSumDef l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    rw [dist_comm] at hlip
    have hm1 := mul_le_mul_of_nonneg_right h_step_16517 (aux_sym_6881 η)
    have aux_sym_3668 := mul_le_mul_of_nonneg_left h_step_30893 hε0
    have aux_sym_10106 := h_step_1048 σ (nnrealListSumDef l c U) hσ (h_step_53037 _ (h_step_14040 none)) j
    rw [← h_step_6495] at aux_sym_10106
    have h7 : dist (zmodDef_159 S n σ Z none) (zmodDef_159 S n (nnrealListSumDef l c U) Z none) ≤ ε := hdist none none
    have h_step_21241 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ aux_eq_zero_lem_1386 + ε)
    have h_step_42554 := aux_sym_9897 (2 * h_step_22479 + aux_eq_zero_lem_1386 + 2) (by rw [hM]; linarith)
    linarith

end aux_sym_10207.AuxNs829.AuxNs6437
