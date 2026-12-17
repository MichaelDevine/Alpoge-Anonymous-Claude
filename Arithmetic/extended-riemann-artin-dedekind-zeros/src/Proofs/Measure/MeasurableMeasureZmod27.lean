module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasureMatrixZmodLe4
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureZmodPrime107
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs2358

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem aux_lem_10149 {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : AuxInd G y) : AuxInd G' y := by
  induction hy with
  | pt hx => exact AuxInd.pt (h hx)
  | box _ _ ih₁ ih₂ => exact AuxInd.box ih₁ ih₂

theorem aux_subset_lem_90 {J J' : Set ℝ} (h : J ⊆ J') : zmodDef_283 S n Z J ⊆ zmodDef_283 S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun h_step_24758 => hμ (h h_step_24758), rfl⟩

theorem aux_lem_22604 {Γ : Type} {V : aux_sym_1797 → Γ} {G : Set W.M.F} (hG : ∀ x ∈ G, aux_sym_34 V x) {y : W.M.F}
    (hy : AuxInd G y) : aux_sym_34 V y := by
  induction hy with
  | pt hx => exact hG _ hx
  | box _ _ ih₁ ih₂ => exact aux_lem_26458 ih₁ ih₂

theorem aux_lem_1015 (aux_sym_5944 : AuxNs2909 Z) {J : Set ℝ} {y : W.M.F} (hy : AuxInd (zmodDef_283 S n Z J) y) :
    aux_sym_34 Z y :=
  aux_lem_22604 (G := zmodDef_283 S n Z J) (fun _ ⟨_, u, ht, _, hx⟩ => hx ▸ aux_lem_4526 S ht aux_sym_5944 u) hy

theorem aux_lem_2928 (aux_sym_5944 : AuxNs2909 Z) {J : Set ℝ} {q : W.M.F} (hq : aux_sym_6945 q) {y : W.M.F}
    (hy : AuxInd (zmodDef_283 S n Z J ∪ {q}) y) : aux_sym_34 Z y := by
  refine aux_lem_22604 (fun x hx => ?_) hy
  rcases hx with ⟨_, u, ht, _, hx⟩ | hx
  · exact hx ▸ aux_lem_4526 S ht aux_sym_5944 u
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hq.aux_sym_35 Z

theorem aux_le_lem_6683 (aux_sym_5944 : AuxNs2909 Z) {t : aux_decl_584 r} (ht : auxDef_3059 n t) (u : AuxNs269) {Y : W.M.F}
    (hY : aux_sym_34 Z Y) : 0 ≤ aux_sym_6129 (zmodDef_159 S n t Z u) Y :=
  aux_le_lem_1898 S ht aux_sym_5944 u (hY.aux_lem_32935 aux_sym_5944.1)

theorem indicator_of_measurable_nnreal_lem {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    AuxNs5949 n (auxDef_5939 n (I.indicator fun _ => c)) :=
  aux_lem_15404 (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem aux_eq_lem_13561 (hW : auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_9505 W Z = aux_decl_413 S n (fun _ => auxDef_5939 n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, AuxNs2909 fun ω => Z ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => Z ω α)).1 aux_sym_5944).1 α
  rw [eq_of_finset_lem_384 (e := fun α ω => Z ω α) aux_sym_5944 Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [aux_decl_413]
  refine aux_eq_lem_11186 fun α _ => ?_
  rw [aux_lem_7330 S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem nnreal_indicator_lem (I : Set ℝ) :
    (fun _ : Fin (r + 1) => auxDef_5939 n (1 : ℝ → ℝ≥0)) =
      (fun _ => auxDef_5939 n (I.indicator fun _ => 1)) + fun _ => auxDef_5939 n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, auxDef_5939]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem indicator_eq_lem_8 {I : Set ℝ} {t : aux_decl_584 r} (ht : auxDef_826 Iᶜ t) :
    primeSumDef p n (fun _ => auxDef_5939 n 1) t = primeSumDef p n (fun _ => auxDef_5939 n (Iᶜ.indicator fun _ => 1)) t := by
  unfold primeSumDef aux_decl_156
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold integralPrimeNnrealDef
  congr 1
  funext μ
  simp only [auxDef_5939, if_pos hm', aux_sym_9833.aux_sym_23, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem aux_le_lem_362 {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : aux_sym_6129 F Y ≤ aux_sym_6129 b Y) : aux_sym_6129 a Y ≤ 0 := by
  have h2 := aux_lem_27896 Y a b
  rw [← hF, aux_sym_876 Y a, aux_sym_876 Y b, aux_sym_876 Y F] at h2
  linarith

theorem indicator_le_of_measurable_lem (hW : auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {q : W.M.F} (hq : aux_sym_6945 q) {Y : W.M.F} (hY : AuxInd (zmodDef_283 S n Z Iᶜ ∪ {q}) Y) :
    aux_sym_6129 (aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have h_step_32617 := indicator_of_measurable_nnreal_lem (n := n) hI 1
  have h_step_30018 := indicator_of_measurable_nnreal_lem (n := n) hI.compl 1
  have h1 : AuxNs5949 n (auxDef_5939 n (1 : ℝ → ℝ≥0)) :=
    aux_lem_15404 measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have h_step_53592 : auxDef_3059 n (fun _ : Fin (r + 1) => auxDef_5939 n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have h_step_20556 : auxDef_3059 n (fun _ : Fin (r + 1) => auxDef_5939 n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => h_step_30018
  have hF : aux_sym_9505 W Z = aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (I.indicator fun _ => 1)) Z ⊞₂
      aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [aux_eq_lem_13561 S hW aux_sym_5944, nnreal_indicator_lem I]
    exact aux_eq_lem_7198 S (fun _ => h_step_32617) (fun _ => h_step_30018) aux_sym_5944
  have key : ∀ {y : W.M.F}, AuxInd (zmodDef_283 S n Z Iᶜ ∪ {q}) y → aux_sym_34 Z y ∧
      aux_sym_6129 (aux_sym_9505 W Z) y ≤ aux_sym_6129 (aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      rcases hx with ⟨t, u, ht, h_step_16759, rfl⟩ | hx
      · refine ⟨aux_lem_4526 S ht aux_sym_5944 u, le_of_eq ?_⟩
        rw [aux_eq_lem_13561 S hW aux_sym_5944, ← aux_eq_lem_16253 S h_step_53592 (fun _ => rfl) aux_sym_5944 u,
          ← aux_eq_lem_16253 S h_step_20556 (fun _ => rfl) aux_sym_5944 u, aux_eq_lem_2989 S h_step_53592 ht aux_sym_5944 u, aux_eq_lem_2989 S h_step_20556 ht aux_sym_5944 u]
        exact indicator_eq_lem_8 h_step_16759
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine ⟨hq.aux_sym_35 Z, ?_⟩
        have hN : aux_sym_6129 (aux_sym_9505 W Z) q ≤ 0 := by
          rw [aux_eq_lem_13561 S hW aux_sym_5944, ← aux_eq_lem_16253 S h_step_53592 (fun _ => rfl) aux_sym_5944 none]
          exact aux_lem_11483 S h_step_53592 aux_sym_5944 none q hq
        have hP : 0 ≤ aux_sym_6129 (aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (Iᶜ.indicator fun _ => 1)) Z) q := by
          rw [← aux_eq_lem_16253 S h_step_20556 (fun _ => rfl) aux_sym_5944 none]
          exact aux_le_lem_6683 S aux_sym_5944 h_step_20556 none (hq.aux_sym_35 Z)
        linarith
    | box _ _ ih₁ ih₂ =>
      refine ⟨aux_lem_26458 ih₁.1 ih₂.1, ?_⟩
      rw [aux_eq_lem_5648 aux_sym_5944 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (aux_lem_27896 _ _ _)
  exact aux_le_lem_362 hF (key hY).2

theorem le_of_measurable_lem_14 (hW : auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {t : aux_decl_584 r} (ht : auxDef_3059 n t) (h_step_16759 : auxDef_826 I t) (u : AuxNs269) {q : W.M.F} (hq : aux_sym_6945 q) {Y : W.M.F}
    (hY : AuxInd (zmodDef_283 S n Z Iᶜ ∪ {q}) Y) :
    aux_sym_6129 (zmodDef_159 S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := indicator_of_measurable_nnreal_lem (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ auxDef_5939 n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [auxDef_5939]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [h_step_16759 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have h_step_17879 := aux_lem_2928 S aux_sym_5944 hq hY
  have h1 := AuxNs4960.le_of_nnreal_lem_159 S aux_sym_5944 ht hη hle u aux_sym_5944.1 h_step_17879
  have aux_sym_4595 : aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (I.indicator fun _ => c)) Z =
      c • aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (I.indicator fun _ => 1)) Z := by
    rw [← eq_of_nnreal_lem_142 S (fun _ => indicator_of_measurable_nnreal_lem hI 1) c aux_sym_5944]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, auxDef_5939]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [aux_sym_4595, aux_sym_1725] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (indicator_le_of_measurable_lem S hW aux_sym_5944 hI hq hY))

theorem aux_eq_lem_6460 {x y z : W.M.F} (h : aux_sym_6129 x (y ⊞₂ z) ≤ aux_sym_6129 x y + aux_sym_6129 x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : aux_sym_2804 ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 + 2 * aux_sym_6129 x y + aux_sym_2804 z ^ 2 + 2 * aux_sym_6129 (x ⊞₂ y) z := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214]
  have aux_sym_6589 : aux_sym_2804 (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      aux_sym_2804 x ^ 2 + (aux_sym_2804 y ^ 2 + aux_sym_2804 z ^ 2 + 2 * aux_sym_6129 y z) + 2 * aux_sym_6129 x (y ⊞₂ z) := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214]
  have aux_sym_6294 : ∀ a : W.M.F, aux_sym_6129 a a = aux_sym_2804 a ^ 2 := fun a => by simp only [aux_sym_10020.aux_sym_6129, dist_self]; ring
  have h1 := aux_lem_27896 ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := aux_lem_27896 ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := aux_lem_27896 x (x ⊞₂ y) z
  have h_step_54981 := aux_lem_27896 x x y
  have h4 := aux_lem_27896 y (x ⊞₂ y) z
  have h_step_6129 := aux_lem_27896 y y x
  have h5 := aux_lem_27896 z (x ⊞₂ y) z
  rw [aux_sym_7494 y x] at h_step_6129
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = aux_sym_2804 ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      aux_sym_2804 (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * aux_sym_6129 ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [aux_sym_10020.aux_sym_6129]; ring
  have hc1 := aux_sym_876 ((x ⊞₂ y) ⊞₂ z) x
  have aux_sym_514 := aux_sym_876 ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := aux_sym_876 ((x ⊞₂ y) ⊞₂ z) z
  have h_step_8279 := aux_sym_876 y x
  have h_step_21260 := aux_sym_876 (x ⊞₂ y) z
  have hxx := aux_sym_6294 x
  have h_step_17688 := aux_sym_6294 y
  have h_step_45611 := aux_sym_6294 z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem of_measurable_lem_12 (hW : auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) {I : Set ℝ} (hI : MeasurableSet I) {x y : W.M.F}
    (hx : x ∈ zmodDef_283 S n Z I) (hy : y = 0 ∨ AuxInd (zmodDef_283 S n Z Iᶜ) y) (h_step_18367 : AuxNs3846 y) :
    AuxNs3846 (x ⊞₂ y) := by
  obtain ⟨t, u, ht, h_step_16759, rfl⟩ := hx
  intro q hq
  have hw : AuxInd (zmodDef_283 S n Z Iᶜ ∪ {q}) (y ⊞₂ q) := by
    rcases hy with rfl | hy
    · rw [aux_sym_3680]
      exact AuxInd.pt (Set.mem_union_right _ (Set.mem_singleton q))
    · exact AuxInd.box (aux_lem_10149 Set.subset_union_left hy)
        (AuxInd.pt (Set.mem_union_right _ (Set.mem_singleton q)))
  have h1 := le_of_measurable_lem_14 S hW aux_sym_5944 hI ht h_step_16759 u hq hw
  have hxq := aux_le_lem_6683 S aux_sym_5944 ht u (hq.aux_sym_35 Z)
  have hxy : 0 ≤ aux_sym_6129 (zmodDef_159 S n t Z u) y := by
    rcases hy with rfl | hy
    · simp
    · exact aux_le_lem_6683 S aux_sym_5944 ht u (aux_lem_1015 S aux_sym_5944 hy)
  have aux_sym_4921 := h_step_18367 q hq
  have h_step_45794 := aux_eq_lem_6460 (x := zmodDef_159 S n t Z u) (y := y) (z := q) (by linarith)
  have e1 := aux_eq_lem_15214 (zmodDef_159 S n t Z u ⊞₂ y) q
  have e2 := aux_eq_lem_15214 (zmodDef_159 S n t Z u) (y ⊞₂ q)
  have aux_sym_7858 := aux_eq_lem_15214 (zmodDef_159 S n t Z u) y
  have aux_sym_755 := aux_eq_lem_15214 y q
  rw [h_step_45794] at e1
  linarith

theorem measurable_lem_5 (a : ℝ) : MeasurableSet (auxDef_1974 a) := measurableSet_Ici

theorem measurable_lem_78 (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (auxDef_12375 a B e) :=
  (hB.diff (measurable_lem_5 a)).inter
    (measurableSet_lt (by fun_prop : Continuous fun μ : ℝ => |a - e * μ|).measurable
      (by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable)

theorem measurable_lem_48 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (iUnionDef_2 a lo B) :=
  ((measurable_lem_5 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_lem_78 a hB e)).compl

theorem aux_lem_20469 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (h : e ≠ e') :
    Disjoint (auxDef_12375 a B e) (auxDef_12375 a B e') := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  obtain ⟨h_step_55372, h1b⟩ := abs_lt.1 h1
  obtain ⟨h_step_30231, h2b⟩ := abs_lt.1 h2
  have hμ : 0 < μ := by linarith
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]
  · have h'' : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]

theorem aux_lem_22016 {I I' : Set ℝ} (h : I ⊆ I') {t : aux_decl_584 r} (ht : auxDef_826 I t) : auxDef_826 I' t :=
  fun i j μ hμ => ht i j μ fun h_step_33305 => hμ (h h_step_33305)

theorem of_nnreal_lem_232 (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : auxDef_826 (auxDef_1974 a) (nnrealIndicatorDef_4 r a b c) := by
  intro i j μ hμ
  simp [nnrealIndicatorDef_4, Set.indicator, hμ]

theorem of_nnreal_lem_135 (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (aux_sym_7644 : ℕ) (B : Set ℝ) (e : ℕ) :
    auxDef_826 (auxDef_12375 a B e) (nnrealIndicatorDef_2 r a c aux_sym_7644 B e) := by
  intro i j μ hμ
  simp [nnrealIndicatorDef_2, Set.indicator, hμ]

theorem of_nnreal_lem_447 (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : auxDef_826 (iUnionDef_2 a lo B) (nnrealIndicatorDef_8 r a lo b c B) := by
  intro i j μ hμ
  simp [nnrealIndicatorDef_8, Set.indicator, hμ]

theorem eq_zero_of_list_lem_17 {ι : Type} (t : ι → aux_decl_584 r) (ht : ∀ k, auxDef_3059 n (t k)) (u : ι → AuxNs269) (J : Set ℝ)
    (l : List ι) (hl : ∀ k ∈ l, auxDef_826 J (t k)) :
    (l.map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 = 0 ∨
      AuxInd (zmodDef_283 S n Z J) ((l.map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    have hk : zmodDef_159 S n (t k) Z (u k) ∈ zmodDef_283 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
    right
    simp only [List.map_cons, List.foldr_cons]
    rcases ih fun j hj => hl j (by simp [hj]) with h | h
    · rw [h, aux_sym_4274]
      exact AuxInd.pt hk
    · exact AuxInd.box (AuxInd.pt hk) h

end aux_sym_10207.AuxNs4689.AuxNs2358
