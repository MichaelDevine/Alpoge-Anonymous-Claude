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

namespace aux_sym_10207.AuxNs4689.AuxNs4960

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

theorem aux_lem_1015 (aux_sym_5944 : AuxNs2909 Z) {J : Set ℝ} {y : W.M.F} (hy : AuxInd (zmodDef_283 S n Z J) y) :
    aux_sym_34 Z y := by
  induction hy with
  | pt hx =>
    obtain ⟨t, u, ht, -, rfl⟩ := hx
    exact aux_lem_4526 S ht aux_sym_5944 u
  | box _ _ ih₁ ih₂ => exact aux_lem_26458 ih₁ ih₂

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
    {Y : W.M.F} (hY : AuxInd (zmodDef_283 S n Z Iᶜ) Y) :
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
  have key : ∀ {y : W.M.F}, AuxInd (zmodDef_283 S n Z Iᶜ) y → aux_sym_34 Z y ∧
      aux_sym_6129 (aux_sym_9505 W Z) y ≤ aux_sym_6129 (aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      obtain ⟨t, u, ht, h_step_16759, rfl⟩ := hx
      refine ⟨aux_lem_4526 S ht aux_sym_5944 u, le_of_eq ?_⟩
      rw [aux_eq_lem_13561 S hW aux_sym_5944, ← aux_eq_lem_16253 S h_step_53592 (fun _ => rfl) aux_sym_5944 u,
        ← aux_eq_lem_16253 S h_step_20556 (fun _ => rfl) aux_sym_5944 u, aux_eq_lem_2989 S h_step_53592 ht aux_sym_5944 u, aux_eq_lem_2989 S h_step_20556 ht aux_sym_5944 u]
      exact indicator_eq_lem_8 h_step_16759
    | box _ _ ih₁ ih₂ =>
      refine ⟨aux_lem_26458 ih₁.1 ih₂.1, ?_⟩
      rw [aux_eq_lem_5648 aux_sym_5944 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (aux_lem_27896 _ _ _)
  exact aux_le_lem_362 hF (key hY).2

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

end aux_sym_10207.AuxNs4689.AuxNs4960

namespace aux_sym_10207.AuxNs4689

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem le_of_measurable_lem_10 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {I : Set ℝ}
    (hI : MeasurableSet I) {t : aux_decl_584 r} (ht : auxDef_3059 n t) (h_step_16759 : auxDef_826 I t) (u : AuxNs269) {Y : W.M.F}
    (hY : AuxInd (zmodDef_283 S n Z Iᶜ) Y) :
    aux_sym_6129 (zmodDef_159 S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := AuxNs4960.indicator_of_measurable_nnreal_lem (n := n) hI c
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
  have h_step_17879 := AuxNs4960.aux_lem_1015 S aux_sym_5944 hY
  have h1 := AuxNs4960.le_of_nnreal_lem_159 S aux_sym_5944 ht hη hle u aux_sym_5944.1 h_step_17879
  have aux_sym_4595 : aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (I.indicator fun _ => c)) Z =
      c • aux_decl_413 S n (fun _ : Fin (r + 1) => auxDef_5939 n (I.indicator fun _ => 1)) Z := by
    rw [← eq_of_nnreal_lem_142 S (fun _ => AuxNs4960.indicator_of_measurable_nnreal_lem hI 1) c aux_sym_5944]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, auxDef_5939]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [aux_sym_4595, aux_sym_1725] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (AuxNs4960.indicator_le_of_measurable_lem S hW aux_sym_5944 hI hY))

theorem sum_eq_of_measurable_finset_lem (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {κ : Type} (s : Finset κ)
    (I : κ → Set ℝ) (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I)
    (t : κ → aux_decl_584 r) (ht : ∀ k, auxDef_3059 n (t k)) (h_step_16759 : ∀ k, auxDef_826 (I k) (t k)) (u : κ → AuxNs269) :
    aux_sym_2804 (aux_sym_4518 s fun k => zmodDef_159 S n (t k) Z (u k)) ^ 2 = ∑ k ∈ s, aux_sym_2804 (zmodDef_159 S n (t k) Z (u k)) ^ 2 := by
  classical
  have h_step_33896 : ∀ (l : List κ) (J : Set ℝ), l ≠ [] → (∀ k ∈ l, auxDef_826 J (t k)) →
      AuxInd (zmodDef_283 S n Z J) ((l.map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l J
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons k l ih =>
      intro _ hl
      have hk : zmodDef_159 S n (t k) Z (u k) ∈ zmodDef_283 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
      by_cases aux_sym_8036 : l = []
      · subst aux_sym_8036
        simpa using AuxInd.pt hk
      · exact AuxInd.box (AuxInd.pt hk) (ih aux_sym_8036 fun j hj => hl j (by simp [hj]))
  have h_step_7688 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      aux_sym_2804 ((l.map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => aux_sym_2804 (zmodDef_159 S n (t k) Z (u k)) ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [aux_sym_2804]
    | cons k l ih =>
      intro hnd hs
      have h_step_320 := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [aux_eq_lem_15214, ih h_step_320.2 fun j hj => hs j (by simp [hj])]
      have h0 : aux_sym_6129 (zmodDef_159 S n (t k) Z (u k))
          ((l.map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) = 0 := by
        by_cases aux_sym_8036 : l = []
        · subst aux_sym_8036
          simp
        · have hon : ∀ j ∈ l, auxDef_826 (I k)ᶜ (t j) := by
            intro j hj i m μ hμ
            have hjk : j ≠ k := fun h => h_step_320.1 (h ▸ hj)
            have hd : Disjoint (I j) (I k) :=
              hdis (Finset.mem_coe.2 (hs j (by simp [hj]))) (Finset.mem_coe.2 (hs k (by simp))) hjk
            exact h_step_16759 j i m μ fun h_step_14393 => Set.disjoint_left.1 hd h_step_14393 (by simpa using hμ)
          have hw := h_step_33896 l (I k)ᶜ aux_sym_8036 hon
          exact le_antisymm (le_of_measurable_lem_10 S hW hn aux_sym_5944 (hI k) (ht k) (h_step_16759 k) (u k) hw)
            (AuxNs4960.aux_le_lem_6683 S aux_sym_5944 (ht k) (u k) (AuxNs4960.aux_lem_1015 S aux_sym_5944 hw))
      rw [h0]
      ring
  rw [aux_sym_4518, h_step_7688 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk,
    Finset.sum_map_toList]

theorem eq_of_measurable_lem_15 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {I J K : Set ℝ}
    (hI : MeasurableSet I) (aux_sym_5952 : MeasurableSet J) (hK : MeasurableSet K) (hIJ : Disjoint I J)
    (hIK : Disjoint I K) (hJK : Disjoint J K) {x y z : W.M.F} (hx : x ∈ zmodDef_283 S n Z I)
    (hy : AuxInd (zmodDef_283 S n Z J) y) (hz : AuxInd (zmodDef_283 S n Z K) z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨t, u, ht, h_step_16759, rfl⟩ := hx
  have hyI := AuxNs4960.aux_lem_10149 (AuxNs4960.aux_subset_lem_90 S fun μ hμ => Set.disjoint_right.1 hIJ hμ) hy
  have hzI := AuxNs4960.aux_lem_10149 (AuxNs4960.aux_subset_lem_90 S fun μ hμ => Set.disjoint_right.1 hIK hμ) hz
  refine AuxNs4960.aux_eq_lem_6460 ?_
  have h1 := le_of_measurable_lem_10 S hW hn aux_sym_5944 hI ht h_step_16759 u (AuxInd.box hyI hzI)
  have h2 := AuxNs4960.aux_le_lem_6683 S aux_sym_5944 ht u (AuxNs4960.aux_lem_1015 S aux_sym_5944 hy)
  have h3 := AuxNs4960.aux_le_lem_6683 S aux_sym_5944 ht u (AuxNs4960.aux_lem_1015 S aux_sym_5944 hz)
  linarith

theorem eq_of_measurable_lem_13 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {Δ : Type} {Z' : aux_sym_1797 → Δ}
    (h_step_29191 : Indep Z Z') {I J : Set ℝ} (hI : MeasurableSet I) (aux_sym_5952 : MeasurableSet J) (hIJ : Disjoint I J)
    {x y w : W.M.F} (hx : AuxInd (zmodDef_283 S n Z I) x) (hy : AuxInd (zmodDef_283 S n Z J) y) (hw : aux_sym_34 Z' w)
    (h_step_35341 : AuxNs3846 w) :
    (x ⊞₂ y) ⊞₂ w = x ⊞₂ (y ⊞₂ w) := by
  have e := (dist_eq_lem_62 h_step_29191.symm h_step_35341 hw (AuxNs4960.aux_lem_1015 S aux_sym_5944 hy) (AuxNs4960.aux_lem_1015 S aux_sym_5944 hx)).2
  calc (x ⊞₂ y) ⊞₂ w = w ⊞₂ (y ⊞₂ x) := by rw [aux_sym_7494, aux_sym_7494 x y]
    _ = (w ⊞₂ y) ⊞₂ x := e
    _ = x ⊞₂ (y ⊞₂ w) := by rw [aux_sym_7494, aux_sym_7494 w y]

end aux_sym_10207.AuxNs4689
