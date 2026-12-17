module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldDist3
public import Proofs.Measure.MeasureIntegrableGaloisEq
public import Proofs.Measure.MeasureMatrixTendsto13
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

def aux_decl_57 (h : Ext L) (K : Finset aux_sym_247) : Set h.W.M.F := {x | AuxNs3846 x ∧ AuxNs6681 K x}

def aux_sym_9065 (h : Ext L) (K : Finset aux_sym_247) : Set h.W.M.F := {x | AuxNs6681 K x}

theorem of_finset_lem_166 (K : Finset aux_sym_247) : AuxNs5943 (aux_decl_57 h K) where
  zero := ⟨fun p _ => (aux_sym_10020.aux_eq_zero_lem_1076 p).le, (of_finset_lem_31 K).1.zero⟩
  smul c x hx := ⟨hx.1.smul c, (of_finset_lem_31 K).1.smul c x hx.2⟩
  box x hx y hy := ⟨(Ext.aux_lem_1820 h).2.1 x y hx.1 hy.1, (of_finset_lem_31 K).1.box x hx.2 y hy.2⟩

theorem of_finset_lem_370 (K : Finset aux_sym_247) : AuxNs5943 (aux_sym_9065 h K) := (of_finset_lem_31 K).1

theorem mem_of_finset_lem_77 {K K' : Finset aux_sym_247} (hK : K ⊆ K') {x : h.W.M.F} (hx : x ∈ aux_decl_57 h K) : x ∈ aux_decl_57 h K' :=
  ⟨hx.1, hx.2.mono hK⟩

theorem aux_eq_zero_lem_1579 {K K' : Finset aux_sym_247} (hd : Disjoint K K') : ∀ x ∈ aux_decl_57 h K, ∀ y ∈ aux_sym_9065 h K', aux_sym_6129 x y = 0 := by
  haveI := h.aux_lem_6289
  intro x hx y hy
  exact eq_zero_of_finset_lem_24 hd hx.1 hx.2 hy

theorem aux_decl_100 {K K' : Finset aux_sym_247} (hd : Disjoint K K') {x x' y y' : h.W.M.F} (hx : x ∈ aux_decl_57 h K)
    (hx' : x' ∈ aux_decl_57 h K) (hy : y ∈ aux_sym_9065 h K') (hy' : y' ∈ aux_sym_9065 h K') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  dist_eq_lem_35 (of_finset_lem_166 K) (of_finset_lem_370 K') (aux_eq_zero_lem_1579 hd) hx hx' hy hy'

theorem aux_eq_lem_3065 (x : h.W.M.F) : (0 : h.W.M.F) ⊞₂ x = x := by
  rw [aux_sym_7494, aux_sym_4274]

theorem aux_lem_32242 (g : auxDef_4947) (x : h.W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  unfold aux_sym_2804
  conv_lhs => rw [← aux_sym_9332 (X := h.W.M.F) g]
  exact _root_.dist_smul g x 0

structure AuxNs1531 (h : Ext L) (I' : Finset aux_sym_247) (y : h.W.M.F) where
  σ : ℕ → auxDef_4947
  J : ℕ → Finset aux_sym_247
  aux_sym_1635 : ∀ j, AuxNs6681 (J j) (σ j • y)
  off : ∀ j, Disjoint (J j) I'
  aux_sym_9193 : Pairwise fun j j' => Disjoint (J j) (J j')
  aux_sym_9758 : ∀ j, ∃ K : Finset aux_sym_247, Renaming (σ j).1 K ∧ Disjoint I' K

theorem aux_lem_31689 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {y : h.W.M.F} (hy : AuxNs6681 I y) :
    Nonempty (AuxNs1531 h I' y) := by
  obtain ⟨σ, J, hc, -⟩ := aux_lem_8330 (I := I') (I₁ := I) hd.symm ∅
  have aux_sym_5952 : ∀ j, Disjoint (J j) I' := fun j =>
    Finset.disjoint_of_subset_right Finset.subset_union_left (hc.aux_sym_2695 j)
  refine ⟨⟨σ, J, fun j => ?_, aux_sym_5952, hc.aux_sym_9193, fun j => ⟨I ∪ J j, (AuxNs4454.renaming (hc.aux_sym_8974 j)).1, ?_⟩⟩⟩
  · have := AuxNs6681.aux_sym_8974 (I := ∅) (by rwa [Finset.empty_union]) (hc.aux_sym_8974 j) (Finset.disjoint_empty_left _)
    rwa [Finset.empty_union] at this
  · exact Finset.disjoint_union_right.2 ⟨hc.fld_963, (aux_sym_5952 j).symm⟩

namespace AuxNs1531
variable {I' : Finset aux_sym_247} {y : h.W.M.F} (F : AuxNs1531 h I' y)

theorem aux_sym_35 {X : Type} [MulAction auxDef_4947 X] {x : X} (hx : AuxNs6681 I' x) (j : ℕ) : F.σ j • x = x := by
  obtain ⟨K, hK, hd⟩ := F.aux_sym_9758 j
  exact hx (F.σ j) K hK hd

def c (j : ℕ) : h.W.M.F := F.σ j • y

def K (n : ℕ) : Finset aux_sym_247 := (Finset.range n).biUnion F.J

def P (n : ℕ) : h.W.M.F := aux_sym_1256.aux_sym_5842 F.c n

def s (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.P n ⊞₂ (n : ℝ≥0) • z

def a (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.c n ⊞₂ z

theorem aux_eq_zero_lem_1251 : F.P 0 = 0 := rfl

theorem aux_eq_lem_16523 (n : ℕ) : F.P (n + 1) = F.P n ⊞₂ F.c n := rfl

theorem aux_eq_lem_12855 (n : ℕ) : F.K (n + 1) = F.J n ∪ F.K n := by
  unfold K
  rw [Finset.range_add_one, Finset.biUnion_insert]

theorem aux_subset_lem_125 (n : ℕ) : F.K n ⊆ F.K (n + 1) := by
  rw [aux_eq_lem_12855]; exact Finset.subset_union_right

theorem aux_subset_lem_199 (n : ℕ) : F.J n ⊆ F.K (n + 1) := by
  rw [aux_eq_lem_12855]; exact Finset.subset_union_left

theorem aux_lem_8140 (n : ℕ) : Disjoint (F.K n) I' :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => F.off j

theorem aux_lem_21013 (n : ℕ) : Disjoint (F.K n) (F.J n) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j hj => F.aux_sym_9193 (Finset.mem_range.1 hj).ne

theorem aux_sym_5888 (n : ℕ) : aux_sym_2804 (F.c n) = aux_sym_2804 y := aux_lem_32242 _ _

theorem aux_mem_lem_964 (n : ℕ) : F.c n ∈ aux_sym_9065 h (F.J n) := F.aux_sym_1635 n

variable (h_step_18367 : AuxNs3846 y)
include h_step_18367

theorem aux_sym_3826 (n : ℕ) : F.c n ∈ aux_decl_57 h (F.J n) := ⟨h_step_18367.g (F.σ n), F.aux_sym_1635 n⟩

theorem aux_sym_6999 (n : ℕ) : F.P n ∈ aux_decl_57 h (F.K n) := by
  induction n with
  | zero => exact (of_finset_lem_166 _).zero
  | succ n ih =>
    rw [aux_eq_lem_16523]
    exact (of_finset_lem_166 _).box _ (mem_of_finset_lem_77 (F.aux_subset_lem_125 n) ih) _ (mem_of_finset_lem_77 (F.aux_subset_lem_199 n) (F.aux_sym_3826 h_step_18367 n))

theorem aux_eq_lem_15593 (n : ℕ) : aux_sym_2804 (F.P n) ^ 2 = n * aux_sym_2804 y ^ 2 := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1251, aux_sym_2804]
  | succ n ih =>
    have := (aux_decl_100 (F.aux_lem_21013 n) (F.aux_sym_6999 h_step_18367 n) (F.aux_sym_6999 h_step_18367 n) (F.aux_mem_lem_964 n) (F.aux_mem_lem_964 n)).2.1
    rw [← aux_sym_2604, aux_eq_lem_16523]
    change aux_sym_6129 (F.P n ⊞₂ F.c n) (F.P n ⊞₂ F.c n) = _
    rw [this, aux_sym_2604, aux_sym_2604, ih, F.aux_sym_5888]
    push_cast; ring

variable {z : h.W.M.F} (hz : AuxNs6681 I' z)
include hz

theorem aux_eq_lem_8958 (n : ℕ) : F.s z (n + 1) = F.s z n ⊞₂ F.a z n := by
  have hd := F.aux_lem_8140 (n + 1)
  have e := (aux_decl_100 hd (mem_of_finset_lem_77 (F.aux_subset_lem_125 n) (F.aux_sym_6999 h_step_18367 n)) (mem_of_finset_lem_77 (F.aux_subset_lem_199 n) (F.aux_sym_3826 h_step_18367 n))
    ((of_finset_lem_370 I').smul (n : ℝ≥0) z hz) hz).2.2
  unfold s a
  rw [e, ← aux_eq_lem_16523]
  congr 1
  rw [show ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; ring, ← aux_sym_2792, one_smul]

theorem aux_eq_lem_1850 (n : ℕ) : aux_sym_6129 (F.s z n) (F.a z n) = n * aux_sym_2804 z ^ 2 := by
  have hd := F.aux_lem_8140 (n + 1)
  have e := (aux_decl_100 hd (mem_of_finset_lem_77 (F.aux_subset_lem_125 n) (F.aux_sym_6999 h_step_18367 n)) (mem_of_finset_lem_77 (F.aux_subset_lem_199 n) (F.aux_sym_3826 h_step_18367 n))
    ((of_finset_lem_370 I').smul (n : ℝ≥0) z hz) hz).2.1
  unfold s a
  rw [e, aux_eq_zero_lem_1579 (F.aux_lem_21013 n) _ (F.aux_sym_6999 h_step_18367 n) _ (F.aux_mem_lem_964 n), aux_sym_1725, aux_sym_2604]
  simp

theorem peel (n : ℕ) (t : ℝ≥0) : F.P (n + 1) ⊞₂ t • z = F.c n ⊞₂ (F.P n ⊞₂ t • z) := by
  have hd := F.aux_lem_8140 (n + 1)
  have e := (aux_decl_100 hd (mem_of_finset_lem_77 (F.aux_subset_lem_199 n) (F.aux_sym_3826 h_step_18367 n)) (mem_of_finset_lem_77 (F.aux_subset_lem_125 n) (F.aux_sym_6999 h_step_18367 n))
    (of_finset_lem_370 I').zero ((of_finset_lem_370 I').smul t z hz)).2.2
  rw [aux_sym_4274, aux_eq_lem_3065] at e
  rw [e, aux_sym_7494 (F.c n), aux_eq_lem_16523]

theorem of_nnreal_lem_456 (n : ℕ) (t : ℝ≥0) : AuxNs6681 (F.K n ∪ I') (F.P n ⊞₂ t • z) :=
  (of_finset_lem_31 _).1.box _ ((F.aux_sym_6999 h_step_18367 n).2.mono Finset.subset_union_left) _
    (((of_finset_lem_370 I').smul t z hz).mono Finset.subset_union_right)

theorem dist_nnreal_eq_lem_7 (N : ℕ) : dist (F.s z N) ((N : ℝ≥0) • z) ^ 2 = N * aux_sym_2804 y ^ 2 := by
  have e := (aux_decl_100 (F.aux_lem_8140 N) (F.aux_sym_6999 h_step_18367 N) (of_finset_lem_166 _).zero
    ((of_finset_lem_370 I').smul (N : ℝ≥0) z hz) ((of_finset_lem_370 I').smul (N : ℝ≥0) z hz)).1
  rw [aux_eq_lem_3065, dist_self] at e
  unfold s
  rw [e, ← F.aux_eq_lem_15593 h_step_18367 N]
  simp [aux_sym_2804]

omit h_step_18367 in
theorem aux_eq_lem_1785 (n : ℕ) : F.a z n = F.σ n • (y ⊞₂ z) := by
  rw [aux_sym_5795, F.aux_sym_35 hz]; rfl

omit h_step_18367 hz in
theorem aux_sym_1362 (z : h.W.M.F) : F.s z 1 = F.a z 0 := by
  unfold s a
  rw [show F.P 1 = F.P 0 ⊞₂ F.c 0 from rfl, aux_eq_zero_lem_1251, aux_eq_lem_3065]
  simp

omit h_step_18367 hz in
theorem nnreal_lem_32 {z : h.W.M.F} {r o : ℝ} (h_step_9160 : aux_sym_7723 h r o y) (h_step_10338 : aux_sym_7723 h r o z) {n : ℕ} (hn : 1 ≤ n) :
    aux_sym_7723 h (2 * r) (2 * o) (((n : ℝ≥0)⁻¹) • F.s z n) := by
  obtain ⟨y₀, hy₀, hdy⟩ := h_step_9160
  obtain ⟨z₀, hz₀, h_step_24935⟩ := h_step_10338
  set Q : ℕ → h.W.M.F := aux_sym_1256.aux_sym_5842 fun j => F.σ j • y₀ with hQ
  have hQR : ∀ k : ℕ, aux_sym_740 (Q k) (k * r) := by
    intro k
    induction k with
    | zero =>
      have := hy₀.smul 0
      rw [aux_sym_10020.nnreal_eq_zero_lem_2] at this
      simpa [hQ, aux_sym_1256.aux_sym_5842] using this
    | succ k ih =>
      have hk : aux_sym_740 (F.σ k • y₀) r := by
        rw [AuxStruct53.aux_eq_lem_22]; exact MeasureIntegrableNs25.aux_lem_24246 h _ hy₀
      have := ih.box hk
      rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
      exact this
  have h_step_17269 : ∀ k : ℕ, dist (F.P k) (Q k) ≤ k * o := by
    intro k
    induction k with
    | zero => simp [aux_eq_zero_lem_1251, hQ, aux_sym_1256.aux_sym_5842]
    | succ k ih =>
      calc dist (F.P (k + 1)) (Q (k + 1)) ≤ dist (F.P k) (Q k) + dist (F.c k) (F.σ k • y₀) :=
            dist_lem_19 _ _ _ _
        _ ≤ k * o + o := by
            have : dist (F.c k) (F.σ k • y₀) = dist y y₀ := _root_.dist_smul _ _ _
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * o := by push_cast; ring
  have aux_sym_1930 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨((n : ℝ≥0)⁻¹) • (Q n ⊞₂ (n : ℝ≥0) • z₀), ?_, ?_⟩
  · have := ((hQR n).box (hz₀.smul (n : ℝ≥0))).smul ((n : ℝ≥0)⁻¹)
    convert this using 1
    push_cast
    field_simp
    ring
  · rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    have h1 : dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀) ≤ n * o + n * o := by
      unfold s
      calc _ ≤ dist (F.P n) (Q n) + dist ((n : ℝ≥0) • z) ((n : ℝ≥0) • z₀) := dist_lem_19 _ _ _ _
        _ ≤ n * o + n * o := by
            rw [aux_sym_10020.dist_eq_of_nnreal_lem]
            have := h_step_17269 n
            push_cast
            nlinarith [dist_nonneg (x := z) (y := z₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀)
        ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * o + n * o) := by gcongr
      _ = 2 * o := by push_cast; field_simp; ring

end AuxNs1531

end aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12
