module
public import Proofs.Polynomial.PolyMatrixDetMem4
public import Proofs.Measure.MeasureMatrixSubmoduleLe3

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10033
namespace AuxNs5490
open AuxStruct26.Sub aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (c : AuxNs66 M)

def auxDef_11928 (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure AuxNs244 (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (auxDef_11928 c m).1
  fix : ∀ w, (fun _ => w) ∈ (auxDef_11928 c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

private theorem aux_eq_lem_3930 (m : ℤ) (w : M.W) :
    (c.aux_lem_251.choose m).1 ((c.aux_lem_251.choose m).1 w) = (c.aux_lem_251.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.aux_lem_251.choose_spec.1 m)) w

private theorem aux_sym_9832 (w : M.W) : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.aux_lem_251.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.aux_lem_251.choose_spec.2.2.1) w

private theorem aux_sym_3256 {l m : ℤ} (h : l ≠ m) (w : M.W) :
    (c.aux_lem_251.choose l).1 ((c.aux_lem_251.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.aux_lem_251.choose_spec.2.1 l m h)) w

private theorem eq_zero_of_i_sup_lem {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w : M.W} (h : (fun _ => w) ∈
    (⨆ i, ⨆ (_ : P i), AuxStruct26.Sub.linearMapDef_4 (c.aux_lem_251.choose i) (⊤ : M.Sub Unit)).1) :
    (c.aux_lem_251.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), AuxStruct26.Sub.linearMapDef_4 (c.aux_lem_251.choose i) (⊤ : M.Sub Unit)) ≤
      AuxStruct26.Sub.linearMapComapDef_2 (c.aux_lem_251.choose l) ⊥ := iSup₂_le fun i hi => (AuxStruct26.Sub.aux_lem_23800 _).le_iff_le.1 (by
    rw [← AuxStruct26.Sub.aux_eq_lem_2636, c.aux_lem_251.choose_spec.2.1 l i (fun e => hl (e ▸ hi)), AuxStruct26.Sub.aux_sym_7480])
  exact congrFun (AuxStruct26.Sub.aux_sym_334.1 (AuxStruct26.Sub.aux_iff_lem_262.1 (hle h))) ()

private theorem aux_iff_lem_844 (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.aux_lem_251.choose l).1 w = 0 := by
  rw [c.aux_lem_251.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl => eq_zero_of_i_sup_lem c (P := fun i => i ≥ m) (not_le.2 hl) h, fun h => ?_⟩
  rw [show (fun _ : Unit => w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ => (c.aux_lem_251.choose l).1 w by
    funext; simp [Finset.sum_apply, aux_sym_9832]]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) => AuxStruct26.Sub.linearMapDef_4 (c.aux_lem_251.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ => w, trivial, rfl⟩

private theorem aux_iff_lem_640 (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.aux_lem_251.choose l).1 w = 0 := by
  simpa only [Int.cast_add, Int.cast_one, Int.lt_add_one_iff] using aux_iff_lem_844 c (m + 1) w

private theorem aux_eq_zero_lem_1084 {m : ℤ} {w : M.W} (h : (fun _ => w) ∈ (c.z'.step (-m)).1) {l : ℤ} (hl : m < l) :
    (c.aux_lem_251.choose l).1 w = 0 :=
  eq_zero_of_i_sup_lem c (P := fun i => i ≤ m) (not_le.2 hl) (c.aux_lem_251.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem aux_eq_lem_2611 (m : ℤ) : auxDef_11928 c m = AuxStruct26.Sub.linearMapDef_4 (c.aux_lem_251.choose m) ⊤ :=
  (c.aux_lem_251.choose_spec.2.2.2.1 m).symm

theorem aux_lem_20990 (m : ℤ) : ∃ π, AuxNs244 c m π := by
  refine ⟨(c.aux_lem_251.choose m).1, fun w => aux_eq_lem_2611 c m ▸ ⟨fun _ => w, trivial, rfl⟩, fun w hw => ?_,
    fun w hw => (aux_iff_lem_640 c m _).2 fun l hl => ?_, fun w hw => (aux_iff_lem_640 c m w).1 hw m le_rfl,
    fun S hS w hw => (c.aux_lem_251.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, aux_sym_6589⟩ := (aux_eq_lem_2611 c m ▸ hw : (fun _ => w) ∈ (AuxStruct26.Sub.linearMapDef_4 _ ⊤).1)
    rw [← congrFun aux_sym_6589 ()]
    exact aux_eq_lem_3930 c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (aux_iff_lem_844 c m w).1 hw l hl, aux_sym_3256 c hl.ne, sub_zero]
    · rw [map_sub, aux_eq_lem_3930, sub_self]

theorem aux_eq_lem_14411 (m : ℤ) : c.z.step (m + 1) ⊓ auxDef_11928 c m = ⊥ := by
  refine eq_bot_iff.2 fun v aux_sym_6589 => (Submodule.mem_bot K).2 (funext fun u => ?_)
  obtain ⟨h₁, -, h₂⟩ := aux_sym_6589
  rw [show v = fun _ => v u from funext fun _ => rfl] at h₁ h₂
  rw [← aux_sym_9832 c (v u)]
  exact Finset.sum_eq_zero fun l _ => (le_or_gt l m).elim ((aux_iff_lem_640 c m _).1 h₁ l) (aux_eq_zero_lem_1084 c h₂)

theorem aux_eq_lem_6435 {m : ℤ} (h : m < -c.R) : auxDef_11928 c m = ⊥ := by
  have h0 : c.aux_lem_251.choose m = 0 := by
    calc c.aux_lem_251.choose m = c.aux_lem_251.choose m * ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R,
        c.aux_lem_251.choose l := by rw [c.aux_lem_251.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l hl =>
          c.aux_lem_251.choose_spec.2.1 m l (by have := (Finset.mem_Icc.1 hl).1; omega)
  rw [aux_eq_lem_2611, h0, AuxStruct26.Sub.aux_sym_7480]

theorem finset_sum_le_lem_139 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ auxDef_11928 c (c.R - i)) : ∑ i ∈ Finset.range N, aux_sym_6360 (Y i) ≤ aux_sym_6360 T := by
  have h_step_29544 : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi =>
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, aux_sym_6360 ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, aux_sym_6360 (Y i) := by
    intro n
    induction n with
    | zero => simp [aux_eq_zero_lem_1398]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi =>
          h_step_29544 n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (aux_eq_lem_14411 c (c.R - n)).le
      have h := aux_eq_lem_14465 (Y n) ((Finset.range n).sup Y)
      rw [hd, aux_eq_zero_lem_1398] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact aux_le_lem_1915 (Finset.sup_le fun i hi => hT i (Finset.mem_range.1 hi))

theorem nnreal_le_lem_52 {x : M.F} {R q : ℕ} (hx : AuxNs2652 x R) (hq : q ≠ 0) (m a : ℤ) :
    auxDef_11928 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [AuxNs2652.aux_lem_27740 hx (c.aux_sym_3811.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [aux_sym_6440.aux_sym_10291 hq']
  congr 1; push_cast; field_simp; ring

theorem aux_sym_6670 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    aux_sym_47 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [aux_sym_9294]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e => hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem AuxNs244.mem_of_matrix_det_lem_7 {𝔟 : AuxNs4727 M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : aux_sym_47 M.W (matrixDef_277 g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : AuxNs244 c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.auxDef_6872 g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have h_step_12730 : (fun _ => κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ => κ i) ∈ ((𝔟.aux_sym_3864 g (2 * c.R + 1) ⊓ aux_sym_3244 fun i' : Fin (2 * c.R + 1) =>
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (aux_sym_271 K _ i)).1 := by
      refine ⟨aux_sym_47 M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' => ((𝔟.b e').aux_sym_254 (matrixDef_277 g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (aux_iff_lem_857 _ _).2 fun i' => ?_
        rw [aux_sym_6670]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [aux_sym_9294, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj => ?_) (by simp)]
        · simp [aux_sym_271, aux_sym_6670]
        · simp [aux_sym_271, show (j : ℕ) ≠ i from fun e => hj (Fin.ext e)]
    have hcell : (fun _ => π (κ i)) ∈ (𝔟.aux_decl_164 g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit => κ i) (fun _ => π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) h_step_12730
    have h_step_19063 : (fun _ => π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.aux_decl_164 g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, h_step_19063⟩)
  · have hm := hπ.mem (κ i)
    rw [aux_eq_lem_6435 c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

theorem finset_sum_eq_lem_128 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem sum_eq_lem_202 (k : ℕ) : ∑ i ∈ Finset.range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem aux_eq_lem_12851 (hx : AuxNs2652 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

private theorem finset_sum_mem_lem_39 (hx : AuxNs2652 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, (N - i : ℝ) * aux_sym_6360 (x.step (R - i)) =
      (aux_sym_2804 x ^ 2 + (2 * (N - R) + 1) * x.aux_sym_181 + (N - R) * (N - R + 1) * M.aux_sym_127) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, aux_sym_6360 (x.step (R - (2 * R + i : ℕ))) = M.aux_sym_127 := fun i => by
    rw [aux_eq_lem_12851 hx (by push_cast; linarith), aux_eq_lem_930]; simp
  have h_step_47938 := hx.aux_sym_5814
  have h_step_14260 := hx.aux_sym_9005
  set A := ∑ i ∈ Finset.range (2 * R), aux_sym_6360 (x.step (R - i))
  set B := ∑ i ∈ Finset.range (2 * R), (i : ℝ) * aux_sym_6360 (x.step (R - i))
  have h1 : ∑ i ∈ Finset.range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * aux_sym_6360 (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * R), (2 * ((R : ℝ) - i) - 1) * aux_sym_6360 (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      aux_sym_6360 (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.aux_sym_127 := by
    simp only [htop]
    rw [← Finset.sum_mul, ← sum_eq_lem_202 k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [Finset.sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * h_step_47938 + (-1 / 2 : ℝ) * (h_step_14260 + h2)

theorem sum_eq_lem_900 (hx : AuxNs2652 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, aux_sym_6360 (x.step (R - i)) = x.aux_sym_181 + (N - R) * M.aux_sym_127 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * aux_sym_6360 (x.step (R - i)) =
      (aux_sym_2804 x ^ 2 + (2 * (N - R) + 1) * x.aux_sym_181 + (N - R) * (N - R + 1) * M.aux_sym_127) / 2 := by
  refine ⟨?_, finset_sum_mem_lem_39 hx hN⟩
  have h1 := finset_sum_mem_lem_39 hx (N := N + 1) (by omega)
  have h0 := finset_sum_mem_lem_39 hx hN
  have hN' : aux_sym_6360 (x.step (R - N)) = M.aux_sym_127 := by
    have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
    rw [aux_eq_lem_12851 hx (by linarith), aux_eq_lem_930]; simp
  have hs := finset_sum_eq_lem_128 (fun i => aux_sym_6360 (x.step (R - i))) (N + 1)
  rw [Finset.sum_range_succ (fun d => ∑ i ∈ Finset.range (d + 1), aux_sym_6360 (x.step (R - i))) N, finset_sum_eq_lem_128,
    Finset.sum_range_succ (fun i => aux_sym_6360 (x.step (R - i))) N, hN'] at hs
  push_cast at h1 hs
  linarith

theorem finset_sum_le_lem_40 (hx : AuxNs2652 x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), aux_sym_6360 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.aux_sym_127 - (n + 1) * aux_sym_1256.aux_decl_680 x a + aux_sym_1256.aux_decl_620 x a := by
  obtain rfl : a = R - s := by linarith
  rw [finset_sum_eq_lem_128 (fun i => aux_sym_6360 (x.step (R - s - i))) (n + 1)]
  have hb := finset_sum_mem_lem_39 hx (N := s + (n + 1)) (by omega)
  rw [Finset.sum_range_add] at hb
  have ht : ∀ i ∈ Finset.range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * aux_sym_6360 (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * aux_sym_6360 (x.step (R - s - i)) := fun i _ => by
    push_cast; ring_nf
  rw [Finset.sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ Finset.range s, (((s + (n + 1) : ℕ) : ℝ) - i) * aux_sym_6360 (x.step (R - i)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, aux_sym_1256.aux_decl_680, aux_sym_1256.aux_decl_620]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end AuxNs5490
end aux_sym_4249.aux_sym_10033
