module

public import Proofs.Measure.MeasurePolyFilter
public import Proofs.LinearMap.LinearMapTendstoEventuallyIff
import Proofs.Measure.MeasurableMeasureIntegrable25

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_decl_375 (f : M.toAuxStruct26.subalgebraDef_25) : M.Sub Unit := AuxStruct26.Sub.linearMapDef_4 f ⊤
def Stab (f : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub Unit) : Prop := S.linearMapDef_4 f ≤ S
theorem aux_eq_lem_3998 (u : M.toAuxStruct26.subalgebraDef_25ˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := M) (S.linearMapDef_4 u.1) = aux_sym_3844.aux_sym_6360 S := by
  obtain ⟨φ, hφ, h⟩ := aux_sym_3844.aux_eq_lem_6104 u
  rw [← h, hφ ι S]
theorem aux_eq_lem_9329 (u : M.toAuxStruct26.subalgebraDef_25ˣ) : ∃ φ : M.toAuxStruct26.Hom M.toAuxStruct26,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.linearMapDef_4 u.1 := AuxStruct26.aux_eq_lem_6104 u
def auxDef_13733 (u : M.toAuxStruct26.subalgebraDef_25ˣ) : M.toAuxStruct26.Hom M.toAuxStruct26 := (aux_eq_lem_9329 u).choose
theorem aux_lem_5764 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (auxDef_13733 u).app ι S = S.linearMapDef_4 u.1 :=
  (aux_eq_lem_9329 u).choose_spec ι S
theorem aux_eq_lem_9836 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (S : M.Sub Unit) : aux_sym_3844.aux_sym_6360 (M := M) ((auxDef_13733 u).app Unit S) = aux_sym_3844.aux_sym_6360 S := by
  rw [aux_lem_5764, aux_eq_lem_3998]
def aux_decl_795 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) : M.F := aux_sym_3844.aux_decl_926 (auxDef_13733 u) (aux_eq_lem_9836 u) x
theorem aux_eq_lem_7525 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) (a : ℝ) : (aux_decl_795 u x).step a = (x.step a).linearMapDef_4 u.1 :=
  aux_lem_5764 u Unit _
theorem aux_eq_lem_9250 (u u' : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) : aux_decl_795 (u * u') x = aux_decl_795 u (aux_decl_795 u' x) :=
  aux_sym_6440.ext (funext fun a => by simp only [aux_eq_lem_7525, Units.val_mul, AuxStruct26.Sub.aux_eq_lem_2636])
theorem aux_eq_lem_14028 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x y : M.F) : aux_decl_795 u (x ⊞₂ y) = aux_decl_795 u x ⊞₂ aux_decl_795 u y := aux_sym_3844.aux_sym_1736 _ _ x y
theorem eq_of_nnreal_lem_425 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (c : ℝ≥0) (x : M.F) : aux_decl_795 u (c • x) = c • aux_decl_795 u x := aux_sym_3844.aux_sym_10195 _ _ c x
theorem aux_eq_lem_12867 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x y : M.F) : aux_sym_6129 (aux_decl_795 u x) (aux_decl_795 u y) = aux_sym_6129 x y := aux_sym_3844.aux_eq_lem_15852 _ _ x y
theorem aux_eq_lem_9383 {u : M.toAuxStruct26.subalgebraDef_25ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : aux_decl_795 u x = x :=
  aux_sym_6440.ext (funext fun a => (aux_eq_lem_7525 u x a).trans (aux_sym_3844.aux_eq_lem_8229 (h a) (aux_eq_lem_3998 u _).ge))

section Calculus
variable {e f g : M.toAuxStruct26.subalgebraDef_25} {S : M.Sub Unit}
theorem aux_eq_lem_10447 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (f * g) = (aux_decl_375 g).linearMapDef_4 f := AuxStruct26.Sub.aux_eq_lem_2636 f g ⊤
theorem aux_le_lem_7329 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (f * g) ≤ aux_decl_375 f := AuxStruct26.Sub.aux_le_lem_6203 f g
theorem aux_le_lem_3062 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (f + g) ≤ aux_decl_375 f ⊔ aux_decl_375 g := AuxStruct26.Sub.aux_le_lem_6401 f g ⊤
theorem aux_iff_lem_715 : aux_decl_375 f = ⊥ ↔ f = 0 := AuxStruct26.Sub.aux_iff_lem_1954
theorem aux_iff_lem_514 (he : e * e = e) : aux_decl_375 f ≤ aux_decl_375 e ↔ e * f = f := AuxStruct26.Sub.aux_iff_lem_1750 he
theorem aux_le_lem_3203 (f : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub Unit) : S.linearMapDef_4 f ≤ aux_decl_375 f := AuxStruct26.Sub.aux_le_lem_3456 f le_top
theorem aux_lem_28019 (f : M.toAuxStruct26.subalgebraDef_25) : aux_sym_3844.aux_sym_6360 (aux_decl_375 f) = aux_sym_3844.aux_sym_332 f := rfl

theorem Stab.aux_sym_256 (S : M.Sub Unit) : Stab 0 S := (AuxStruct26.Sub.aux_sym_7480 S).trans_le bot_le
theorem Stab.aux_sym_62 (S : M.Sub Unit) : Stab 1 S := (AuxStruct26.Sub.aux_eq_lem_13938 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (AuxStruct26.Sub.aux_eq_lem_2636 f g S).trans_le ((AuxStruct26.Sub.aux_le_lem_3456 f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (AuxStruct26.Sub.aux_le_lem_6401 f g S).trans (sup_le hf hg)
theorem Stab.aux_sym_60 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (AuxStruct26.Sub.aux_le_lem_7720 f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (AuxStruct26.Sub.aux_le_lem_2718 c f S).trans hf
theorem Stab.aux_sym_39 {J : Type*} {s : Finset J} {a : J → M.toAuxStruct26.subalgebraDef_25} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := AuxStruct26.Sub.sum_le_of_finset_lem_125 h

theorem eq_zero_of_tendsto_eventually_lem_2 {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, aux_sym_3844.aux_sym_332 f ≤ r n) : f = 0 :=
  aux_sym_3844.aux_iff_lem_1685.1 (le_antisymm (ge_of_tendsto hr h) (aux_sym_3844.aux_le_lem_4858 f))
end Calculus

structure AuxStruct56 (M : aux_sym_3844.{0} K) where
  π : ℤ → M.toAuxStruct26.subalgebraDef_25
  idem : ∀ i, π i * π i = π i
  aux_sym_8686 : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, aux_decl_375 (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * aux_sym_3844.aux_sym_6360 (aux_decl_375 (π i))
namespace AuxStruct56
variable (G : AuxStruct56 M)
def aux_decl_218 (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, aux_decl_375 (G.π l)
def aux_sym_117 (i : ℤ) : M.Sub Unit := ⨆ l < i, aux_decl_375 (G.π l)
def AuxNs1071 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem aux_eq_lem_7251 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.aux_sym_8686 i j h]

theorem sum_eq_of_finset_lem_19 (a : ℤ → M.toAuxStruct26.subalgebraDef_25) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.aux_sym_8686 j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_eq_of_finset_lem_41 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_eq_of_finset_lem_19 1 hi

theorem sum_eq_of_finset_lem_103 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_eq_of_finset_lem_41 (h hi)

theorem tendsto_nhds_mem_lem_8 : Tendsto (fun s : Finset ℤ => aux_sym_3844.aux_sym_332 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.sum_eq_of_finset_lem_103 subset_rfl
  have mono : Monotone fun s : Finset ℤ => aux_decl_375 (∑ i ∈ s, G.π i) := fun s t h =>
    (aux_iff_lem_514 (idem t)).2 (G.sum_eq_of_finset_lem_103 h)
  have top : ⨆ s : Finset ℤ, aux_decl_375 (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (aux_sym_7861.tendsto_nhds_lem_146 mono).const_sub M.aux_sym_127
  rw [top, aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_sym_127, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (aux_sym_3844.aux_eq_lem_8074 (AuxStruct26.Sub.aux_lem_18872 (idem s))).symm

theorem aux_lem_21363 : Summable fun i : ℤ => aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (aux_sym_3844.aux_le_lem_9167 _)]
  exact le_mul_of_one_le_left (aux_sym_3844.aux_le_lem_9167 _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem aux_lem_2817 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.aux_lem_21363.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (aux_sym_3844.aux_le_lem_9167 _)

theorem i_sup_eq_lem_30 (f : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 f = ⨆ i, aux_decl_375 (f * G.π i) := by
  simp only [aux_eq_lem_10447, ← aux_sym_3844.i_sup_eq_lem_75, G.total]
  rfl

theorem aux_eq_lem_1357 {f g : M.toAuxStruct26.subalgebraDef_25} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← aux_iff_lem_715, G.i_sup_eq_lem_30]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, aux_iff_lem_715]

theorem aux_eq_lem_1455 {f g : M.toAuxStruct26.subalgebraDef_25} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (eq_zero_of_tendsto_eventually_lem_2 G.tendsto_nhds_mem_lem_8 (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (aux_sym_3844.aux_le_lem_6613 _ _).1

theorem aux_lem_233 (a : ℤ → M.toAuxStruct26.subalgebraDef_25) : ∃ u : M.toAuxStruct26.subalgebraDef_25, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := aux_sym_3844.tendsto_nhds_mem_lem_4 (fun i => a i * G.π i)
    (G.aux_lem_21363.of_nonneg_of_le (fun _ => aux_sym_3844.aux_le_lem_4858 _) fun i => (aux_sym_3844.aux_le_lem_6613 _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (eq_zero_of_tendsto_eventually_lem_2 hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sum_eq_of_finset_lem_19 a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (aux_sym_3844.aux_le_lem_6613 _ _).1

def aux_sym_262 (f : ℤ → K) : M.toAuxStruct26.subalgebraDef_25 := (G.aux_lem_233 fun i => f i • 1).choose
theorem aux_eq_lem_16435 (f : ℤ → K) (i : ℤ) : G.aux_sym_262 f * G.π i = f i • G.π i := by
  rw [aux_sym_262, (G.aux_lem_233 fun i => f i • 1).choose_spec i, smul_one_mul]
theorem aux_eq_lem_7838 (f : ℤ → K) (i : ℤ) : G.π i * G.aux_sym_262 f = f i • G.π i := G.aux_eq_lem_1357 fun j => by
  rw [mul_assoc, aux_eq_lem_16435, mul_smul_comm, smul_mul_assoc, aux_eq_lem_7251]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem aux_sym_1490 (f g : ℤ → K) : G.aux_sym_262 (f * g) = G.aux_sym_262 f * G.aux_sym_262 g := G.aux_eq_lem_1357 fun i => by
  rw [mul_assoc, aux_eq_lem_16435, aux_eq_lem_16435, mul_smul_comm, aux_eq_lem_16435, smul_smul, Pi.mul_apply, mul_comm]
theorem aux_sym_3092 (f g : ℤ → K) : G.aux_sym_262 (f + g) = G.aux_sym_262 f + G.aux_sym_262 g := G.aux_eq_lem_1357 fun i => by
  rw [add_mul, aux_eq_lem_16435, aux_eq_lem_16435, aux_eq_lem_16435, Pi.add_apply, add_smul]
theorem aux_eq_lem_13710 (c : K) (f : ℤ → K) : G.aux_sym_262 (c • f) = c • G.aux_sym_262 f := G.aux_eq_lem_1357 fun i => by
  rw [smul_mul_assoc, aux_eq_lem_16435, aux_eq_lem_16435, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem aux_eq_lem_3361 : G.aux_sym_262 1 = 1 := G.aux_eq_lem_1357 fun i => by rw [aux_eq_lem_16435, Pi.one_apply, one_smul, one_mul]

theorem aux_lem_25929 {f : M.toAuxStruct26.subalgebraDef_25} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine aux_sym_3844.le_of_tendsto_eventually_lem_6 (l := atTop) (T := fun s => aux_decl_375 ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_9167 _) (fun s => ?_)
      (by simpa using G.tendsto_nhds_mem_lem_8.add G.tendsto_nhds_mem_lem_8)
    exact (aux_sym_3844.aux_le_lem_8422 _ _).trans (add_le_add (aux_sym_3844.aux_le_lem_6613 _ _).1 (aux_sym_3844.aux_le_lem_6613 _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.aux_sym_39 fun j _ => Stab.aux_sym_39 fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (AuxStruct26.Sub.aux_le_lem_6401 _ _ S).trans (sup_le_sup block (aux_le_lem_3203 _ S))

theorem aux_lem_17323 {f : M.toAuxStruct26.subalgebraDef_25} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_step_34164 : ∀ i, Stab (G.π i) S) : Stab f S := G.aux_lem_25929 h

theorem aux_lem_17870 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.aux_sym_262 f) S :=
  G.aux_lem_25929 fun i j => by rw [aux_eq_lem_7838]; exact ((hS i).smul _).mul (hS j)

def aux_sym_297 (s : Set ℤ) : M.toAuxStruct26.subalgebraDef_25 := G.aux_sym_262 (s.indicator 1)

open Classical in
theorem aux_eq_lem_15655 (s : Set ℤ) (i : ℤ) : G.aux_sym_297 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [aux_sym_297, aux_eq_lem_16435, Set.indicator_apply]
  split_ifs <;> simp

theorem aux_eq_lem_1168 (s t : Set ℤ) : G.aux_sym_297 s * G.aux_sym_297 t = G.aux_sym_297 (s ∩ t) := by rw [aux_sym_297, aux_sym_297, aux_sym_297, ← aux_sym_1490, Set.inter_indicator_one]
theorem aux_sym_617 (s : Set ℤ) : G.aux_sym_297 s * G.aux_sym_297 s = G.aux_sym_297 s := by rw [aux_eq_lem_1168, Set.inter_self]
theorem aux_eq_lem_10582 (s : Set ℤ) : 1 - G.aux_sym_297 s = G.aux_sym_297 sᶜ := by
  rw [sub_eq_iff_eq_add, aux_sym_297, aux_sym_297, ← aux_sym_3092, Set.indicator_compl_add_self, aux_eq_lem_3361]
theorem aux_eq_lem_14439 (i : ℤ) : G.aux_sym_297 {i} = G.π i := G.aux_eq_lem_1357 fun j => by
  rw [aux_eq_lem_15655, aux_eq_lem_7251]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem aux_eq_lem_9134 (i : ℤ) : G.aux_sym_297 (Set.Ici i) - G.aux_sym_297 (Set.Ici (i + 1)) = G.π i := by
  rw [← G.aux_eq_lem_14439, sub_eq_iff_eq_add, aux_sym_297, aux_sym_297, aux_sym_297, ← aux_sym_3092, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem i_sup_eq_lem_46 (f : M.toAuxStruct26.subalgebraDef_25) (s : Set ℤ) : (aux_decl_375 (G.aux_sym_297 s)).linearMapDef_4 f = ⨆ l ∈ s, aux_decl_375 (f * G.π l) := by
  rw [← aux_eq_lem_10447, G.i_sup_eq_lem_30]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, aux_eq_lem_15655]
  split_ifs with h <;> simp [h, aux_iff_lem_715]

theorem aux_eq_lem_16413 (s : Set ℤ) : aux_decl_375 (G.aux_sym_297 s) = ⨆ l ∈ s, aux_decl_375 (G.π l) := by
  simpa only [AuxStruct26.Sub.aux_eq_lem_13938, one_mul] using G.i_sup_eq_lem_46 1 s
theorem aux_eq_lem_6705 (i : ℤ) : G.aux_decl_218 i = aux_decl_375 (G.aux_sym_297 (Set.Ici i)) := (G.aux_eq_lem_16413 _).symm
theorem aux_eq_lem_67 (i : ℤ) : G.aux_sym_117 i = aux_decl_375 (G.aux_sym_297 (Set.Iio i)) := (G.aux_eq_lem_16413 _).symm
theorem aux_lem_16256 : Antitone G.aux_decl_218 := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem aux_mono_lem_3 : Monotone G.aux_sym_117 := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem aux_le_lem_8385 {i l : ℤ} (h : i ≤ l) : aux_decl_375 (G.π l) ≤ G.aux_decl_218 i := le_iSup₂_of_le l h le_rfl
theorem aux_le_lem_8084 {i l : ℤ} (h : l < i) : aux_decl_375 (G.π l) ≤ G.aux_sym_117 i := le_iSup₂_of_le l h le_rfl

theorem aux_lem_330 (i : ℤ) : IsCompl (G.aux_decl_218 i) (G.aux_sym_117 i) := by
  rw [aux_eq_lem_6705, aux_eq_lem_67, ← Set.compl_Ici, ← aux_eq_lem_10582]
  exact AuxStruct26.Sub.aux_lem_18872 (G.aux_sym_617 _)

theorem i_sup_eq_lem_32 (f : M.toAuxStruct26.subalgebraDef_25) (i : ℤ) : (G.aux_decl_218 i).linearMapDef_4 f = ⨆ l ≥ i, aux_decl_375 (f * G.π l) := by
  rw [aux_eq_lem_6705, i_sup_eq_lem_46]
  rfl
theorem i_sup_lt_lem_5 (f : M.toAuxStruct26.subalgebraDef_25) (i : ℤ) : (G.aux_sym_117 i).linearMapDef_4 f = ⨆ l < i, aux_decl_375 (f * G.π l) := by
  rw [aux_eq_lem_67, i_sup_eq_lem_46]
  rfl

theorem aux_iff_lem_1086 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.aux_decl_218 i ⊔ S ⊓ G.aux_sym_117 i := by
  have cut : ∀ i, Stab (G.aux_sym_297 (Set.Ici i)) S ↔ S = S ⊓ G.aux_decl_218 i ⊔ S ⊓ G.aux_sym_117 i := fun i => by
    rw [aux_eq_lem_6705, aux_eq_lem_67, ← Set.compl_Ici, ← aux_eq_lem_10582]
    exact AuxStruct26.aux_iff_lem_872 (G.aux_sym_617 _) S
  simp only [← cut]
  exact ⟨fun h i => G.aux_lem_17870 h _, fun h i => G.aux_eq_lem_9134 i ▸ (h i).aux_sym_60 (h (i + 1))⟩

def aux_decl_442 : AuxStruct56 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  aux_sym_8686 i j h := G.aux_sym_8686 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.aux_lem_2817 1).comp_injective inj

theorem aux_eq_lem_6329 (i : ℤ) : G.aux_decl_442.aux_decl_218 i = G.aux_sym_117 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.aux_le_lem_8084 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [aux_decl_442]))

theorem indicator_sum_le_lem_2 (s : Set ℤ) : aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.aux_sym_297 s)) ≤ ∑' l, s.indicator (fun l => aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, aux_decl_375 (G.π l)) = s.indicator (fun l => aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_zero_lem_1398]
  rw [aux_eq_lem_16413, ← aux_sym_3844.aux_eq_lem_4150, ← tsum_congr val]
  exact aux_sym_7861.i_sup_sum_le_lem ((G.aux_lem_21363.indicator s).congr fun l => (val l).symm)

theorem tendsto_nhds_lem_244 : Tendsto (fun n : ℕ => (n : ℝ) * aux_sym_3844.aux_sym_6360 (G.aux_decl_218 n)) atTop (𝓝 0) := by
  let c := fun l => aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (aux_sym_3844.aux_le_lem_9167 _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (aux_sym_3844.aux_le_lem_9167 _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (aux_sym_3844.aux_le_lem_9167 _)) (fun n => ?_) lim
  rw [tsum_mul_left, aux_eq_lem_6705]
  exact mul_le_mul_of_nonneg_left (G.indicator_sum_le_lem_2 _) n.cast_nonneg

theorem i_sup_eq_lem_58 : ⨆ i, G.aux_decl_218 i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.aux_le_lem_8385 le_rfl))

theorem i_inf_eq_lem_24 : ⨅ i, G.aux_decl_218 i = ⊥ := by
  refine aux_sym_7861.aux_eq_lem_16269 (ge_of_tendsto G.tendsto_nhds_lem_244 ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (aux_sym_3844.aux_le_lem_1915 (iInf_le _ _)).trans (le_mul_of_one_le_left (aux_sym_3844.aux_le_lem_9167 _) (by exact_mod_cast hn))

private theorem integrable_lem_96 : IntegrableOn (fun a : ℝ => a * aux_sym_3844.aux_sym_6360 (G.aux_decl_218 ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrable_of_ennreal_indicator_lem (fun l => aux_sym_3844.aux_le_lem_9167 (aux_decl_375 (G.π l))) (G.aux_lem_2817 (1 / 2))
    (fun a b h => aux_sym_3844.aux_le_lem_1915 (G.aux_lem_16256 (Int.ceil_mono (by linarith)))) (fun _ => aux_sym_3844.aux_le_lem_9167 _) fun a _ => ?_
  rw [aux_eq_lem_6705]
  refine (ENNReal.ofReal_le_ofReal (G.indicator_sum_le_lem_2 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => aux_sym_3844.aux_le_lem_9167 _) _)
    (G.aux_lem_21363.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem aux_lem_2119 : AuxNs639 fun a : ℝ => G.aux_decl_218 ⌈a - 1 / 2⌉ where
  anti a b h := G.aux_lem_16256 (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.aux_lem_16256 (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.aux_lem_16256 (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.i_sup_eq_lem_58.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.i_inf_eq_lem_24.le)
  integrable_fld := G.integrable_lem_96
  integrable_fld_2 := by
    have rev : IntegrableOn (fun a : ℝ => -a * aux_sym_3844.aux_sym_6360 (G.aux_decl_442.aux_decl_218 ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * aux_sym_3844.aux_sym_6360 (G.aux_decl_442.aux_decl_218 ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.aux_decl_442.integrable_lem_96)
    have anti : Antitone fun a : ℝ => val (G.aux_decl_218 ⌈a - 1 / 2⌉) := fun a b h =>
      aux_sym_3844.aux_le_lem_1915 (G.aux_lem_16256 (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [aux_sym_3844.aux_sym_10508, aux_sym_3844.aux_eq_lem_4150, sub_eq_of_eq_add' (aux_sym_3844.aux_eq_lem_8074 (G.aux_lem_330 _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (aux_sym_3844.aux_le_lem_9167 _), aux_eq_lem_6329]
    refine mul_le_mul_of_nonneg_left (aux_sym_3844.aux_le_lem_1915 (G.aux_mono_lem_3 ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem aux_lem_11076 : AuxNs639 fun a : ℝ => G.aux_sym_117 (-⌈a - 1 / 2⌉) := by simpa only [aux_eq_lem_6329] using G.aux_decl_442.aux_lem_2119
def aux_decl_88 : M.F := G.aux_lem_2119.aux_sym_4638
def w' : M.F := G.aux_lem_11076.aux_sym_4638
theorem aux_eq_lem_7741 (a : ℝ) : G.aux_decl_88.step a = G.aux_decl_218 ⌈a - 1 / 2⌉ := rfl
theorem aux_eq_lem_5118 (a : ℝ) : G.w'.step a = G.aux_sym_117 (-⌈a - 1 / 2⌉) := rfl

theorem aux_lem_14833 : aux_sym_6440.aux_sym_9799 G.aux_decl_88 G.w' := by
  refine aux_sym_6440.aux_lem_25392 ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [aux_eq_lem_7741, aux_eq_lem_5118, this, neg_neg]
  exact G.aux_lem_330 _

theorem aux_iff_lem_110 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 G.aux_decl_88 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [aux_iff_lem_1086]
  constructor
  · intro h i
    refine le_antisymm ((G.aux_lem_14833.i_sup_eq_lem_43 h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [aux_eq_lem_7741, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.aux_mono_lem_3 ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.aux_lem_14833.aux_iff_lem_110 S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.aux_mono_lem_3 ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem AuxNs1071.aux_eq_lem_4952 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) {i : ℤ} (hi : n ≤ i) : G.aux_decl_218 i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (aux_iff_lem_715.2 (h l (.inr (hi.trans hl)))).le)
theorem AuxNs1071.aux_eq_lem_13067 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) {i : ℤ} (hi : i ≤ -n) : G.aux_sym_117 i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (aux_iff_lem_715.2 (h l (.inl (hl.trans_le hi)))).le)
theorem AuxNs1071.aux_eq_lem_14131 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) {i : ℤ} (hi : i ≤ -n) : G.aux_decl_218 i = ⊤ := by
  rw [← (G.aux_lem_330 i).sup_eq_top, h.aux_eq_lem_13067 hi, sup_bot_eq]

theorem AuxNs1071.aux_lem_5670 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) (m : ℕ) : AuxNs2652 (((2 * m : ℕ) : ℝ≥0) • G.aux_decl_88) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using AuxNs2652.aux_sym_256
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.aux_decl_88).step a = G.aux_decl_218 ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [aux_sym_6440.aux_sym_10291 (by positivity), aux_eq_lem_7741]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [AuxNs2652, step]
  refine ⟨fun a => congrArg G.aux_decl_218 (eq_of_forall_ge_iff fun k => ?_), h.aux_eq_lem_14131 ?_, h.aux_eq_lem_4952 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem aux_le_lem_9777 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem aux_eq_lem_234 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, aux_le_lem_9777 mul, aux_le_lem_9777 mul]
  split_ifs <;> first | omega | simp

private theorem aux_eq_zero_lem_788 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem aux_lem_292 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toAuxStruct26.subalgebraDef_25, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, aux_decl_375 (e i) = A i) ∧ ∀ i, aux_decl_375 (1 - e i) = C i := by
  choose e idem h_step_14543 imC using fun i => AuxStruct26.aux_eq_lem_443 (h i)
  refine ⟨e, fun i j => ?_, h_step_14543, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (aux_iff_lem_514 (idem i)).1 ((h_step_14543 j).trans_le ((hA hij).trans (h_step_14543 i).ge))
  · have := (aux_iff_lem_514 (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem i_sup_le_of_tendsto_nhds_lem {e : ℤ → M.toAuxStruct26.subalgebraDef_25} (small : Tendsto (fun k => aux_sym_3844.aux_sym_6360 (aux_decl_375 (e k))) atTop (𝓝 0))
    (i : ℤ) : aux_decl_375 (e i) ≤ ⨆ l ≥ i, aux_decl_375 (e l - e (l + 1)) := by
  refine aux_sym_3844.le_of_tendsto_eventually_lem_6 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := aux_le_lem_3062 (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => aux_decl_375 (e l - e (l + 1))) k hk) _)

theorem eq_of_i_inf_i_sup_lem {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (aux_sym_3844.aux_sym_6360 (A i) - aux_sym_3844.aux_sym_6360 (A (i + 1)))) :
    ∃ G : AuxStruct56 M, (∀ i, G.aux_decl_218 i = A i) ∧ ∀ i, G.aux_sym_117 i = C i := by
  obtain ⟨e, mul, h_step_14543, imC⟩ := aux_lem_292 hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_step_48175 := fun i => (aux_eq_lem_234 mul i i).trans (ite_eq_left rfl)
  have h_step_33518 : ∀ i, aux_sym_3844.aux_sym_6360 (aux_decl_375 (e i - e (i + 1))) = aux_sym_3844.aux_sym_6360 (A i) - aux_sym_3844.aux_sym_6360 (A (i + 1)) := fun i => by
    have := aux_sym_3844.aux_eq_lem_11396 (h_step_48175 i) (idem (i + 1)) (aux_eq_zero_lem_788 mul i)
      ((aux_le_lem_9777 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← h_step_14543 i, ← h_step_14543 (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, aux_decl_375 (e l - e (l + 1)) := fun i => (h_step_14543 i).ge.trans <| i_sup_le_of_tendsto_nhds_lem
    (by simpa only [bot, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_zero_lem_1398, h_step_14543] using aux_sym_7861.tendsto_nhds_lem_204 hA) i
  let G : AuxStruct56 M := ⟨fun i => e i - e (i + 1), h_step_48175, fun i j hij => (aux_eq_lem_234 mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [h_step_33518] using sq⟩
  have ge : ∀ i, G.aux_decl_218 i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((aux_iff_lem_514 (idem i)).2 ((aux_le_lem_9777 mul i l).trans (ite_eq_left hl))).trans (h_step_14543 i).le) (le i)
  refine ⟨G, ge, fun i => aux_sym_3844.aux_eq_lem_8229 (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((aux_iff_lem_514 (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (aux_le_lem_9777 mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [aux_sym_3844.aux_eq_lem_8074 (h i), aux_sym_3844.aux_eq_lem_8074 (ge i ▸ G.aux_lem_330 i)]
end AuxStruct56

theorem aux_lem_31239 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : AuxStruct56 M,
    (∀ i : ℤ, G.aux_decl_218 i = n.step (i * δ)) ∧ (∀ i : ℤ, n.aux_decl_3 {i * δ} = 0 → G.aux_sym_117 i = n'.step (-(i * δ))) ∧
      ∀ S, aux_sym_6440.AuxNs6352 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := AuxStruct56.eq_of_i_inf_i_sup_lem (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.i_sup_mem_lem_5 _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.aux_lem_28015 hδ)
  refine ⟨G, ge, fun i hi => aux_sym_3844.aux_eq_lem_8229 ?_ ?_, fun S hS => (G.aux_iff_lem_1086 S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [aux_sym_3844.aux_eq_lem_8074 (h.aux_lem_330 hi), aux_sym_3844.aux_eq_lem_8074 (ge i ▸ G.aux_lem_330 i)]
  · rw [ge, lt]
    exact h.i_sup_eq_lem_43 hS _
end aux_sym_4249.aux_sym_1256
