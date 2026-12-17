module

public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2
import Proofs.Measure.MeasurableMeasureIntegrable106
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
  obtain ⟨φ, hφ, happ⟩ := aux_sym_3844.aux_eq_lem_6104 u; rw [← happ]; exact hφ ι S
theorem aux_eq_lem_9329 (u : M.toAuxStruct26.subalgebraDef_25ˣ) : ∃ φ : M.toAuxStruct26.Hom M.toAuxStruct26,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.linearMapDef_4 u.1 := by
  obtain ⟨φ, -, happ⟩ := aux_sym_3844.aux_eq_lem_6104 u; exact ⟨φ, fun ι _ S => happ ι S⟩
def auxDef_13733 (u : M.toAuxStruct26.subalgebraDef_25ˣ) : M.toAuxStruct26.Hom M.toAuxStruct26 := (aux_eq_lem_9329 u).choose
theorem aux_lem_5764 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (auxDef_13733 u).app ι S =
    S.linearMapDef_4 u.1 := (aux_eq_lem_9329 u).choose_spec ι S
theorem aux_eq_lem_9836 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (S : M.Sub Unit) : aux_sym_3844.aux_sym_6360 (M := M) ((auxDef_13733 u).app Unit S)
    = aux_sym_3844.aux_sym_6360 S := by
  rw [aux_lem_5764]; exact aux_eq_lem_3998 u S
def aux_decl_795 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) : M.F := aux_sym_3844.aux_decl_926 (auxDef_13733 u) (aux_eq_lem_9836 u) x
theorem aux_eq_lem_7525 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) (a : ℝ) : (aux_decl_795 u x).step a = (x.step a).linearMapDef_4
    u.1 := aux_lem_5764 u Unit (x.step a)
theorem aux_eq_lem_9250 (u u' : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) : aux_decl_795 (u * u') x = aux_decl_795 u (aux_decl_795 u' x) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_eq_lem_7525, aux_eq_lem_7525, aux_eq_lem_7525, Units.val_mul, AuxStruct26.Sub.aux_eq_lem_2636]
theorem aux_eq_lem_14028 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x y : M.F) : aux_decl_795 u (x ⊞₂ y) = aux_decl_795 u x ⊞₂ aux_decl_795 u y :=
  aux_sym_3844.aux_sym_1736 _ _ x y
theorem eq_of_nnreal_lem_425 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (c : ℝ≥0) (x : M.F) : aux_decl_795 u (c • x) = c • aux_decl_795 u x :=
  aux_sym_3844.aux_sym_10195 _ _ c x
theorem aux_eq_lem_12867 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x y : M.F) : aux_sym_6129 (aux_decl_795 u x) (aux_decl_795 u y) = aux_sym_6129 x y :=
  aux_eq_lem_12199 (aux_sym_3844.aux_lem_16599 _ _) (aux_sym_3844.aux_eq_zero_lem_1355 _ _) x y
theorem aux_eq_lem_9383 {u : M.toAuxStruct26.subalgebraDef_25ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : aux_decl_795 u x = x := by
  refine aux_sym_6440.ext (funext fun a => ?_); rw [aux_eq_lem_7525]
  exact aux_sym_3844.aux_eq_lem_8229 (h a) (aux_eq_lem_3998 u _).ge
section Calculus
variable {e f g : M.toAuxStruct26.subalgebraDef_25} {S : M.Sub Unit}
theorem aux_eq_lem_10447 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (f * g) = (aux_decl_375 g).linearMapDef_4 f := AuxStruct26.Sub.aux_eq_lem_2636 f g ⊤
theorem aux_le_lem_7329 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (f * g) ≤ aux_decl_375 f := AuxStruct26.Sub.aux_le_lem_6203 f g
theorem aux_le_lem_3062 (f g : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (f + g) ≤ aux_decl_375 f ⊔ aux_decl_375 g := AuxStruct26.Sub.aux_le_lem_6401 f g ⊤
theorem aux_iff_lem_715 : aux_decl_375 f = ⊥ ↔ f = 0 := AuxStruct26.Sub.aux_iff_lem_1954
theorem aux_iff_lem_514 (he : e * e = e) : aux_decl_375 f ≤ aux_decl_375 e ↔ e * f = f := AuxStruct26.Sub.aux_iff_lem_1750 he
theorem aux_le_lem_3203 (f : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub Unit) : S.linearMapDef_4 f ≤ aux_decl_375 f :=
  AuxStruct26.Sub.aux_le_lem_3456 f le_top
theorem aux_lem_28019 (f : M.toAuxStruct26.subalgebraDef_25) : aux_sym_3844.aux_sym_6360 (aux_decl_375 f) = aux_sym_3844.aux_sym_332 f := rfl
theorem Stab.aux_sym_256 (S : M.Sub Unit) : Stab 0 S := (AuxStruct26.Sub.aux_sym_7480 S).trans_le bot_le
theorem Stab.aux_sym_62 (S : M.Sub Unit) : Stab 1 S := (AuxStruct26.Sub.aux_eq_lem_13938 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (AuxStruct26.Sub.aux_eq_lem_2636 f g S).trans_le ((AuxStruct26.Sub.aux_le_lem_3456 f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (AuxStruct26.Sub.aux_le_lem_6401 f g S).trans (sup_le hf hg)
theorem Stab.aux_sym_60 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (AuxStruct26.Sub.aux_le_lem_7720 f g S).trans (sup_le hf hg)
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
  · subst h; exact G.idem i
  · exact G.aux_sym_8686 i j h
theorem sum_eq_of_finset_lem_19 (a : ℤ → M.toAuxStruct26.subalgebraDef_25) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, G.idem]
  · intro j _ hj; rw [mul_assoc, G.aux_sym_8686 j i hj, mul_zero]
theorem sum_eq_of_finset_lem_41 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_eq_of_finset_lem_19 (fun _ => 1) hi
theorem sum_eq_of_finset_lem_103 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => G.sum_eq_of_finset_lem_41 (h hi)
private theorem sum_eq_of_finset_lem_166 (s : Finset ℤ) :
    aux_sym_3844.aux_sym_332 (∑ i ∈ s, G.π i) = ∑ i ∈ s, aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_3844.aux_iff_lem_1685]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine aux_sym_3844.aux_eq_lem_11396 (G.idem a) (G.sum_eq_of_finset_lem_103 subset_rfl) ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => G.aux_sym_8686 a j (by rintro rfl; exact ha hj)
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => G.aux_sym_8686 j a (by rintro rfl; exact ha hj)
theorem aux_lem_21363 : Summable fun i : ℤ => aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
  refine summable_of_sum_le (c := M.aux_sym_127) (fun _ => aux_sym_3844.aux_le_lem_9167 _) fun s => ?_; rw [← G.sum_eq_of_finset_lem_166]
  exact aux_sym_3844.aux_le_lem_1915 le_top
theorem tendsto_nhds_mem_lem_8 : Tendsto (fun s : Finset ℤ => aux_sym_3844.aux_sym_332 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  have htop : M.aux_sym_127 ≤ ∑' i, aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
    have := aux_sym_7861.i_sup_sum_le_lem (L := M.Sub Unit) (a := fun i => aux_decl_375 (G.π i)) G.aux_lem_21363
    rwa [G.total] at this
  have hle : ∑' i, aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) ≤ M.aux_sym_127 :=
    G.aux_lem_21363.tsum_le_of_sum_le fun s => by rw [← G.sum_eq_of_finset_lem_166]; exact aux_sym_3844.aux_le_lem_1915 le_top
  have key : ∀ s : Finset ℤ,
      aux_sym_3844.aux_sym_332 (1 - ∑ i ∈ s, G.π i) = M.aux_sym_127 - ∑ i ∈ s, aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := fun s => by
    have h := aux_sym_3844.aux_eq_lem_8074
      (AuxStruct26.Sub.aux_lem_18872 (ι := Unit) (G.sum_eq_of_finset_lem_103 (subset_refl s)))
    rw [← G.sum_eq_of_finset_lem_166]; simp only [aux_sym_3844.aux_sym_332]; linarith
  simp_rw [key]
  have := (tendsto_const_nhds (x := M.aux_sym_127)).sub G.aux_lem_21363.hasSum
  rwa [le_antisymm hle htop, sub_self] at this
theorem aux_lem_2817 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (aux_sym_3844.aux_le_lem_9167 _))
    (fun i => ?_) ((G.sq.mul_left 2).add (G.aux_lem_21363.mul_left (2 * t ^ 2)))
  have := aux_sym_3844.aux_le_lem_9167 (aux_decl_375 (G.π i)); nlinarith [sq_nonneg ((i : ℝ) - t)]
theorem i_sup_eq_lem_30 (f : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 f = ⨆ i, aux_decl_375 (f * G.π i) := by
  refine le_antisymm ?_ (iSup_le fun i => aux_le_lem_7329 f _)
  refine aux_sym_3844.le_of_tendsto_eventually_lem_6 (l := atTop)
    (T := fun s : Finset ℤ => aux_decl_375 (f * (1 - ∑ i ∈ s, G.π i))) ?_ (Eventually.of_forall fun s => ?_)
  · exact squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_9167 _) (fun s => (aux_sym_3844.aux_le_lem_6613 _ _).2)
      G.tendsto_nhds_mem_lem_8
  · calc aux_decl_375 f = aux_decl_375 (∑ i ∈ s, f * G.π i + f * (1 - ∑ i ∈ s, G.π i)) := by
          rw [← Finset.mul_sum, ← mul_add, add_sub_cancel, mul_one]
      _ ≤ aux_decl_375 (∑ i ∈ s, f * G.π i) ⊔ aux_decl_375 (f * (1 - ∑ i ∈ s, G.π i)) := aux_le_lem_3062 _ _
      _ ≤ (⨆ i, aux_decl_375 (f * G.π i)) ⊔ aux_decl_375 (f * (1 - ∑ i ∈ s, G.π i)) :=
          sup_le_sup_right (AuxStruct26.Sub.sum_le_of_finset_lem_125 fun i _ => le_iSup (fun i => aux_decl_375 (f * G.π i)) i) _
theorem aux_eq_lem_1357 {f g : M.toAuxStruct26.subalgebraDef_25} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_tendsto_eventually_lem_2 G.tendsto_nhds_mem_lem_8 (Eventually.of_forall fun s => ?_)
  have : f - g = (f - g) * (1 - ∑ i ∈ s, G.π i) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [sub_mul, h, sub_self]
  rw [this]; exact (aux_sym_3844.aux_le_lem_6613 _ _).2
theorem aux_eq_lem_1455 {f g : M.toAuxStruct26.subalgebraDef_25} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_tendsto_eventually_lem_2 G.tendsto_nhds_mem_lem_8 (Eventually.of_forall fun s => ?_)
  have : f - g = (1 - ∑ i ∈ s, G.π i) * (f - g) := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [mul_sub, h, sub_self]
  rw [this]; exact (aux_sym_3844.aux_le_lem_6613 _ _).1
theorem aux_lem_233 (a : ℤ → M.toAuxStruct26.subalgebraDef_25) : ∃ u : M.toAuxStruct26.subalgebraDef_25, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := aux_sym_3844.tendsto_nhds_mem_lem_4 (fun i => a i * G.π i)
    (Summable.of_nonneg_of_le (fun _ => aux_sym_3844.aux_le_lem_4858 _) (fun i => (aux_sym_3844.aux_le_lem_6613 _ _).2)
        G.aux_lem_21363)
  refine ⟨u, fun i => sub_eq_zero.1 (eq_zero_of_tendsto_eventually_lem_2 hu ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  have : u * G.π i - a i * G.π i = -((∑ j ∈ s, a j * G.π j - u) * G.π i) := by
    rw [sub_mul, G.sum_eq_of_finset_lem_19 a (hs (Finset.mem_singleton_self i))]; abel
  rw [this, aux_sym_3844.aux_eq_lem_9558]; exact (aux_sym_3844.aux_le_lem_6613 _ _).1
def aux_sym_262 (f : ℤ → K) : M.toAuxStruct26.subalgebraDef_25 := (G.aux_lem_233 fun i => f i • 1).choose
theorem aux_eq_lem_16435 (f : ℤ → K) (i : ℤ) : G.aux_sym_262 f * G.π i = f i • G.π i := by
  have := (G.aux_lem_233 fun i => f i • (1 : M.toAuxStruct26.subalgebraDef_25)).choose_spec i
  rw [smul_mul_assoc, one_mul] at this; exact this
theorem aux_eq_lem_7838 (f : ℤ → K) (i : ℤ) : G.π i * G.aux_sym_262 f = f i • G.π i := by
  refine G.aux_eq_lem_1357 fun j => ?_
  rw [mul_assoc, G.aux_eq_lem_16435, mul_smul_comm, smul_mul_assoc, G.aux_eq_lem_7251]; split_ifs with h
  · rw [h]
  · simp
theorem aux_sym_1490 (f g : ℤ → K) : G.aux_sym_262 (f * g) = G.aux_sym_262 f * G.aux_sym_262 g := by
  refine G.aux_eq_lem_1357 fun i => ?_
  rw [G.aux_eq_lem_16435, mul_assoc, G.aux_eq_lem_16435, mul_smul_comm, G.aux_eq_lem_16435, smul_smul, Pi.mul_apply,
      mul_comm]
theorem aux_sym_3092 (f g : ℤ → K) : G.aux_sym_262 (f + g) = G.aux_sym_262 f + G.aux_sym_262 g := by
  refine G.aux_eq_lem_1357 fun i => ?_
  rw [G.aux_eq_lem_16435, add_mul, G.aux_eq_lem_16435, G.aux_eq_lem_16435, Pi.add_apply, add_smul]
theorem aux_eq_lem_13710 (c : K) (f : ℤ → K) : G.aux_sym_262 (c • f) = c • G.aux_sym_262 f := by
  refine G.aux_eq_lem_1357 fun i => ?_
  rw [G.aux_eq_lem_16435, smul_mul_assoc, G.aux_eq_lem_16435, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem aux_eq_lem_3361 : G.aux_sym_262 1 = 1 := by
  refine G.aux_eq_lem_1357 fun i => ?_; rw [G.aux_eq_lem_16435, one_mul, Pi.one_apply, one_smul]
theorem aux_lem_25929 {f : M.toAuxStruct26.subalgebraDef_25} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  refine aux_sym_3844.le_of_tendsto_eventually_lem_6 (l := atTop)
    (T := fun s : Finset ℤ => aux_decl_375 (f - (∑ i ∈ s, G.π i) * f * ∑ i ∈ s, G.π i)) ?_
    (Eventually.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => aux_sym_3844.aux_le_lem_9167 _) (fun s => ?_)
      (by simpa using G.tendsto_nhds_mem_lem_8.const_mul 2)
    set e := ∑ i ∈ s, G.π i; have : f - e * f * e = (1 - e) * f + e * f * (1 - e) := by noncomm_ring
    change aux_sym_3844.aux_sym_332 _ ≤ _; rw [this]
    linarith [aux_sym_3844.aux_le_lem_8422 ((1 - e) * f) (e * f * (1 - e)), (aux_sym_3844.aux_le_lem_6613 (1 - e) f).1,
      (aux_sym_3844.aux_le_lem_6613 (e * f) (1 - e)).2]
  · set e := ∑ i ∈ s, G.π i
    have hS : Stab (e * f * e) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.aux_sym_39 fun i _ => Stab.aux_sym_39 fun j _ => h _ _
    calc S.linearMapDef_4 f = S.linearMapDef_4 (e * f * e + (f - e * f * e)) := by rw [add_sub_cancel]
      _ ≤ S.linearMapDef_4 (e * f * e) ⊔ S.linearMapDef_4 (f - e * f * e) := AuxStruct26.Sub.aux_le_lem_6401 _ _ _
      _ ≤ S ⊔ aux_decl_375 (f - e * f * e) := sup_le_sup hS (aux_le_lem_3203 _ _)
theorem aux_lem_17323 {f : M.toAuxStruct26.subalgebraDef_25} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_step_34164 : ∀ i, Stab (G.π i) S) : Stab f S := G.aux_lem_25929 h
theorem aux_lem_17870 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.aux_sym_262 f) S := by
  refine G.aux_lem_25929 fun i j => ?_; rw [G.aux_eq_lem_7838, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def aux_sym_297 (s : Set ℤ) : M.toAuxStruct26.subalgebraDef_25 := G.aux_sym_262 (s.indicator 1)
open Classical in
theorem aux_eq_lem_15655 (s : Set ℤ) (i : ℤ) : G.aux_sym_297 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [aux_sym_297, G.aux_eq_lem_16435]; by_cases h : i ∈ s <;> simp [h]
theorem aux_eq_lem_1168 (s t : Set ℤ) : G.aux_sym_297 s * G.aux_sym_297 t = G.aux_sym_297 (s ∩ t) := by
  rw [aux_sym_297, aux_sym_297, aux_sym_297, ← G.aux_sym_1490, Set.inter_indicator_one]
theorem aux_sym_617 (s : Set ℤ) : G.aux_sym_297 s * G.aux_sym_297 s = G.aux_sym_297 s := by rw [aux_eq_lem_1168, Set.inter_self]
theorem aux_eq_lem_10582 (s : Set ℤ) : 1 -                  G.aux_sym_297 s = G.aux_sym_297 sᶜ := by
  refine G.aux_eq_lem_1357 fun i => ?_; rw [sub_mul, one_mul, G.aux_eq_lem_15655,             G.aux_eq_lem_15655]
  by_cases h : i ∈ s <;> simp [h]
theorem aux_eq_lem_14439 (i : ℤ) : G.aux_sym_297 {i} =                G.π i := by
  refine G.aux_eq_lem_1357 fun j => ?_; rw [G.aux_eq_lem_15655, G.aux_eq_lem_7251];                   by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem aux_eq_lem_9134 (i : ℤ) : G.aux_sym_297 (Set.Ici i) - G.aux_sym_297 (Set.Ici (i + 1)) = G.π i := by
  refine G.aux_eq_lem_1357 fun j => ?_; rw [sub_mul, G.aux_eq_lem_15655, G.aux_eq_lem_15655, G.aux_eq_lem_7251]
  simp only [Set.mem_Ici]; by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i + 1 ≤ j
    · simp [h1, h2, show i ≤ j by omega]
    · simp [h1, h2, show ¬i ≤ j by omega]
theorem i_sup_eq_lem_46 (f : M.toAuxStruct26.subalgebraDef_25) (s : Set ℤ) : (aux_decl_375 (G.aux_sym_297 s)).linearMapDef_4 f = ⨆ l ∈ s, aux_decl_375 (f *
    G.π l) := by
  rw [← aux_eq_lem_10447, G.i_sup_eq_lem_30]; refine iSup_congr fun l => ?_; rw [mul_assoc, G.aux_eq_lem_15655]
  by_cases h : l ∈ s
  · rw [iSup_pos h]; simp only [h, ↓reduceIte]
  · rw [iSup_neg h]; simp only [h, ↓reduceIte, mul_zero]; exact aux_iff_lem_715.2 rfl
theorem aux_eq_lem_16413 (s : Set ℤ) : aux_decl_375 (G.aux_sym_297 s) = ⨆ l ∈ s, aux_decl_375 (G.π l) := by
  simpa [AuxStruct26.Sub.aux_eq_lem_13938] using G.i_sup_eq_lem_46 1 s
theorem aux_eq_lem_6705 (i : ℤ) : G.aux_decl_218 i = aux_decl_375 (G.aux_sym_297 (Set.Ici i)) := (G.aux_eq_lem_16413 _).symm
theorem aux_eq_lem_67 (i : ℤ) : G.aux_sym_117 i = aux_decl_375 (G.aux_sym_297 (Set.Iio i)) := (G.aux_eq_lem_16413 _).symm
theorem aux_lem_16256 : Antitone G.aux_decl_218 := fun i j h => iSup₂_mono' fun l hl => ⟨l, h.trans hl, le_rfl⟩
theorem aux_mono_lem_3 : Monotone G.aux_sym_117 :=
  fun i j h => iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl h, le_rfl⟩
theorem aux_le_lem_8385 {i l : ℤ} (h : i ≤ l) : aux_decl_375 (G.π l) ≤ G.aux_decl_218 i := le_iSup₂_of_le l h le_rfl
theorem aux_le_lem_8084 {i l : ℤ} (h : l < i) : aux_decl_375 (G.π l) ≤ G.aux_sym_117 i := le_iSup₂_of_le l h le_rfl
theorem aux_lem_330 (i : ℤ) : IsCompl (G.aux_decl_218 i) (G.aux_sym_117 i) := by
  rw [G.aux_eq_lem_6705, G.aux_eq_lem_67, ← Set.compl_Ici, ← G.aux_eq_lem_10582]; exact AuxStruct26.Sub.aux_lem_18872 (G.aux_sym_617 _)
theorem i_sup_eq_lem_32 (f : M.toAuxStruct26.subalgebraDef_25) (i : ℤ) : (G.aux_decl_218 i).linearMapDef_4 f = ⨆ l ≥ i, aux_decl_375 (f * G.π l) := by
  rw [G.aux_eq_lem_6705]; exact G.i_sup_eq_lem_46 f _
theorem i_sup_lt_lem_5 (f : M.toAuxStruct26.subalgebraDef_25) (i : ℤ) : (G.aux_sym_117 i).linearMapDef_4 f = ⨆ l < i, aux_decl_375 (f * G.π l) := by
  rw [G.aux_eq_lem_67]; exact G.i_sup_eq_lem_46 f _
theorem aux_iff_lem_1086 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.aux_decl_218 i ⊔ S ⊓ G.aux_sym_117 i
    := by
  have key : ∀ i, Stab (G.aux_sym_297 (Set.Ici i)) S ↔ S = S ⊓ G.aux_decl_218 i ⊔ S ⊓ G.aux_sym_117 i := fun i => by
    rw [G.aux_eq_lem_6705, G.aux_eq_lem_67, ← Set.compl_Ici, ← G.aux_eq_lem_10582]; exact AuxStruct26.aux_iff_lem_872 (G.aux_sym_617 _) S
  simp only [← key]
  exact ⟨fun h i => G.aux_lem_17870 h _, fun h i => G.aux_eq_lem_9134 i ▸ (h i).aux_sym_60 (h (i + 1))⟩
def aux_decl_442 : AuxStruct56 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  aux_sym_8686 i j h := G.aux_sym_8686 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.aux_lem_2817 1).comp_injective inj
theorem aux_eq_lem_6329 (i : ℤ) : G.aux_decl_442.aux_decl_218 i = G.aux_sym_117 (-i) := by
  refine le_antisymm (iSup₂_le fun l hl => G.aux_le_lem_8084 (by omega)) (iSup₂_le fun l hl => ?_)
  refine le_iSup₂_of_le (-l - 1) (by omega) ?_
  show aux_decl_375 (G.π l) ≤ aux_decl_375 (G.π (-(-l - 1) - 1)); rw [show -(-l - 1) - 1 = l by omega]
theorem indicator_sum_le_lem_2 (s : Set ℤ) : aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.aux_sym_297 s)) ≤ ∑' l, s.indicator (fun l => aux_sym_3844.aux_sym_6360 (aux_decl_375
    (G.π l))) l := by
  have ha : ∀ l, aux_sym_3844.aux_sym_6360 (⨆ (_ : l ∈ s), aux_decl_375 (G.π l)) = s.indicator (fun l => aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π l)))
      l := by
    intro l; by_cases h : l ∈ s
    · rw [iSup_pos h, Set.indicator_of_mem h]
    · rw [iSup_neg h, aux_sym_3844.aux_eq_zero_lem_1398]; exact (Set.indicator_apply_eq_zero.2 fun h' => absurd h' h).symm
  have hs : Summable fun l => aux_sym_3844.aux_sym_6360 (⨆ (_ : l ∈ s), aux_decl_375 (G.π l)) :=
    (G.aux_lem_21363.indicator s).congr fun l => (ha l).symm
  rw [G.aux_eq_lem_16413, ← tsum_congr ha]
  exact aux_sym_7861.i_sup_sum_le_lem (L := M.Sub Unit) (a := fun l => ⨆ (_ : l ∈ s), aux_decl_375 (G.π l)) hs
theorem tendsto_nhds_lem_244 : Tendsto (fun n : ℕ => (n : ℝ) * aux_sym_3844.aux_sym_6360 (G.aux_decl_218 n)) atTop (𝓝 0) := by
  set c := fun l : ℤ => (l : ℝ) ^ 2 * aux_sym_3844.aux_sym_6360 (aux_decl_375 (G.π l))
  have c0 : ∀ l, 0 ≤ c l := fun l => mul_nonneg (sq_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)
  have tail : Tendsto (fun n : ℕ => ∑' l, (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) l => (Set.Ici (n : ℤ)).indicator c l) (g := fun _ => (0 : ℝ)) (bound := c)
          G.sq
      (fun l => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n l => ?_)
    · simpa using this
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      exact (Set.indicator_apply_eq_zero.2 fun h => absurd (Set.mem_Ici.1 h) (by omega)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun l _ => c0 l) l)]
      exact Set.indicator_le_self' (fun l _ => c0 l) l
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (aux_sym_3844.aux_le_lem_9167 _)) (fun n => ?_) tail
  rw [G.aux_eq_lem_6705]; refine (mul_le_mul_of_nonneg_left (G.indicator_sum_le_lem_2 _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) ((G.aux_lem_21363.indicator _).mul_left _)
      (G.sq.indicator _)
  by_cases h : l ∈ Set.Ici (n : ℤ)
  · have hn : (n : ℤ) ≤ l ^ 2 := by
      rcases (show l = 0 ∨ 1 ≤ l by have := Set.mem_Ici.1 h; omega) with rfl | hl
      · have := Set.mem_Ici.1 h; simp; omega
      · nlinarith [Set.mem_Ici.1 h]
    simp only [Set.indicator_of_mem h, c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (aux_sym_3844.aux_le_lem_9167 _)
  · simp [h]
theorem i_sup_eq_lem_58 : ⨆ i, G.aux_decl_218 i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_le fun i => (G.aux_le_lem_8385 le_rfl).trans (le_iSup G.aux_decl_218 i)))
theorem i_inf_eq_lem_24 : ⨅ i, G.aux_decl_218 i = ⊥ := by
  have hl : Tendsto (fun n : ℕ => aux_sym_3844.aux_sym_6360 (G.aux_decl_218 n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => aux_sym_3844.aux_le_lem_9167 _)
      ((eventually_ge_atTop 1).mono fun n hn =>
        le_mul_of_one_le_left (aux_sym_3844.aux_le_lem_9167 _) (by exact_mod_cast hn)) G.tendsto_nhds_lem_244
  have h0 : aux_sym_3844.aux_sym_6360 (⨅ i, G.aux_decl_218 i) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n => aux_sym_3844.aux_le_lem_1915 (iInf_le _ _))
  exact (aux_sym_3844.aux_eq_lem_8229 bot_le (h0.trans aux_sym_3844.aux_eq_zero_lem_1398.ge)).symm
private theorem integrable_lem_96 : IntegrableOn (fun a : ℝ => a * aux_sym_3844.aux_sym_6360 (G.aux_decl_218 ⌈a - 1 / 2⌉))
    (Set.Ioi 0) := by
  have anti : Antitone fun a : ℝ => aux_sym_3844.aux_sym_6360 (G.aux_decl_218 ⌈a - 1 / 2⌉) := fun a b h =>
    aux_sym_3844.aux_le_lem_1915 (G.aux_lem_16256 (Int.ceil_mono (by linarith)))
  refine integrable_of_ennreal_indicator_lem (r := fun l : ℤ => (l : ℝ) + 1 / 2) (fun l => aux_sym_3844.aux_le_lem_9167 (aux_decl_375
      (G.π l)))
    (G.aux_lem_2817 (1 / 2)) anti (fun _ => aux_sym_3844.aux_le_lem_9167 _) fun a _ => ?_
  rw [G.aux_eq_lem_6705]; refine (ENNReal.ofReal_le_ofReal (G.indicator_sum_le_lem_2 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => aux_sym_3844.aux_le_lem_9167 _) _)
    (G.aux_lem_21363.indicator _)]
  refine tsum_congr fun l => ?_; by_cases h : a ≤ (l : ℝ) + 1 / 2
  · have hl : l ∈ Set.Ici ⌈a - 1 / 2⌉ := Set.mem_Ici.2 (Int.ceil_le.2 (by linarith))
    rw [Set.indicator_of_mem hl, Set.indicator_of_mem (Set.mem_Iic.2 h)]
  · have hl : l ∉ Set.Ici ⌈a - 1 / 2⌉ := fun hl => h (by linarith [Int.ceil_le.1 (Set.mem_Ici.1
      hl)])
    rw [Set.indicator_apply_eq_zero.2 fun h' => absurd h' hl, ENNReal.ofReal_zero,
      Set.indicator_apply_eq_zero.2 fun h' => absurd (Set.mem_Iic.1 h') h]
theorem aux_lem_2119 : AuxNs639 fun a : ℝ => G.aux_decl_218 ⌈a - 1 / 2⌉ := by
  have anti : Antitone fun a : ℝ => G.aux_decl_218 ⌈a - 1 / 2⌉ := fun a b h =>
    G.aux_lem_16256 (Int.ceil_mono (by linarith))
  refine ⟨anti, fun a => ?_, ?_, ?_, G.integrable_lem_96, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have hc : (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a := by linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    exact iInf₂_le_of_le b hb2 (G.aux_lem_16256 (Int.le_ceil_iff.2 (by linarith)))
  · refine top_le_iff.1 (G.i_sup_eq_lem_58.ge.trans (iSup_le fun i : ℤ => ?_))
    refine le_iSup_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  · refine le_bot_iff.1 ((le_iInf fun i : ℤ => ?_).trans G.i_inf_eq_lem_24.le)
    refine iInf_le_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  ·
    have hr : IntegrableOn (fun a : ℝ => -a * aux_sym_3844.aux_sym_6360 (G.aux_decl_442.aux_decl_218 ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * aux_sym_3844.aux_sym_6360 (G.aux_decl_442.aux_decl_218 ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.aux_decl_442.integrable_lem_96)
    have aux_sym_3280 : Antitone fun a : ℝ => val (G.aux_decl_218 ⌈a - 1 / 2⌉) := fun a b h => aux_sym_3844.aux_le_lem_1915 (anti h)
    refine hr.mono' (measurable_id.mul (measurable_const.sub aux_sym_3280.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    have hc := aux_sym_3844.aux_eq_lem_8074 (G.aux_lem_330 ⌈a - 1 / 2⌉)
    have hle : aux_sym_3844.aux_sym_6360 (G.aux_sym_117 ⌈a - 1 / 2⌉) ≤ aux_sym_3844.aux_sym_6360 (G.aux_decl_442.aux_decl_218 ⌈-a - 1 / 2⌉) := by
      rw [aux_eq_lem_6329]; refine aux_sym_3844.aux_le_lem_1915 (G.aux_mono_lem_3 ?_); rw [le_neg, Int.ceil_le]; push_cast
      linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    rw [aux_sym_3844.aux_sym_10508, aux_sym_3844.aux_eq_lem_4150, norm_mul, Real.norm_of_nonpos ha.le,
      Real.norm_of_nonneg (sub_nonneg.2 (show aux_sym_3844.aux_sym_6360 _ ≤ M.aux_sym_127 from aux_sym_3844.aux_le_lem_1915 le_top))]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 ha.le)
theorem aux_lem_11076 : AuxNs639 fun a : ℝ => G.aux_sym_117 (-⌈a - 1 / 2⌉) := by
  simpa only [aux_eq_lem_6329] using G.aux_decl_442.aux_lem_2119
def aux_decl_88 : M.F := G.aux_lem_2119.aux_sym_4638
def w' : M.F := G.aux_lem_11076.aux_sym_4638
theorem aux_eq_lem_7741 (a : ℝ) : G.aux_decl_88.step a = G.aux_decl_218 ⌈a - 1 / 2⌉ := rfl
theorem aux_eq_lem_5118 (a : ℝ) : G.w'.step a = G.aux_sym_117 (-⌈a - 1 / 2⌉) := rfl
theorem aux_lem_14833 : aux_sym_6440.aux_sym_9799 G.aux_decl_88 G.w' := by
  have dense : Dense (Set.range fun i : ℤ => (i : ℝ) + 1 / 2)ᶜ := (Set.countable_range
      _).dense_compl ℝ
  refine aux_sym_6440.aux_lem_25392 dense fun a ha => ?_
  have aux_sym_8036 : ∀ i : ℤ, a ≠ i + 1 / 2 := fun i h => ha ⟨i, h.symm⟩
  have key : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    have h1 := Int.ceil_lt_add_one (a - 1 / 2)
    have h2 : a - 1 / 2 < ⌈a - 1 / 2⌉ :=
      lt_of_le_of_ne (Int.le_ceil _) fun h => aux_sym_8036 ⌈a - 1 / 2⌉ (by linarith)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [aux_eq_lem_7741, aux_eq_lem_5118, key, neg_neg]; exact G.aux_lem_330 _
theorem aux_iff_lem_110 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 G.aux_decl_88 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [aux_iff_lem_1086]; constructor
  · intro h i; have hs := G.aux_lem_14833.i_sup_eq_lem_43 h ((i : ℝ) + 1 / 2)
    rw [aux_eq_lem_7741, add_sub_cancel_right, Int.ceil_intCast] at hs
    refine le_antisymm (hs.le.trans (sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => ?_))
        _))
      (sup_le inf_le_left inf_le_left)
    rw [aux_eq_lem_5118]; refine G.aux_mono_lem_3 ?_; rw [neg_le, Int.le_ceil_iff]; push_cast
    linarith [Set.mem_Ioi.1 hb]
  · intro h
    refine (G.aux_lem_14833.aux_iff_lem_110 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [aux_eq_lem_7741, aux_eq_lem_5118]
    refine (h ⌈a - 1 / 2⌉).le.trans (sup_le_sup_left (inf_le_inf_left S (G.aux_mono_lem_3 ?_)) _)
    rw [le_neg, Int.ceil_le]; push_cast; linarith [Int.ceil_lt_add_one (a - 1 / 2)]
theorem AuxNs1071.aux_eq_lem_4952 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) {i : ℤ} (hi : n ≤ i) : G.aux_decl_218 i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inr (by omega)), aux_iff_lem_715.2 rfl]
theorem AuxNs1071.aux_eq_lem_13067 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) {i : ℤ} (hi : i ≤ -n) : G.aux_sym_117 i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inl (by omega)), aux_iff_lem_715.2 rfl]
theorem AuxNs1071.aux_eq_lem_14131 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) {i : ℤ} (hi : i ≤ -n) : G.aux_decl_218 i = ⊤ := by
  simpa [h.aux_eq_lem_13067 hi] using (G.aux_lem_330 i).sup_eq_top
theorem AuxNs1071.aux_lem_5670 {G : AuxStruct56 M} {n : ℕ} (h : G.AuxNs1071 n) (m : ℕ) : AuxNs2652 (((2 * m : ℕ) : ℝ≥0) • G.aux_decl_88)
    (2 * m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using AuxNs2652.aux_sym_256
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.aux_decl_88).step a = G.aux_decl_218 ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [aux_sym_6440.aux_sym_10291 (by positivity), aux_eq_lem_7741]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k =>
      by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]; push_cast
    constructor <;> intro h <;> linarith
  simp only [AuxNs2652, step]
  refine ⟨fun a => congrArg G.aux_decl_218 (eq_of_forall_ge_iff fun k => ?_), h.aux_eq_lem_14131 ?_, h.aux_eq_lem_4952 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]; push_cast; linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]; push_cast; linarith
section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem aux_le_lem_9777 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1)
    else 0 := by
  rw [mul_sub, mul, mul]; split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
private theorem aux_eq_lem_234 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, aux_le_lem_9777 mul, aux_le_lem_9777 mul]; by_cases h : i = j
  · subst h; simp
  · by_cases h' : i ≤ j
    · simp [h, h', show i + 1 ≤ j by omega]
    · simp [h, h', show ¬i + 1 ≤ j by omega]
private theorem aux_eq_zero_lem_788 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by
  rw [sub_mul, mul, mul, max_eq_right (by omega), max_self, sub_self]
end Chain
private theorem aux_lem_292 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toAuxStruct26.subalgebraDef_25, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, aux_decl_375 (e i) = A i) ∧ ∀ i, aux_decl_375 (1 - e i) = C i := by
  choose e idem h_step_14543 imC using fun i => AuxStruct26.aux_eq_lem_443 (h i)
  refine ⟨e, fun i j => ?_, h_step_14543, imC⟩; rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (aux_iff_lem_514 (idem i)).1 ((h_step_14543 j).trans_le ((hA hij).trans (h_step_14543 i).ge))
  · rw [max_eq_left hij]
    have h1 := (aux_iff_lem_514 (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1
      ((imC j).trans_le ((hC hij).trans (imC i).ge))
    have h2 : (1 - e i) * (1 - e j) = 1 - e j - e i + e i * e j := by noncomm_ring
    rw [h2] at h1
    calc e i * e j = (1 - e j - e i + e i * e j) - (1 - e j) + e i := by abel
      _ = e i := by rw [h1]; abel
private theorem i_sup_le_of_tendsto_nhds_lem {e : ℤ → M.toAuxStruct26.subalgebraDef_25} (small : Tendsto (fun k => aux_sym_3844.aux_sym_6360 (aux_decl_375 (e
    k))) atTop (𝓝 0))
    (i : ℤ) : aux_decl_375 (e i) ≤ ⨆ l ≥ i, aux_decl_375 (e l - e (l + 1)) := by
  refine aux_sym_3844.le_of_tendsto_eventually_lem_6 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hik ih =>
    have hk : aux_decl_375 (e k) ≤ aux_decl_375 (e k - e (k + 1)) ⊔ aux_decl_375 (e (k + 1)) := by
      simpa using aux_le_lem_3062 (e k - e (k + 1)) (e (k + 1))
    exact ih.trans (sup_le le_sup_left (hk.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥
        i) => aux_decl_375 (e l - e (l + 1))) k hik) _)))
theorem eq_of_i_inf_i_sup_lem {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (aux_sym_3844.aux_sym_6360 (A i) - aux_sym_3844.aux_sym_6360 (A (i + 1)))) :
    ∃ G : AuxStruct56 M, (∀ i, G.aux_decl_218 i = A i) ∧ ∀ i, G.aux_sym_117 i = C i := by
  obtain ⟨e, mul, h_step_14543, imC⟩ := aux_lem_292 hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_step_34732 : ∀ i, (e i - e (i + 1)) * (e i - e (i + 1)) = e i - e (i + 1) := fun i =>
    (aux_eq_lem_234 mul i i).trans (ite_eq_left rfl)
  have h_step_20460 : ∀ i j, i ≠ j → (e i - e (i + 1)) * (e j - e (j + 1)) = 0 := fun i j hij =>
    (aux_eq_lem_234 mul i j).trans (ite_eq_right hij)
  have aux_sym_2675 : ∀ i, aux_sym_3844.aux_sym_6360 (aux_decl_375 (e i - e (i + 1))) = aux_sym_3844.aux_sym_6360 (A i) - aux_sym_3844.aux_sym_6360 (A (i + 1)) := fun i =>
      by
    have := aux_sym_3844.aux_eq_lem_11396 (h_step_34732 i) (idem (i + 1)) (aux_eq_zero_lem_788 mul i)
      ((aux_le_lem_9777 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this; rw [← h_step_14543 i, ← h_step_14543 (i + 1)]; simp only [aux_sym_3844.aux_sym_332] at this; unfold aux_decl_375
    linarith
  have small : Tendsto (fun k => aux_sym_3844.aux_sym_6360 (aux_decl_375 (e k))) atTop (𝓝 0) := by
    simpa only [bot, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_zero_lem_1398, h_step_14543] using aux_sym_7861.tendsto_nhds_lem_204 hA
  have le : ∀ i, A i ≤ ⨆ l ≥ i, aux_decl_375 (e l - e (l + 1)) := fun i =>
    (h_step_14543 i).ge.trans (i_sup_le_of_tendsto_nhds_lem small i)
  let G : AuxStruct56 M := ⟨fun i => e i - e (i + 1), h_step_34732, h_step_20460,
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l
        le_rfl))),
    by simpa only [aux_sym_2675] using sq⟩
  have ge : ∀ i, G.aux_decl_218 i = A i := fun i => by
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le i); rw [← h_step_14543 i]
    exact (aux_iff_lem_514 (idem i)).2 ((aux_le_lem_9777 mul i l).trans (ite_eq_left hl))
  refine ⟨G, ge, fun i => aux_sym_3844.aux_eq_lem_8229 (iSup₂_le fun l hl => ?_) ?_⟩
  · rw [← imC i]; refine (aux_iff_lem_514 (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, sub_eq_self]
    exact (aux_le_lem_9777 mul i l).trans (ite_eq_right (by omega))
  · have h1 := aux_sym_3844.aux_eq_lem_8074 (h i); have h2 := aux_sym_3844.aux_eq_lem_8074 (G.aux_lem_330 i)
    rw [ge] at h2; linarith
end AuxStruct56
theorem aux_lem_31239 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : AuxStruct56 M,
    (∀ i : ℤ, G.aux_decl_218 i = n.step (i * δ)) ∧ (∀ i : ℤ, n.aux_decl_3 {i * δ} = 0 → G.aux_sym_117 i = n'.step (-(i * δ)))
        ∧
      ∀ S, aux_sym_6440.AuxNs6352 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  have top : ⨆ i : ℤ, n.step (i * δ) = ⊤ := by
    refine top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋ (n.anti ?_)))
    exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  have bot : ⨅ i : ℤ, n.step (i * δ) = ⊥ := by
    refine le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉ (n.anti ?_)).trans n.bot.le)
    exact (div_le_iff₀ hδ).1 (Int.le_ceil _)
  obtain ⟨G, ge, lt⟩ := AuxStruct56.eq_of_i_inf_i_sup_lem (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i =>
        h.i_sup_mem_lem_5 _)
    top bot (n.aux_lem_28015 hδ)
  refine ⟨G, ge, fun i hi => aux_sym_3844.aux_eq_lem_8229 ?_ ?_, fun S hS => (G.aux_iff_lem_1086 S).2 fun i
      => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · have h1 := aux_sym_3844.aux_eq_lem_8074 (h.aux_lem_330 hi)
    have h2 := aux_sym_3844.aux_eq_lem_8074 (G.aux_lem_330 i); rw [ge] at h2; linarith
  · rw [ge, lt]; exact h.i_sup_eq_lem_43 hS _
end aux_sym_4249.aux_sym_1256
