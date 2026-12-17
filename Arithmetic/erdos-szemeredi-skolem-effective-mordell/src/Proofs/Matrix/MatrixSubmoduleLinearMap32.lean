module

public import Proofs.Measure.MeasureNnrealFinsetEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs3471
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_sym_2433 (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ aux_sym_3244 fun _ => z.step m) ⊔ aux_sym_3244 fun _ => z.step (m + 1)) ⊓ aux_sym_3244 fun _ => z'.step (-m)
def aux_sym_8744 (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, aux_sym_2433 z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toAuxStruct26.subalgebraDef_25}

theorem aux_lem_27826 : Monotone (aux_sym_8744 z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem aux_le_lem_1058 (m : ℤ) (S : M.Sub ι) : aux_sym_2433 z z' m S ≤ aux_sym_8744 z z' S := le_iSup (fun m => aux_sym_2433 z z' m S) m

theorem aux_eq_lem_13057 (U : M.Sub Unit) : (aux_sym_3244 fun _ : Unit => U) = U :=
  Sub.ext fun x => (aux_iff_lem_857 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem aux_eq_lem_171 {f g k : M.toAuxStruct26.subalgebraDef_25} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem aux_eq_lem_12882 (m : ℤ) (w : M.W) : (aux_decl_164 e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace AuxNs435
variable (c : AuxNs435 z z' R e)
include c

theorem aux_lem_614 {m : ℤ} {x : ι → M.W} : x ∈ (aux_sym_3244 fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [aux_iff_lem_857, ← c.aux_sym_4418, aux_iff_lem_651 (c.idem m), forall_const]

theorem aux_iff_lem_193 {m : ℤ} {x : ι → M.W} :
    x ∈ (aux_sym_3244 fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.aux_lem_614, Int.cast_add, Int.cast_one]

theorem aux_iff_lem_655 {m : ℤ} {x : ι → M.W} : x ∈ (aux_sym_3244 fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [aux_iff_lem_857, ← c.aux_eq_lem_2530, aux_iff_lem_651 (c.aux_sym_6623 _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem finset_sum_eq_lem_92 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (aux_decl_164 e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.sum_eq_lem_422) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem aux_sym_9942 (m : ℤ) (S : M.Sub ι) : aux_sym_2433 z z' m S = (S ⊓ aux_sym_3244 fun _ => z.step m).linearMapDef_4 (aux_decl_164 e m) := by
  refine le_antisymm ?_ (aux_iff_lem_1027.2 fun s hs => ⟨aux_iff_lem_4.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := aux_iff_lem_4.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.aux_iff_lem_655.1 hx' i
    rw [Pi.add_apply, map_add, c.aux_iff_lem_193.1 ht i] at this
    change (aux_decl_164 e m).1 (s i) = s i + t i
    rw [aux_eq_lem_12882, c.aux_lem_614.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.aux_iff_lem_193.2 fun i => by rw [map_neg, aux_eq_lem_171 (c.idem _)]
  · funext i
    rw [Pi.add_apply, aux_eq_lem_12882, c.aux_lem_614.1 hs.2 i, sub_eq_add_neg]
  · exact c.aux_iff_lem_655.2 fun i => aux_eq_lem_171 (c.aux_eq_zero_lem_2156 (by omega)) _

theorem aux_iff_lem_1983 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (aux_sym_2433 z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (aux_decl_164 e m).1 (s i)) = x := by
  rw [c.aux_sym_9942, aux_iff_lem_152]
  simp only [aux_iff_lem_49, c.aux_lem_614, and_assoc]

theorem aux_lem_12392 {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (aux_sym_8744 z z' S).1 ↔ ∀ m, (fun i => (aux_decl_164 e m).1 (x i)) ∈ (aux_sym_2433 z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : aux_sym_8744 z z' S ≤ (aux_sym_2433 z z' m S).linearMapComapDef_2 (aux_decl_164 e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.aux_iff_lem_1983.1 hy
      rw [aux_iff_lem_262]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [aux_eq_lem_171 (c.aux_eq_lem_8188 m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => aux_eq_lem_171 (c.aux_eq_zero_lem_2139 hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.finset_sum_eq_lem_92 x]
    exact Submodule.sum_mem _ fun m _ => aux_le_lem_1058 m S (hx m)

theorem aux_eq_lem_9739 (m : ℤ) (S : M.Sub ι) : aux_sym_2433 z z' m (aux_sym_8744 z z' S) = aux_sym_2433 z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.aux_iff_lem_1983.1 hx
    exact c.aux_lem_12392.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.aux_iff_lem_1983.1 hx
    exact c.aux_iff_lem_1983.2 ⟨_, aux_le_lem_1058 m S hx, fun i => aux_eq_lem_171 (c.aux_eq_lem_3079 le_rfl) _,
      funext fun i => aux_eq_lem_171 (c.aux_eq_lem_8188 m) _⟩

theorem aux_lem_10467 (m : ℤ) (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => z.step m) =
    aux_sym_3844.aux_sym_6360 (aux_sym_2433 z z' m S) + aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => z.step (m + 1 : ℤ)) := by
  rw [aux_sym_3844.aux_eq_lem_3533 (aux_decl_164 e m), c.aux_sym_9942]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [aux_iff_lem_49, aux_iff_lem_262, aux_sym_334, c.aux_lem_614, funext_iff, Pi.zero_apply, aux_eq_lem_12882, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, aux_eq_lem_171 (c.aux_eq_lem_464 (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem aux_eq_lem_9098 (m : ℤ) (S : M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_8744 z z' S ⊓ aux_sym_3244 fun _ => z.step m) = aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_8744 z z' S ⊓ aux_sym_3244 fun _ => z.step l) = aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => z.step l) :=
    fun l hl => by rw [aux_eq_lem_9820 c.int hl, aux_eq_lem_12432, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.aux_lem_10467, c.aux_lem_10467 (m - 1) S, c.aux_eq_lem_9739, sub_add_cancel, ih]
  · exact high m (by omega)

theorem aux_sym_6370 (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_sym_8744 z z' S) = aux_sym_3844.aux_sym_6360 S := by
  have := c.aux_eq_lem_9098 (-R) S
  rwa [aux_eq_lem_7361 c.int le_rfl, aux_eq_lem_13467, inf_top_eq, inf_top_eq] at this

theorem aux_sym_6579 : aux_sym_8744 z z' (⊤ : M.Sub ι) = ⊤ := aux_sym_3844.aux_eq_lem_8229 le_top (c.aux_sym_6370 ⊤).ge

theorem aux_eq_lem_2362 : aux_sym_8744 z z' (⊥ : M.Sub ι) = ⊥ := (aux_sym_3844.aux_eq_lem_8229 bot_le (c.aux_sym_6370 ⊥).le).symm

theorem le_of_matrix_lem_162 (t : Matrix κ ι K) (A : M.Sub ι) : (aux_sym_8744 z z' A).map t ≤ aux_sym_8744 z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.aux_lem_12392.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.aux_iff_lem_1983.1 (c.aux_lem_12392.1 hx m)
  refine c.aux_iff_lem_1983.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (eq_of_matrix_lem_516 (e m).1 t s) k, funext fix]
  · rw [← eq_of_matrix_lem_516, ← eq_of_matrix_lem_516, eq]

theorem le_of_matrix_lem_115 (t : Matrix κ ι K) (B : M.Sub κ) : aux_sym_8744 z z' (B.aux_sym_254 t) ≤ (aux_sym_8744 z z' B).aux_sym_254 t :=
  iff_of_matrix_lem_7.1 ((c.le_of_matrix_lem_162 t _).trans (aux_lem_27826 (iff_of_matrix_lem_7.2 le_rfl)))

theorem aux_lem_9808 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    aux_sym_2433 z z' m (A.aux_sym_6126 B) = (aux_sym_2433 z z' m A).aux_sym_6126 (aux_sym_2433 z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [aux_iff_lem_1132, c.aux_iff_lem_1983]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem aux_sym_8088 (A : M.Sub ι) (B : M.Sub κ) : aux_sym_8744 z z' (A.aux_sym_6126 B) = (aux_sym_8744 z z' A).aux_sym_6126 (aux_sym_8744 z z' B) :=
  Sub.ext fun x => by simp only [aux_iff_lem_1132, c.aux_lem_12392, c.aux_lem_9808, forall_and]

theorem aux_lem_15713 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 z z' (aux_sym_8744 z z' S) :=
  (c.aux_iff_lem_110 _).2 fun m => aux_iff_lem_1027.2 fun _ hx => aux_le_lem_1058 m S (c.aux_lem_12392.1 hx m)

theorem aux_eq_lem_12962 {S : M.Sub Unit} (h : aux_sym_6440.AuxNs6352 z z' S) : aux_sym_8744 z z' S = S := by
  refine aux_sym_3844.aux_eq_lem_8229 (iSup_le fun m => ?_) (c.aux_sym_6370 S).ge
  rw [c.aux_sym_9942]
  exact (aux_le_lem_3456 _ inf_le_left).trans ((c.aux_iff_lem_110 S).1 h m)

theorem aux_eq_lem_10094 (S : M.Sub Unit) (b : ℝ) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_8744 z z' S ⊓ z.step b) = aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ z.step b) := by
  simpa only [aux_eq_lem_13057, ← c.int.1 b] using c.aux_eq_lem_9098 ⌈b⌉ S
end AuxNs435

end aux_sym_10033.AuxNs3471
end aux_sym_4249
