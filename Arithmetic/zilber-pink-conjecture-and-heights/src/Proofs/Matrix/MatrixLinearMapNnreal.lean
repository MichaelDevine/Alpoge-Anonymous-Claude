module
public import Proofs.Measure.MeasureNnrealFinsetEq3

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

theorem aux_le_lem_1058 (m : ℤ) (S : M.Sub ι) : aux_sym_2433 z z' m S ≤ aux_sym_8744 z z' S := le_iSup (aux_sym_2433 z z' · S) m

theorem aux_eq_lem_13057 (U : M.Sub Unit) : (aux_sym_3244 fun _ : Unit => U) = U :=
  AuxStruct26.Sub.ext fun x => (aux_iff_lem_857 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem aux_eq_lem_171 {f g k : M.toAuxStruct26.subalgebraDef_25} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem aux_eq_lem_12882 (m : ℤ) (w : M.W) : (aux_decl_164 e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace AuxNs435
variable (c : AuxNs435 z z' R e)
include c

theorem aux_lem_614 {m : ℤ} {x : ι → M.W} : x ∈ (aux_sym_3244 fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [aux_iff_lem_857, ← c.aux_sym_4418 m, aux_iff_lem_651 (c.idem m)]
  exact forall_congr' fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem aux_iff_lem_193 {m : ℤ} {x : ι → M.W} :
    x ∈ (aux_sym_3244 fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.aux_lem_614 (m := m + 1)

theorem aux_iff_lem_655 {m : ℤ} {x : ι → M.W} : x ∈ (aux_sym_3244 fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [aux_iff_lem_857, ← c.aux_eq_lem_2530 m, aux_iff_lem_651 (c.aux_sym_6623 (m + 1))]
  exact forall_congr' fun _ => ⟨fun h => by simpa using h (), fun h _ => by simp [h]⟩

private theorem aux_eq_lem_5026 (m : ℤ) : (aux_sym_3244 fun _ : ι => z.step m) = (⊤ : M.Sub ι).linearMapDef_4 (e m) :=
  AuxStruct26.Sub.ext fun _ => c.aux_lem_614.trans (aux_iff_lem_651 (c.idem m)).symm

omit [Fintype ι] in
theorem finset_sum_eq_lem_92 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (aux_decl_164 e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.sum_eq_lem_422]
  rfl

theorem aux_iff_lem_1983 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (aux_sym_2433 z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (aux_decl_164 e m).1 (s i)) = x := by
  have idem := aux_eq_lem_171 (c.idem (m + 1))
  simp only [aux_sym_2433, aux_iff_lem_49, aux_iff_lem_4, c.aux_lem_614, c.aux_iff_lem_193, c.aux_iff_lem_655]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i => ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [aux_eq_lem_12882, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i => -(e (m + 1)).1 (s i), fun i => by simp [idem],
      funext fun i => by simp [aux_eq_lem_12882, fix, sub_eq_add_neg]⟩, fun i => by simp [aux_eq_lem_12882, fix, idem]⟩

theorem aux_sym_9942 (m : ℤ) (S : M.Sub ι) : aux_sym_2433 z z' m S = (S ⊓ aux_sym_3244 fun _ => z.step m).linearMapDef_4 (aux_decl_164 e m) :=
  AuxStruct26.Sub.ext fun _ => c.aux_iff_lem_1983.trans (by simp only [Sub.aux_iff_lem_152, aux_iff_lem_49, c.aux_lem_614, and_assoc])

theorem aux_lem_12392 {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (aux_sym_8744 z z' S).1 ↔ ∀ m, (fun i => (aux_decl_164 e m).1 (x i)) ∈ (aux_sym_2433 z z' m S).1 := by
  refine ⟨fun hx m =>
    (iSup_le fun l => ?_ : aux_sym_8744 z z' S ≤ (aux_sym_2433 z z' m S).linearMapComapDef_2 (aux_decl_164 e m)) hx, fun h => ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.aux_iff_lem_1983.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.aux_iff_lem_1983.2 ⟨s, hs, fix, funext fun i => (aux_eq_lem_171 (c.aux_eq_lem_8188 l) _).symm⟩
    · simp only [Sub.aux_iff_lem_262, aux_eq_lem_171 (c.aux_eq_zero_lem_2139 hl.symm)]
      exact zero_mem _
  · rw [← c.finset_sum_eq_lem_92 x]
    exact (aux_sym_8744 z z' S).1.sum_mem fun m _ => aux_le_lem_1058 m S (h m)

theorem aux_eq_lem_9739 (m : ℤ) (S : M.Sub ι) : aux_sym_2433 z z' m (aux_sym_8744 z z' S) = aux_sym_2433 z z' m S := by
  refine AuxStruct26.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.aux_iff_lem_1983.1 hx
  · exact c.aux_lem_12392.1 hs m
  · exact c.aux_iff_lem_1983.2 ⟨_, aux_le_lem_1058 m S hx, fun i => aux_eq_lem_171 (c.aux_eq_lem_3079 le_rfl) _,
      funext fun i => aux_eq_lem_171 (c.aux_eq_lem_8188 m) _⟩

theorem aux_lem_10467 (m : ℤ) (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => z.step m) =
    aux_sym_3844.aux_sym_6360 (aux_sym_2433 z z' m S) + aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ aux_sym_3244 fun _ => z.step m) ⊓ Sub.linearMapComapDef_2 (aux_decl_164 e m) ⊥ = S ⊓ aux_sym_3244 fun _ => z.step (m + 1 : ℤ) := by
    refine AuxStruct26.Sub.ext fun x => ?_
    simp only [aux_iff_lem_49, Sub.aux_iff_lem_262, aux_sym_334, c.aux_lem_614, funext_iff, Pi.zero_apply, aux_eq_lem_12882, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ => ⟨hs, fun i => (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ => ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i => by
      rw [← fix i, aux_eq_lem_171 (c.aux_eq_lem_464 (le_add_of_nonneg_right zero_le_one))]
    exact ⟨⟨hs, fix'⟩, fun i => (fix' i).trans (fix i).symm⟩
  rw [c.aux_sym_9942, ← ker]
  exact aux_sym_3844.aux_eq_lem_3533 _ _

theorem aux_eq_lem_9098 (m : ℤ) (S : M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_8744 z z' S ⊓ aux_sym_3244 fun _ => z.step m) = aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → aux_sym_3844.aux_sym_6360 (M := M) (T ⊓ aux_sym_3244 fun _ => z.step n) = 0 :=
    fun T n h => by rw [aux_eq_lem_9820 c.int h, aux_eq_lem_12432, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.aux_lem_10467 _ (aux_sym_8744 z z' S), c.aux_lem_10467 _ S, c.aux_eq_lem_9739, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.aux_lem_10467 _ (aux_sym_8744 z z' S), c.aux_lem_10467 _ S, c.aux_eq_lem_9739, sub_add_cancel, ih]

theorem aux_sym_6370 (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_sym_8744 z z' S) = aux_sym_3844.aux_sym_6360 S := by
  have := c.aux_eq_lem_9098 (-R) S
  rwa [aux_eq_lem_7361 c.int le_rfl, aux_eq_lem_13467, inf_top_eq, inf_top_eq] at this

theorem aux_sym_6579 : aux_sym_8744 z z' (⊤ : M.Sub ι) = ⊤ := aux_sym_3844.aux_eq_lem_8229 le_top (c.aux_sym_6370 ⊤).ge

theorem aux_eq_lem_2362 : aux_sym_8744 z z' (⊥ : M.Sub ι) = ⊥ := (aux_sym_3844.aux_eq_lem_8229 bot_le (c.aux_sym_6370 ⊥).le).symm

theorem le_of_matrix_lem_162 (t : Matrix κ ι K) (A : M.Sub ι) : (aux_sym_8744 z z' A).map t ≤ aux_sym_8744 z z' (A.map t) := by
  rw [aux_sym_8744, aux_sym_8744, aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_mono fun m => ?_
  rw [c.aux_sym_9942, c.aux_sym_9942, ← Sub.eq_of_matrix_lem_313]
  refine Sub.aux_le_lem_3456 _ ((le_of_matrix_lem_2 _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.aux_eq_lem_5026, c.aux_eq_lem_5026, ← Sub.eq_of_matrix_lem_313]
  exact Sub.aux_le_lem_3456 _ le_top

theorem le_of_matrix_lem_115 (t : Matrix κ ι K) (B : M.Sub κ) : aux_sym_8744 z z' (B.aux_sym_254 t) ≤ (aux_sym_8744 z z' B).aux_sym_254 t :=
  iff_of_matrix_lem_7.1 ((c.le_of_matrix_lem_162 t _).trans (aux_lem_27826 (iff_of_matrix_lem_7.2 le_rfl)))

theorem aux_lem_9808 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    aux_sym_2433 z z' m (A.aux_sym_6126 B) = (aux_sym_2433 z z' m A).aux_sym_6126 (aux_sym_2433 z z' m B) := by
  refine AuxStruct26.Sub.ext fun x => ?_
  simp only [c.aux_iff_lem_1983, Sub.aux_iff_lem_1132]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ => fix _, rfl⟩, _, hb, fun _ => fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, aux_sym_10896⟩, b, hb, fb, aux_sym_8738⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j => ?_, funext fun j => ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun aux_sym_10896 i, congrFun aux_sym_8738 k]

theorem aux_sym_8088 (A : M.Sub ι) (B : M.Sub κ) : aux_sym_8744 z z' (A.aux_sym_6126 B) = (aux_sym_8744 z z' A).aux_sym_6126 (aux_sym_8744 z z' B) :=
  AuxStruct26.Sub.ext fun _ => by simp only [c.aux_lem_12392, c.aux_lem_9808, Sub.aux_iff_lem_1132, forall_and]

theorem aux_lem_15713 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 z z' (aux_sym_8744 z z' S) :=
  (c.aux_iff_lem_110 _).2 fun m => Sub.aux_iff_lem_1027.2 fun _ hx => aux_le_lem_1058 m S (c.aux_lem_12392.1 hx m)

theorem aux_eq_lem_12962 {S : M.Sub Unit} (h : aux_sym_6440.AuxNs6352 z z' S) : aux_sym_8744 z z' S = S := by
  refine aux_sym_3844.aux_eq_lem_8229 (iSup_le fun m => ?_) (c.aux_sym_6370 S).ge
  rw [c.aux_sym_9942]
  exact (Sub.aux_le_lem_3456 _ inf_le_left).trans ((c.aux_iff_lem_110 S).1 h m)

theorem aux_eq_lem_10094 (S : M.Sub Unit) (b : ℝ) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_8744 z z' S ⊓ z.step b) = aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ z.step b) := by
  have := c.aux_eq_lem_9098 ⌈b⌉ S
  rwa [aux_eq_lem_13057, ← c.int.1 b] at this
end AuxNs435

end aux_sym_10033.AuxNs3471
end aux_sym_4249
