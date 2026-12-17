module

public import Proofs.Measure.MeasureFilterNnrealLe2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_3844
variable {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem aux_eq_lem_2758 (h : ∀ a b, val (x.step a ⊓ y.step b) = prodDef_43 p q r a b) :
    aux_sym_6440.aux_decl_825 x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem aux_sym_6871 (h : ∀ a b, val (x.step a ⊓ y.step b) = prodDef_43 p q r a b) : aux_sym_6129 x y = p * q := by
  have aux_sym_1247 : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := aux_sym_1247.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [aux_sym_6440.aux_sym_4277, aux_eq_lem_2758 h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((aux_sym_1247.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem aux_eq_lem_15296 (h : ∀ a b, val (x.step a ⊓ y.step b) = prodDef_43 p q r a b) (h0 : aux_sym_6129 x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← aux_sym_6440.aux_eq_lem_4120 x y, aux_eq_lem_2758 h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← aux_sym_6440.aux_eq_lem_8665 x y, aux_eq_lem_2758 h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, prodDef_43]
  rcases mul_eq_zero.1 ((aux_sym_6871 h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem eq_of_finset_lem_435 {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I')
    (hd : Disjoint I I') (a b : ℝ) :
    aux_sym_6360 ((W.F x).step a ⊓ (W.F x').step b) = aux_sym_6360 ((W.F x).step a) * aux_sym_6360 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact aux_eq_lem_15296 hn (W.eq_zero_of_finset_lem_58 h h' hd) a b

theorem finset_exists_lem_21 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) :
    ∃ (g : ℕ → auxDef_4947) (J : ℕ → Finset aux_sym_247), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).AuxNs6217 (J i) := by
  choose g _ _ hg using fun c => eq_of_finset_lem_372 c I
  refine ⟨g, fun c => I.image (aux_sym_247.aux_sym_240 c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.aux_decl_2 c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (aux_sym_247.aux_lem_20930 e).1.symm

theorem finset_i_union_lem_2 {J : ℕ → Finset aux_sym_247} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem aux_lem_18069 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : AuxNs3846 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, aux_sym_5952, on⟩ := finset_exists_lem_21 hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.aux_eq_lem_11722 (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : aux_sym_1917 aux_sym_247, y.AuxNs6217 ((Finset.range N).biUnion J) ∧
      aux_sym_5842 (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.aux_sym_256, aux_sym_1917.aux_lem_14245, W.aux_sym_7334.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, aux_sym_5223⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (finset_i_union_lem_2 aux_sym_5952 N)
      · rw [aux_sym_5842, aux_sym_5223, e, W.add _ _ _ _ hy (on N) (finset_i_union_lem_2 aux_sym_5952 N)]
  refine aux_lem_30020 g fun N => ?_
  obtain ⟨y, hy, aux_sym_5223⟩ := sum N
  rw [aux_sym_5223, e, W.eq_zero_of_finset_lem_58 hy (on N) (finset_i_union_lem_2 aux_sym_5952 N)]

theorem eq_zero_of_finset_lem_11 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) {y : W.M.F} (hy : AuxNs1285 W I y) :
    aux_sym_6129 (W.F x) y = 0 := by
  refine aux_eq_zero_lem_1630 (aux_lem_18069 ⟨I, h⟩) (of_finset_lem_295 h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [aux_eq_lem_5841 (eq_of_finset_lem_435 h' h hd.symm b), (W.aux_eq_zero_lem_665 ⟨I, h⟩).1, mul_zero]

def auxDef_6086 (U : W.M.Sub Unit) : W.M.F := (aux_sym_6440.aux_sym_294 U).aux_sym_366 (-aux_sym_6360 U)

theorem aux_eq_lem_1026 (g : auxDef_4947) (U : W.M.Sub Unit) : g • auxDef_6086 U = auxDef_6086 ((W.act.hom g).app Unit U) := by
  rw [auxDef_6086, auxDef_6086, W.fld_1840, W.aux_eq_lem_22, W.aux_eq_lem_2644]
  exact congrArg (aux_sym_6440.aux_sym_366 · _)
    (aux_sym_6440.aux_eq_lem_1166 _ (W.fld_1840 g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem aux_eq_lem_16329 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    aux_sym_6865 (auxDef_6086 U) S = aux_sym_6360 (M := W.M) (S ⊓ U.pow ι) - aux_sym_6360 S * aux_sym_6360 U := by
  rw [auxDef_6086, aux_eq_lem_16054]; ring

theorem aux_eq_lem_9380 (U : W.M.Sub Unit) (y : W.M.F) : aux_sym_6129 (auxDef_6086 U) y = aux_sym_6129 (aux_sym_6440.aux_sym_294 U) y - aux_sym_6360 U * y.aux_sym_181 := by
  rw [auxDef_6086, aux_sym_6440.aux_eq_lem_2540]; ring

theorem aux_eq_zero_lem_1775 {U V : W.M.Sub Unit} (h : aux_sym_6360 (U ⊓ V) = aux_sym_6360 U * aux_sym_6360 V) : aux_sym_6129 (auxDef_6086 U) (auxDef_6086 V) = 0 := by
  have m : aux_sym_127 (W.M.Sub Unit) = 1 := W.mass
  rw [aux_eq_lem_9380, auxDef_6086, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_4130, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_eq_lem_8348, aux_sym_6440.aux_eq_lem_8348, m]
  simp only [aux_eq_lem_4150, h]
  ring

theorem of_finset_lem_53 {I : Finset aux_sym_247} {y : W.M.F} (h : AuxNs6681 I y) (a : ℝ) : AuxNs6681 I (auxDef_6086 (y.step a)) :=
  fun g J hg hd => by rw [aux_eq_lem_1026, ← W.aux_sym_4406, ← W.aux_eq_lem_22, h g J hg hd]

theorem of_finset_lem_175 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (a : ℝ) {y z : W.M.F}
    (hy : AuxNs1285 W I y) (hz : AuxNs1285 W I z) :
    aux_sym_6129 (auxDef_6086 ((W.F x).step a)) (y ⊞₂ z) = aux_sym_6129 (auxDef_6086 ((W.F x).step a)) y + aux_sym_6129 (auxDef_6086 ((W.F x).step a)) z := by
  have add : aux_sym_6129 (W.F x) (y ⊞₂ z) = aux_sym_6129 (W.F x) y + aux_sym_6129 (W.F x) z := by
    rw [eq_zero_of_finset_lem_11 h hy, eq_zero_of_finset_lem_11 h hz, eq_zero_of_finset_lem_11 h ((of_finset_lem_292 I).1.box y hy z hz), add_zero]
  simp only [aux_eq_lem_9380, aux_sym_6440.aux_eq_lem_13481 add, aux_sym_6440.aux_eq_lem_2289]
  ring

variable [W.IsDense]

theorem of_finset_lem_288 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (a : ℝ) : AuxNs3846 (auxDef_6086 ((W.F x).step a)) := by
  obtain ⟨g, J, aux_sym_5952, on⟩ := finset_exists_lem_21 h
  have e : ∀ i, g i • auxDef_6086 ((W.F x).step a) = auxDef_6086 ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [aux_eq_lem_1026, W.aux_sym_9433 _ _ _ ⟨I, h⟩]
  refine aux_lem_30020 g fun N => ?_
  simp only [e]
  have off : ∀ i < N, AuxNs1285 W (J N) (auxDef_6086 ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (of_finset_lem_53 (of_finset_lem_295 (on i)) a).aux_sym_90 (aux_sym_5952 hi.ne')
  have part : ∀ n ≤ N, aux_sym_6129 (auxDef_6086 ((W.F (x.move (g N).1)).step a))
      (aux_sym_5842 (fun i => auxDef_6086 ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact aux_eq_zero_lem_235 _
    | succ n ih =>
      rw [aux_sym_5842, of_finset_lem_175 (on N) a ((of_finset_lem_292 _).1.aux_sym_5842 fun i hi => off i (by omega)) (off n hn),
        ih (by omega), aux_eq_zero_lem_1775 (eq_of_finset_lem_435 (on N) (on n) (aux_sym_5952 (by omega)) a a), add_zero]
  rw [aux_sym_876, part N le_rfl]

theorem eq_of_finset_lem_389 {I : Finset aux_sym_247} {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F I)
    {S : W.M.Sub ι} (hS : AuxNs5562 W I S) : aux_sym_6360 (M := W.M) (S ⊓ U.pow ι) = aux_sym_6360 S * aux_sym_6360 U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, AuxStruct26.AuxNs457 (finsetDef_246 W I) ι T → aux_sym_6360 (M := W.M) (T ⊓ U.pow ι) = aux_sym_6360 T * aux_sym_6360 U := by
    intro T hT
    rw [← sub_eq_zero, ← aux_eq_lem_16329]
    refine eq_zero_of_finset_lem_50 (of_finset_lem_288 h a) (of_finset_lem_53 (of_finset_lem_295 h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← aux_eq_lem_8702, aux_eq_lem_16329, AuxStruct26.Sub.aux_eq_lem_16223, eq_of_finset_lem_435 h' h hd.symm, sub_self]
  have le : aux_sym_6360 U ≤ 1 := (aux_le_lem_1915 le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, aux_sym_3679⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := AuxStruct315.aux_le_lem_4194 (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := AuxStruct315.aux_le_lem_10135 S T
  simp only [aux_eq_lem_4150, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |aux_sym_6360 T * aux_sym_6360 U - aux_sym_6360 S * aux_sym_6360 U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (aux_le_lem_9167 U)]
    nlinarith [abs_nonneg (aux_sym_6360 S - aux_sym_6360 T)]
  linarith [abs_sub_le (aux_sym_6360 (M := W.M) (S ⊓ U.pow ι)) (aux_sym_6360 T * aux_sym_6360 U) (aux_sym_6360 S * aux_sym_6360 U)]

theorem eq_zero_of_finset_lem_32 {I : Finset aux_sym_247} {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs1285 W I y) :
    aux_sym_6129 x y = 0 := by
  refine aux_eq_zero_lem_1630 hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [aux_eq_lem_5841 fun a => ?_, aux_eq_zero_lem_1856 hN, mul_zero]
  have := eq_of_finset_lem_389 hU (hx.aux_sym_90 hd.symm a)
  rwa [AuxStruct26.Sub.aux_eq_lem_16223, inf_comm, mul_comm] at this

end aux_sym_4249.aux_sym_1256
