module

public import Proofs.Measure.MeasureFilterNnrealLe7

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

private theorem integral_eq_lem_70 : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem aux_lem_23579 (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂γ₂ = α ^ 2 + β ^ 2 := by
  have aux_sym_4725 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have aux_sym_7635 : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have c : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have e : (fun z : ℝ × ℝ => (α * z.1 + β * z.2) ^ 2) = fun z =>
      α ^ 2 * (z.1 ^ 2 * 1) + (2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) := by
    funext z; ring
  have j : Integrable (fun z : ℝ × ℝ => 2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) γ₂ :=
    ((aux_sym_7635.mul_prod aux_sym_7635).const_mul _).add ((c.mul_prod aux_sym_4725).const_mul _)
  rw [e, integral_add ((aux_sym_4725.mul_prod c).const_mul _) j,
    integral_add ((aux_sym_7635.mul_prod aux_sym_7635).const_mul _) ((c.mul_prod aux_sym_4725).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t),
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2), integral_eq_lem_70,
    integral_id_gaussianReal]
  simp

theorem aux_eq_lem_15296 (h : ∀ a b, val (x.step a ⊓ y.step b) = prodDef_43 p q r a b)
    (h0 : aux_sym_6129 x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1, q * z.1 + r * z.2)
  have : IsProbabilityMeasure (γ₂.map T) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hm : ∀ s, MeasurableSet s → (γ₂.map T).real s = γ₂.real (T ⁻¹' s) := fun s hs => by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) hs]
  have hl : aux_sym_6440.aux_decl_825 x y = γ₂.map T := aux_sym_6440.eq_of_measure_lem_10 x y fun a b => by
    rw [h, prodDef_43, hm _ (measurableSet_Ici.prod measurableSet_Ici)]; rfl
  have hpq : p * q = 0 := by
    have e1 : aux_sym_2804 x ^ 2 = p ^ 2 := by
      rw [aux_sym_6440.integral_eq_lem_94, ← aux_sym_6440.aux_eq_lem_11641 x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      simpa [T] using aux_lem_23579 p 0
    have e2 : aux_sym_2804 y ^ 2 = q ^ 2 + r ^ 2 := by
      rw [aux_sym_6440.integral_eq_lem_94, ← aux_sym_6440.aux_eq_lem_6242 x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      exact aux_lem_23579 q r
    have aux_sym_7858 : dist x y ^ 2 = (p - q) ^ 2 + r ^ 2 := by
      rw [aux_sym_6440.aux_sym_4449, hl, integral_map (by fun_prop) (by fun_prop)]
      convert aux_lem_23579 (p - q) (-r) using 2
      · funext z; simp only [T]; ring
      · ring
    have := h0; rw [aux_sym_6129, e1, e2, aux_sym_7858] at this; linarith
  rw [← aux_sym_6440.aux_eq_lem_4120 x y a, ← aux_sym_6440.aux_eq_lem_8665 x y b, ← aux_sym_6440.aux_eq_lem_1601, hl,
    hm _ (measurableSet_Ici.prod measurableSet_Ici),
    hm _ (measurableSet_Ici.prod MeasurableSet.univ),
    hm _ (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [T, Set.preimage, ha]
  · have e : ∀ (s t : Set ℝ),
        T ⁻¹' (s ×ˢ t) = ((fun u => p * u) ⁻¹' s) ×ˢ ((fun u => r * u) ⁻¹' t) :=
      fun s t => by ext z; simp [T]
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ,
      ENNReal.toReal_mul, mul_one, one_mul]

end Normal

private theorem eq_of_finset_lem_328 {g : auxDef_4947} {I I' : Finset aux_sym_247} (h : AuxNs4454 g I I') :
    (aux_sym_3124 I).move g.1 = aux_sym_3124 I' ∧ (aux_sym_90 I).move g.1 = aux_sym_90 I' := by
  obtain ⟨τ, hg, hinv, h_step_5657, -⟩ := h
  have key : ∀ n, n ∈ I ↔ auxDef_1269 τ n ∈ I' := fun n => by
    rw [← h_step_5657, Finset.mem_image]
    refine ⟨fun hn => ⟨n, hn, rfl⟩, fun ⟨m, hm, e⟩ => ?_⟩
    have := congrArg (auxDef_1269 τ) e
    rw [hinv, hinv] at this
    exact this ▸ hm
  have aux_sym_4494 : ∀ {J : Finset aux_sym_247} {ω ω' : aux_sym_1797}, aux_sym_3124 J ω ω' ↔ ∀ n ∈ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  have aux_sym_4208 : ∀ {J : Finset aux_sym_247} {ω ω' : aux_sym_1797}, aux_sym_90 J ω ω' ↔ ∀ n ∉ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  refine ⟨?_, ?_⟩ <;> ext a b
  · change aux_sym_3124 I (g.1.symm a) (g.1.symm b) ↔ aux_sym_3124 I' a b
    rw [aux_sym_4494, aux_sym_4494, hg]
    simp only [aux_sym_1069.aux_eq_lem_13566]
    exact ⟨fun H m hm => hinv m ▸ H (auxDef_1269 τ m) ((key _).2 (by rwa [hinv])),
      fun H n hn => H _ ((key n).1 hn)⟩
  · change aux_sym_90 I (g.1.symm a) (g.1.symm b) ↔ aux_sym_90 I' a b
    rw [aux_sym_4208, aux_sym_4208, hg]
    simp only [aux_sym_1069.aux_eq_lem_13566]
    exact ⟨fun H m hm =>
      hinv m ▸ H (auxDef_1269 τ m) fun h => hm (by simpa [hinv] using (key _).1 h),
      fun H n hn => H _ fun h => hn ((key n).2 h)⟩

theorem eq_of_finset_lem_435 {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I')
    (hd : Disjoint I I') (a b : ℝ) :
    aux_sym_6360 ((W.F x).step a ⊓ (W.F x').step b) = aux_sym_6360 ((W.F x).step a) * aux_sym_6360 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact aux_eq_lem_15296 (L := W.M.Sub Unit) hn (W.eq_zero_of_finset_lem_58 h h' hd) a b

theorem finset_exists_lem_21 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) :
    ∃ (g : ℕ → auxDef_4947) (J : ℕ → Finset aux_sym_247), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).AuxNs6217 (J i) := by
  obtain ⟨σ, J, hc, -⟩ := aux_lem_8330 (Finset.disjoint_empty_left I) ∅
  exact ⟨σ, J, hc.aux_sym_9193, fun i =>
    h.move (eq_of_finset_lem_328 (hc.aux_sym_8974 i)).1 (eq_of_finset_lem_328 (hc.aux_sym_8974 i)).2⟩

theorem finset_i_union_lem_2 {J : ℕ → Finset aux_sym_247} (h : Pairwise fun i j => Disjoint (J i) (J j))
    (N : ℕ) : Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.mp hi).ne

theorem aux_lem_18069 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : AuxNs3846 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, aux_sym_5952, hgx⟩ := finset_exists_lem_21 hI
  have aux_sym_4717 : ∀ i, g i • W.F x = W.F (aux_sym_1917.move (g i : Equiv.Perm aux_sym_1797) x) :=
    fun i => W.aux_eq_lem_11722 (g i) ⟨I, hI⟩
  have hsum : ∀ n, ∃ y : aux_sym_1917 aux_sym_247, y.AuxNs6217 ((Finset.range n).biUnion J) ∧
      aux_sym_1256.aux_sym_5842 (fun i => g i • W.F x) n = W.F y := by
    intro n; induction n with
    | zero => exact ⟨aux_sym_1917.aux_sym_256, aux_sym_1917.aux_lem_14245, by rw [W.aux_sym_7334]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (aux_sym_1917.move (g n : Equiv.Perm aux_sym_1797) x), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (finset_i_union_lem_2 aux_sym_5952 n)
      · rw [W.add _ _ _ _ hy (hgx n) (finset_i_union_lem_2 aux_sym_5952 n), ← hy', ← aux_sym_4717]; rfl
  refine aux_lem_30020 g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', aux_sym_4717]
  exact W.eq_zero_of_finset_lem_58 hy (hgx N) (finset_i_union_lem_2 aux_sym_5952 N)

theorem eq_zero_of_finset_lem_11 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) {y : W.M.F}
    (hy : AuxNs1285 W I y) : aux_sym_6129 (W.F x) y = 0 := by
  refine aux_eq_zero_lem_1630 (aux_lem_18069 ⟨I, h⟩) (of_finset_lem_295 h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩
  rw [aux_eq_lem_5841 fun a => by rw [inf_comm, mul_comm]; exact eq_of_finset_lem_435 h hx' hd a b,
    (W.aux_eq_zero_lem_665 ⟨I, h⟩).1, mul_zero]

def auxDef_6086 (U : W.M.Sub Unit) : W.M.F := (aux_sym_6440.aux_sym_294 U).aux_sym_366 (-aux_sym_6360 U)

private theorem aux_eq_lem_9400 (U V : W.M.Sub Unit) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 U) (auxDef_6086 V) = aux_sym_6360 (U ⊓ V) - aux_sym_6360 U * aux_sym_6360 V := by
  rw [auxDef_6086, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_4130, aux_sym_6440.aux_eq_lem_8348]
  change val (U ⊓ V) + -aux_sym_6360 V * val U = val (U ⊓ V) - val U * aux_sym_6360 V; ring

theorem aux_eq_lem_1026 (g : auxDef_4947) (U : W.M.Sub Unit) : g • auxDef_6086 U = auxDef_6086 ((W.act.hom g).app Unit U) :=
  aux_sym_6440.ext <| funext fun a => by
    simp only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406, auxDef_6086, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_4019,
      W.fld_1840 g Unit U]
    split_ifs <;> first | rfl | exact AuxStruct26.Hom.aux_eq_lem_15408 _ | exact AuxStruct26.Hom.aux_sym_7875 _

theorem aux_eq_lem_16329 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    aux_sym_6865 (auxDef_6086 U) S = aux_sym_6360 (M := W.M) (S ⊓ U.pow ι) - aux_sym_6360 S * aux_sym_6360 U := by
  rw [auxDef_6086, aux_eq_lem_16054]; ring

theorem aux_eq_lem_9380 (U : W.M.Sub Unit) (y : W.M.F) :
    aux_sym_6129 (auxDef_6086 U) y = aux_sym_6129 (aux_sym_6440.aux_sym_294 U) y - aux_sym_6360 U * y.aux_sym_181 := by
  rw [auxDef_6086, aux_sym_6440.aux_eq_lem_2540]; ring

theorem aux_eq_zero_lem_1775 {U V : W.M.Sub Unit} (h : aux_sym_6360 (U ⊓ V) = aux_sym_6360 U * aux_sym_6360 V) :
    aux_sym_6129 (auxDef_6086 U) (auxDef_6086 V) = 0 := by
  rw [aux_eq_lem_9380, aux_eq_lem_9400, h, auxDef_6086, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_eq_lem_8348,
    show aux_sym_4249.aux_sym_127 (W.M.Sub Unit) = 1 from W.mass]
  change aux_sym_6360 U * aux_sym_6360 V - aux_sym_6360 U * aux_sym_6360 V - aux_sym_6360 U * (aux_sym_6360 V + -aux_sym_6360 V * 1) = 0
  ring

theorem of_finset_lem_53 {I : Finset aux_sym_247} {y : W.M.F} (h : AuxNs6681 I y) (a : ℝ) :
    AuxNs6681 I (auxDef_6086 (y.step a)) := by
  intro g I' hg hd
  rw [aux_eq_lem_1026, ← aux_eq_lem_12783, h g I' hg hd]

theorem of_finset_lem_175 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (a : ℝ) {y z : W.M.F}
    (hy : AuxNs1285 W I y) (hz : AuxNs1285 W I z) :
    aux_sym_6129 (auxDef_6086 ((W.F x).step a)) (y ⊞₂ z) =
      aux_sym_6129 (auxDef_6086 ((W.F x).step a)) y + aux_sym_6129 (auxDef_6086 ((W.F x).step a)) z := by
  have hF : aux_sym_6129 (W.F x) (y ⊞₂ z) = aux_sym_6129 (W.F x) y + aux_sym_6129 (W.F x) z := by
    rw [eq_zero_of_finset_lem_11 h ((of_finset_lem_292 I).1.box y hy z hz), eq_zero_of_finset_lem_11 h hy, eq_zero_of_finset_lem_11 h hz, add_zero]
  rw [aux_eq_lem_9380, aux_eq_lem_9380, aux_eq_lem_9380, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_eq_lem_13481 hF a]; ring

variable [W.IsDense]

theorem of_finset_lem_288 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (a : ℝ) :
    AuxNs3846 (auxDef_6086 ((W.F x).step a)) := by
  obtain ⟨g, J, aux_sym_5952, hgx⟩ := finset_exists_lem_21 h
  have hz : ∀ i, g i • auxDef_6086 ((W.F x).step a) = auxDef_6086 ((W.F (aux_sym_1917.move (g i) x)).step a) :=
    fun i => by rw [aux_eq_lem_1026, W.aux_sym_9433 (g i) x a ⟨I, h⟩]
  have off : ∀ {N i}, i ≠ N → AuxNs1285 W (J N) (g i • auxDef_6086 ((W.F x).step a)) := fun hi => by
    rw [hz]
    exact AuxNs6681.aux_sym_90 (of_finset_lem_53 (of_finset_lem_247 (hgx _)) a) (aux_sym_5952 hi.symm)
  refine aux_lem_30020 g fun N => ?_
  rw [aux_sym_876, hz N]
  suffices ∀ n ≤ N, aux_sym_6129 (auxDef_6086 ((W.F (aux_sym_1917.move (g N) x)).step a))
      (aux_sym_1256.aux_sym_5842 (fun i => g i • auxDef_6086 ((W.F x).step a)) n) = 0 from this N le_rfl
  intro n hn
  induction n with
  | zero => exact aux_eq_zero_lem_235 _
  | succ n ih =>
    rw [aux_sym_1256.aux_sym_5842, of_finset_lem_175 (hgx N) a
      (AuxNs5943.aux_sym_5842 (of_finset_lem_292 _).1 fun i hi => off (by omega))
      (off (by omega)), ih (by omega), hz n,
      aux_eq_zero_lem_1775 (eq_of_finset_lem_435 (hgx N) (hgx n) (aux_sym_5952 (by omega)) a a), add_zero]

theorem eq_of_finset_lem_389 {I : Finset aux_sym_247} {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F I)
    {S : W.M.Sub ι} (hS : AuxNs5562 W I S) : aux_sym_6360 (M := W.M) (S ⊓ U.pow ι) = aux_sym_6360 S * aux_sym_6360 U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := AuxStruct26.Sub.pow ι ((W.F x).step a)
  set l := aux_sym_6360 ((W.F x).step a)
  have word : ∀ B, AuxStruct26.AuxNs457 (finsetDef_246 W I) ι B → aux_sym_6360 (B ⊓ X) = aux_sym_6360 B * l := fun B hB =>
    sub_eq_zero.1 <| (aux_eq_lem_16329 _ B).symm.trans <| eq_zero_of_finset_lem_50 (of_finset_lem_288 hx a)
      (of_finset_lem_53 (of_finset_lem_247 hx) a) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [aux_eq_lem_9400, eq_of_finset_lem_435 hx' hx hd.symm b a, sub_self]) hB
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |aux_sym_6360 (S ⊓ X) - aux_sym_6360 (B ⊓ X)| ≤ _ :=
    (AuxStruct315.aux_le_lem_3476 _ _).trans (AuxStruct315.aux_le_lem_9678 S B X)
  have h2 : |aux_sym_6360 S - aux_sym_6360 B| * |l| ≤ _ :=
    mul_le_mul_of_nonneg_right (AuxStruct315.aux_le_lem_3476 S B) (abs_nonneg l)
  have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |l|)).1 hd
  nlinarith [abs_sub (aux_sym_6360 (S ⊓ X) - aux_sym_6360 (B ⊓ X)) ((aux_sym_6360 S - aux_sym_6360 B) * l), abs_mul (aux_sym_6360 S - aux_sym_6360 B) l,
    congrArg abs (show aux_sym_6360 (S ⊓ X) - aux_sym_6360 S * l = aux_sym_6360 (S ⊓ X) - aux_sym_6360 (B ⊓ X) - (aux_sym_6360 S - aux_sym_6360 B) * l by
      rw [word B hB]; ring)]

theorem eq_zero_of_finset_lem_32 {I : Finset aux_sym_247} {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x)
    (hy : AuxNs1285 W I y) : aux_sym_6129 x y = 0 := by
  refine aux_eq_zero_lem_1630 hN hx (fun U hU => ?_) hy
  obtain ⟨I', hd, hU⟩ := hU
  rw [aux_eq_lem_5841 (fun a => ?_), aux_eq_zero_lem_1856 hN, mul_zero]
  simpa [AuxStruct26.Sub.aux_eq_lem_16223, inf_comm, mul_comm] using eq_of_finset_lem_389 hU (AuxNs6681.aux_sym_90 hx hd.symm a)

end aux_sym_4249.aux_sym_1256
