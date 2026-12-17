module
public import Proofs.Measure.MeasureIdealTendsto
public import Proofs.Convex.ConvexMeasureIntegrableLe3

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {n n' : B.T.toAuxStruct262.X}

private theorem aux_mem_lem_2553 (T : aux_sym_4249.aux_sym_223) : T.o ∈ T.C Unit :=
  T.fld_1412 Unit (by simpa only [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using T.aux_sym_2712 Unit)

private theorem aux_lem_25846 {T : aux_sym_4249.aux_sym_223} {Λ : T.Sub Unit} (h : AuxNs311 T Λ) (t : ℝ) : AuxNs311 T (T.aux_sym_9569 t Λ) := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  have ho := aux_mem_lem_2553 T
  have hΛ := T.fld_1412 Unit hL
  have hlo : T.aux_sym_9569 (φ + |t|) T.o ≤ T.aux_sym_9569 t Λ :=
    calc T.aux_sym_9569 (φ + |t|) T.o ≤ T.aux_sym_9569 (t + φ) T.o :=
          aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith [le_abs_self t, neg_abs_le t]) ho
      _ = T.aux_sym_9569 t (T.aux_sym_9569 φ T.o) := aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ ho
      _ ≤ T.aux_sym_9569 t Λ := (aux_sym_4249.aux_sym_223.aux_sym_4375 t (T.aux_sym_7336 _ _ ho) hΛ).2 h1
  have aux_sym_10764 : T.aux_sym_9569 t Λ ≤ T.aux_sym_9569 (-(φ + |t|)) T.o :=
    calc T.aux_sym_9569 t Λ ≤ T.aux_sym_9569 t (T.aux_sym_9569 (-φ) T.o) := (aux_sym_4249.aux_sym_223.aux_sym_4375 t hΛ (T.aux_sym_7336 _ _ ho)).2 h2
      _ = T.aux_sym_9569 (t + -φ) T.o := (aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ ho).symm
      _ ≤ T.aux_sym_9569 (-(φ + |t|)) T.o := aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith [le_abs_self t, neg_abs_le t]) ho
  exact ⟨aux_sym_4249.aux_sym_223.aux_mem_lem_1060 t hL, φ + |t|, hlo, aux_sym_10764⟩

private theorem aux_lem_24322 {T : aux_sym_4249.aux_sym_223} {Λ Λ' : T.Sub Unit} (h : AuxNs311 T Λ) (h' : AuxNs311 T Λ') :
    AuxNs311 T (Λ ⊓ Λ') := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  obtain ⟨hL', φ', h_step_48525, -⟩ := h'
  have ho := aux_mem_lem_2553 T
  exact ⟨(T.L Unit).inf_mem hL hL', max φ φ',
    le_inf ((aux_sym_4249.aux_sym_223.aux_sym_9837 (le_max_left φ φ') ho).trans h1)
      ((aux_sym_4249.aux_sym_223.aux_sym_9837 (le_max_right φ φ') ho).trans h_step_48525),
    inf_le_left.trans (h2.trans (aux_sym_4249.aux_sym_223.aux_sym_9837 (neg_le_neg (le_max_left φ φ')) ho))⟩

private def auxDef_3877 {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ) (w : M.F) : B.T.toAuxStruct262.X :=
  aux_sym_79 h ((B.aux_sym_4025 Λ h).aux_sym_195.fld_2693 w)

private theorem aux_eq_lem_10945 {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ) (w : M.F) :
    (auxDef_3877 h w).pt.1 = ((B.aux_sym_4025 Λ h).aux_sym_195.fld_2693 w).pt.1 := by
  unfold auxDef_3877
  exact aux_eq_lem_5090 h _

private theorem aux_lem_27020 {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ) {w : M.F}
    (hw : (Set.range w.step).Finite) :
    IsLUB (Set.range fun β : ℝ => B.T.aux_sym_9569 (-β) (auxDef_10758 h (B.aux_sym_2528 (w.step β))))
      ((B.aux_sym_4025 Λ h).aux_sym_195.fld_2693 w).pt.1 :=
  (B.aux_sym_4025 Λ h).aux_sym_195.fld_791 w hw

private theorem aux_lem_10970 {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ) {w : M.F} (hw : (Set.range w.step).Finite)
    {E : ℝ} (hE : aux_sym_2926 h ≤ E) :
    IsLUB (Set.range fun β : ℝ => B.T.aux_sym_9569 (-β) (Λ ⊓ B.T.aux_sym_9569 (-E) (B.aux_sym_2528 (w.step β)))) (auxDef_3877 h w).pt.1 := by
  have e : ∀ β, auxDef_10758 h (B.aux_sym_2528 (w.step β)) = Λ ⊓ B.T.aux_sym_9569 (-E) (B.aux_sym_2528 (w.step β)) := fun β => by
    rw [← aux_eq_lem_14340 h (B.fld_288 _).1 hE, aux_sym_4249.aux_sym_223.aux_eq_lem_16223]
  rw [aux_eq_lem_10945]
  simp only [← e]
  exact aux_lem_27020 h hw

private theorem aux_eq_lem_14788 {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ) (w : M.F) :
    B.T.toAuxStruct262.aux_sym_10069 (auxDef_3877 h w).pt.1 = B.T.toAuxStruct262.aux_sym_10069 Λ + w.aux_sym_181 := by
  have h1 : (B.T.aux_sym_4025 Λ h).toAuxStruct262.aux_sym_10069 ((B.aux_sym_4025 Λ h).aux_sym_195.fld_2693 w).pt.1 = w.aux_sym_181 :=
    (B.aux_sym_4025 Λ h).aux_sym_195.aux_eq_lem_679 w
  rw [card_eq_lem_6 h ((B.aux_sym_4025 Λ h).aux_sym_195.fld_2693 w).pt.2] at h1
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [aux_eq_lem_10945]
  linarith

private theorem aux_le_lem_2213 {Λ₁ Λ₂ : B.T.Sub Unit} (h₁ : AuxNs311 B.T Λ₁) (h₂ : AuxNs311 B.T Λ₂) (hle : Λ₁ ≤ Λ₂)
    {w : M.F} (hw : (Set.range w.step).Finite) : (auxDef_3877 h₁ w).pt.1 ≤ (auxDef_3877 h₂ w).pt.1 := by
  have l₂ := aux_lem_10970 h₂ hw (le_max_right (aux_sym_2926 h₁) (aux_sym_2926 h₂))
  refine (aux_lem_10970 h₁ hw (le_max_left (aux_sym_2926 h₁) (aux_sym_2926 h₂))).2 ?_
  rintro _ ⟨β, rfl⟩
  refine le_trans ?_ (l₂.1 ⟨β, rfl⟩)
  have hX := B.T.aux_sym_7336 (-max (aux_sym_2926 h₁) (aux_sym_2926 h₂)) _ (B.fld_288 (w.step β)).1.1
  exact (aux_sym_4249.aux_sym_223.aux_sym_4375 (-β) ((B.T.C Unit).inf_mem (B.T.fld_1412 Unit h₁.1) hX)
    ((B.T.C Unit).inf_mem (B.T.fld_1412 Unit h₂.1) hX)).2 (inf_le_inf_right _ hle)

private theorem aux_eq_lem_2528 (t β E : ℝ) {Λ S : B.T.Sub Unit} (hΛ : Λ ∈ B.T.C Unit) (hS : S ∈ B.T.C Unit) :
    B.T.aux_sym_9569 t (B.T.aux_sym_9569 (-β) (Λ ⊓ B.T.aux_sym_9569 (-(E + t)) S)) = B.T.aux_sym_9569 (-β) (B.T.aux_sym_9569 t Λ ⊓ B.T.aux_sym_9569 (-E) S) := by
  have hX : Λ ⊓ B.T.aux_sym_9569 (-(E + t)) S ∈ B.T.C Unit := (B.T.C Unit).inf_mem hΛ (B.T.aux_sym_7336 _ S hS)
  rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hX, show t + -β = -β + t by ring, aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hX,
    aux_sym_4249.aux_sym_223.aux_eq_lem_5686 _ hΛ (B.T.aux_sym_7336 _ S hS), ← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hS, show t + -(E + t) = -E by ring]

private theorem aux_eq_lem_13242 {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ) (t : ℝ) (ht : AuxNs311 B.T (B.T.aux_sym_9569 t Λ))
    {w : M.F} (hw : (Set.range w.step).Finite) : (auxDef_3877 ht w).pt.1 = B.T.aux_sym_9569 t (auxDef_3877 h w).pt.1 := by
  obtain ⟨E, hE, h_step_42058⟩ : ∃ E, aux_sym_2926 ht ≤ E ∧ aux_sym_2926 h ≤ E + t :=
    ⟨aux_sym_2926 ht + aux_sym_2926 h + |t|, by linarith [aux_le_lem_885 h, abs_nonneg t],
      by linarith [aux_le_lem_885 ht, neg_abs_le t]⟩
  have lt := aux_lem_10970 ht hw hE
  have l := aux_lem_10970 h hw h_step_42058
  have hΛ := B.T.fld_1412 Unit h.1
  have hS : ∀ β, B.aux_sym_2528 (w.step β) ∈ B.T.C Unit := fun β => (B.fld_288 _).1.1
  have hf : ∀ β, B.T.aux_sym_9569 (-β) (Λ ⊓ B.T.aux_sym_9569 (-(E + t)) (B.aux_sym_2528 (w.step β))) ∈ B.T.C Unit := fun β =>
    B.T.aux_sym_7336 _ _ ((B.T.C Unit).inf_mem hΛ (B.T.aux_sym_7336 _ _ (hS β)))
  have hU := B.T.fld_1412 Unit (auxDef_3877 h w).pt.2
  have hU' := B.T.fld_1412 Unit (auxDef_3877 ht w).pt.2
  apply le_antisymm
  · apply lt.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [← aux_eq_lem_2528 t β E hΛ (hS β)]
    exact (aux_sym_4249.aux_sym_223.aux_sym_4375 t (hf β) hU).2 (l.1 ⟨β, rfl⟩)
  · have h1 : (auxDef_3877 h w).pt.1 ≤ B.T.aux_sym_9569 (-t) (auxDef_3877 ht w).pt.1 := by
      apply l.2
      rintro _ ⟨β, rfl⟩
      dsimp only
      have hb := lt.1 ⟨β, rfl⟩
      dsimp only at hb
      rw [← aux_eq_lem_2528 t β E hΛ (hS β)] at hb
      have e : B.T.aux_sym_9569 (-t) (B.T.aux_sym_9569 t (B.T.aux_sym_9569 (-β) (Λ ⊓ B.T.aux_sym_9569 (-(E + t)) (B.aux_sym_2528 (w.step β))))) =
          B.T.aux_sym_9569 (-β) (Λ ⊓ B.T.aux_sym_9569 (-(E + t)) (B.aux_sym_2528 (w.step β))) := by
        rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ (hf β), neg_add_cancel, aux_sym_4249.aux_sym_223.aux_eq_lem_845 (hf β)]
      rw [← e]
      exact (aux_sym_4249.aux_sym_223.aux_sym_4375 (-t) (B.T.aux_sym_7336 _ _ (hf β)) hU').2 hb
    calc B.T.aux_sym_9569 t (auxDef_3877 h w).pt.1 ≤ B.T.aux_sym_9569 t (B.T.aux_sym_9569 (-t) (auxDef_3877 ht w).pt.1) :=
          (aux_sym_4249.aux_sym_223.aux_sym_4375 t hU (B.T.aux_sym_7336 _ _ hU')).2 h1
      _ = (auxDef_3877 ht w).pt.1 := by
          rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hU', add_neg_cancel, aux_sym_4249.aux_sym_223.aux_eq_lem_845 hU']

private theorem aux_le_lem_1690 {x x' : B.T.toAuxStruct262.X} (hx : AuxNs311 B.T x.pt.1) (hx' : AuxNs311 B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) (r : ℝ) :
    AuxNs423.aux_sym_3447 (auxDef_3877 hx w) (auxDef_3877 hx' w) r ≤ AuxNs423.aux_sym_3447 x x' r := by
  have h_step_45126 : ∀ A : B.T.L Unit, (AuxNs3889.shift r A).1 = B.T.aux_sym_9569 (-r) A.1 := fun A => by
    rw [B.T.fld_178, neg_neg]
    rfl
  have h'' := aux_lem_25846 hx' (-r)
  have h0 := aux_lem_24322 hx h''
  have hb : AuxNs3889.shift r (auxDef_3877 hx' w).pt = (auxDef_3877 h'' w).pt :=
    Subtype.ext (by rw [h_step_45126, aux_eq_lem_13242 hx' (-r) h'' hw])
  have hca : (auxDef_3877 h0 w).pt ≤ (auxDef_3877 hx w).pt := aux_le_lem_2213 h0 hx inf_le_left hw
  have hcb : (auxDef_3877 h0 w).pt ≤ (auxDef_3877 h'' w).pt := aux_le_lem_2213 h0 h'' inf_le_right hw
  have aux_sym_6589 : ∀ A : B.T.L Unit, AuxStruct315.val A = B.T.toAuxStruct262.aux_sym_10069 A.1 := fun A => rfl
  unfold AuxNs423.aux_sym_3447
  rw [hb]
  refine (AuxStruct315.aux_le_lem_9646 _ hcb).trans (le_of_eq ?_)
  simp only [AuxStruct315.rel]
  rw [inf_eq_right.2 hca]
  simp only [aux_sym_6589, Sublattice.coe_inf, aux_eq_lem_14788, h_step_45126]
  ring

private theorem dist_le_lem_196 {x x' : B.T.toAuxStruct262.X} (hx : AuxNs311 B.T x.pt.1) (hx' : AuxNs311 B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) : dist (auxDef_3877 hx w) (auxDef_3877 hx' w) ≤ dist x x' := by
  show AuxNs423.aux_sym_6416 _ _ ≤ AuxNs423.aux_sym_6416 _ _
  unfold AuxNs423.aux_sym_6416
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact MeasureTheory.setIntegral_mono_on
    ((AuxNs423.integrable_lem_74 _ _).add (AuxNs423.integrable_lem_74 _ _))
    ((AuxNs423.integrable_lem_74 _ _).add (AuxNs423.integrable_lem_74 _ _)) measurableSet_Ioi
    fun r _ => add_le_add (aux_le_lem_1690 hx hx' hw r) (aux_le_lem_1690 hx' hx hw r)

theorem dist_le_lem_213 (h : AuxNs311 B.T n.pt.1) (h' : AuxNs311 B.T n'.pt.1) (hn : B.aux_sym_195.aux_sym_10069 n = 0)
    (hn' : B.aux_sym_195.aux_sym_10069 n' = 0) (z : M.F) : dist (aux_sym_7026 B n z) (aux_sym_7026 B n' z) ≤ dist n n' := by
  have aux_sym_446 : IsClosed {w : M.F | dist (auxDef_3877 h w) (auxDef_3877 h' w) ≤ dist n n'} :=
    isClosed_le (((aux_sym_79 h).continuous.comp (B.aux_sym_4025 _ h).aux_sym_195.continuous_fld).dist
      ((aux_sym_79 h').continuous.comp (B.aux_sym_4025 _ h').aux_sym_195.continuous_fld)) continuous_const
  have aux_sym_3246 := (aux_sym_446.closure_subset_iff (s := {w : M.F | (Set.range w.step).Finite})).2
    fun w hw => dist_le_lem_196 h h' hw
  rw [aux_sym_6440.aux_lem_30340.closure_eq] at aux_sym_3246
  rw [aux_eq_lem_1595 h, aux_eq_lem_1595 h']
  exact aux_sym_3246 (Set.mem_univ z.aux_sym_2728)

end aux_sym_10207.AuxNs1824
