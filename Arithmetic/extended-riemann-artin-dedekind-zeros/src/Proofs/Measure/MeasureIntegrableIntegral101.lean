module
public import Proofs.Matrix.MatrixFilterEnnrealEqZero2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs3247
open AuxStruct26 AuxStruct26.Sub aux_sym_223
variable {T : aux_sym_223} {n : T.toAuxStruct26.Sub Unit}

theorem integrable_lem_51 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have cover : Ioi (0 : ℝ) ⊆ Icc 0 (max a 0) ∪ Ioi (max a 0) := fun r hr => by
    rcases le_or_gt r (max a 0) with h' | h'
    exacts [.inl ⟨le_of_lt hr, h'⟩, .inr h']
  refine (IntegrableOn.union ((hf.antitoneOn _).integrableOn_isCompact isCompact_Icc) ?_).mono_set cover
  exact integrableOn_zero.congr_fun (fun r hr => (h r ((le_max_left _ _).trans (le_of_lt hr))).symm)
    measurableSet_Ioi

def drop (A B : T.toAuxStruct26.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.aux_sym_9569 (-r) B)).toReal

theorem aux_le_lem_6484 (A B : T.toAuxStruct26.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem aux_eq_lem_5494 (A B : T.L Unit) (r : ℝ) : AuxStruct315.rel A (AuxNs3889.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.fld_178, neg_neg, AuxStruct262.ennreal_eq_lem_27, ENNReal.toReal_ofReal (AuxStruct315.aux_le_lem_9282 _ _)]
  rfl

theorem aux_sym_9886 (x x' : T.toAuxStruct262.X) (r : ℝ) : AuxNs423.aux_sym_3447 x x' r = drop x.pt.1 x'.pt.1 r :=
  aux_eq_lem_5494 x.pt x'.pt r

theorem aux_sym_1131 : (AuxNs3889.base : T.L Unit).1 = T.o := aux_sym_223.aux_eq_lem_16223 T.o

variable {A A' B B' : T.toAuxStruct26.Sub Unit}

theorem aux_eq_lem_136 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, aux_eq_lem_845 (T.fld_1412 _ hB)]

theorem aux_lem_18065 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r r' h => by
  have le : T.aux_sym_9569 (-r) B ≤ T.aux_sym_9569 (-r') B := aux_sym_9837 (neg_le_neg h) (T.fld_1412 _ hB)
  refine ENNReal.toReal_mono (AuxStruct262.aux_ne_lem_71 (N := T.toAuxStruct262) ⟨A, hA⟩ ⟨_, aux_mem_lem_1060 (-r) hB⟩) ?_
  simpa only [T.aux_sym_7315 le, add_zero] using T.aux_le_lem_7259 A (T.aux_sym_9569 (-r) B) (T.aux_sym_9569 (-r') B)

theorem aux_eq_zero_lem_585 (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.aux_sym_9569 (-a) T.o) (h' : T.aux_sym_9569 b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have hC := T.fld_1412 _ aux_mem_lem_1934
  have e : T.aux_sym_9569 (-r + b) T.o = T.aux_sym_9569 (-r) (T.aux_sym_9569 b T.o) := aux_lem_19528 _ _ hC
  have le : A ≤ T.aux_sym_9569 (-r) B := h.trans <| (aux_sym_9837 (by linarith) hC).trans <| e.trans_le <|
    (aux_sym_4375 _ (T.aux_sym_7336 _ _ hC) (T.fld_1412 _ hB)).2 h'
  rw [drop, T.aux_sym_7315 le, ENNReal.toReal_zero]

def aux_sym_296 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.aux_sym_9569 φ T.o ≤ n) (h' : n ≤ T.aux_sym_9569 (-φ) T.o) : T.toAuxStruct262.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.fld_178 (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((aux_eq_lem_845 (T.fld_1412 _ hn)).ge.trans (aux_sym_9837 (neg_nonpos.2 hs) (T.fld_1412 _ hn))).trans this.le
  aux_sym_4056 := by
    simp only [aux_eq_lem_5494, aux_sym_1131]
    exact integrable_lem_51 (aux_lem_18065 hn aux_mem_lem_1934) (a := φ + 0) fun r =>
      aux_eq_zero_lem_585 aux_mem_lem_1934 h' (aux_eq_lem_845 (T.fld_1412 _ aux_mem_lem_1934)).le
  aux_sym_2722 := by
    simp only [aux_eq_lem_5494, aux_sym_1131]
    refine integrable_lem_51 (aux_lem_18065 aux_mem_lem_1934 hn) (a := 0 + φ) fun r => aux_eq_zero_lem_585 hn ?_ h
    rw [neg_zero, aux_eq_lem_845 (T.fld_1412 _ aux_mem_lem_1934)]

theorem dist_le_lem_31 (x x' : T.toAuxStruct262.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := AuxNs423.aux_le_lem_9037 x x'
  have rk : AuxNs3889.rank (T.L Unit) = 1 := by
    show ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  rw [rk, Real.sqrt_one, one_mul, AuxStruct315.aux_eq_lem_3486] at h
  rw [AuxStruct262.ennreal_eq_lem_27, ENNReal.toReal_ofReal (AuxStruct315.aux_le_lem_9282 _ _)]
  linarith [AuxStruct315.aux_le_lem_9282 x'.pt x.pt]

theorem aux_lem_575 (x x' : T.toAuxStruct262.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [AuxNs423.integral_dist_eq_lem_3, aux_sym_9886]

theorem dist_le_lem_383 (x x' : T.toAuxStruct262.X) {φ : ℝ} (h₁ : T.aux_sym_9569 φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.aux_sym_9569 (-φ) T.o)
    (h₁' : T.aux_sym_9569 φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.aux_sym_9569 (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ : 0 ≤ φ := aux_le_lem_5341 (h₁.trans h₂)
  have hx := x.pt.2
  have hx' := x'.pt.2
  set g := fun r => drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r
  have anti : Antitone g := (aux_lem_18065 hx hx').add (aux_lem_18065 hx' hx)
  have zero : ∀ r, φ + φ ≤ r → g r = 0 := fun r hr => by
    simp only [g, aux_eq_zero_lem_585 hx' h₂ h₁' hr, aux_eq_zero_lem_585 hx h₂' h₁ hr, add_zero]
  have int := integrable_lem_51 anti zero
  have split : ∫ r in Ioi (0:ℝ), g r = ∫ r in (0:ℝ)..φ + φ, g r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ φ + φ),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (int.mono_set Ioc_subset_Ioi_self)
        (int.mono_set (Ioi_subset_Ioi (by linarith))),
      show ∫ r in Ioi (φ + φ), g r = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr => zero r (le_of_lt hr),
      add_zero]
  have bound : ∫ r in (0:ℝ)..φ + φ, g r ≤ ∫ _ in (0:ℝ)..φ + φ, g 0 :=
    intervalIntegral.integral_mono_on (by linarith) anti.intervalIntegrable intervalIntegrable_const
      fun r hr => anti hr.1
  have aux_sym_6713 : g 0 = (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal := by
    simp only [g, aux_eq_lem_136 hx', aux_eq_lem_136 hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, aux_sym_6713] at bound
  have pos : 0 ≤ ∫ r in Ioi (0:ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => add_nonneg (aux_le_lem_6484 _ _ _) (aux_le_lem_6484 _ _ _)
  rw [aux_lem_575, Real.sq_sqrt (mul_nonneg zero_le_two pos), split]
  nlinarith [bound]

def trunc (x : T.toAuxStruct262.X) (φ : ℕ) : T.toAuxStruct262.X :=
  aux_sym_296 (n := x.pt.1 ⊓ T.aux_sym_9569 (-(φ : ℝ)) T.o ⊔ T.aux_sym_9569 φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (aux_mem_lem_1060 _ aux_mem_lem_1934)) (aux_mem_lem_1060 _ aux_mem_lem_1934)) le_sup_right
    (sup_le inf_le_right (aux_sym_9837 (neg_le_self φ.cast_nonneg) (T.fld_1412 _ aux_mem_lem_1934)))

theorem aux_eq_lem_2157 (x : T.toAuxStruct262.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.aux_sym_9569 (-(φ : ℝ)) T.o ⊔ T.aux_sym_9569 φ T.o := rfl

theorem tendsto_nhds_lem_229 (x : T.toAuxStruct262.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [aux_sym_223.aux_eq_lem_16223] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, aux_eq_lem_2157]
  rw [add_comm]
  generalize T.aux_sym_9569 (-(φ : ℝ)) T.o = P
  generalize T.aux_sym_9569 (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.aux_le_lem_7259 X (X ⊓ P) _).trans ?_) ((T.aux_le_lem_7259 _ (Q ⊔ X) X).trans ?_)
  · rw [T.aux_sym_7315 le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.aux_le_lem_8682 X P X
  · rw [T.aux_sym_7315 (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.aux_le_lem_7067 Q X X

theorem aux_le_lem_3534 (x : T.toAuxStruct262.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.fld_1412 _ aux_mem_lem_1934
  let O : T.L Unit := ⟨T.o, aux_mem_lem_1934⟩
  let P : T.L Unit := ⟨_, aux_mem_lem_1060 (-(φ : ℝ)) aux_mem_lem_1934⟩
  let Q : T.L Unit := ⟨_, aux_mem_lem_1060 (φ : ℝ) aux_mem_lem_1934⟩
  have h_step_52192 : Q ≤ O := T.aux_sym_2354 _ φ.cast_nonneg _ hC
  have h_step_18004 : O ≤ P := (aux_eq_lem_845 hC).ge.trans (aux_sym_9837 (neg_nonpos.2 φ.cast_nonneg) hC)
  have hx : x.pt ≤ AuxNs3889.shift r x.pt := x.chain r hr
  have e₁ : drop (trunc x φ).pt.1 x.pt.1 r = AuxStruct315.rel (x.pt ⊓ P ⊔ Q) (AuxNs3889.shift r x.pt) :=
    (aux_eq_lem_5494 _ _ r).symm
  have e₂ : drop x.pt.1 (trunc x φ).pt.1 r = AuxStruct315.rel x.pt (AuxNs3889.shift r (x.pt ⊓ P ⊔ Q)) :=
    (aux_eq_lem_5494 _ _ r).symm
  have e₃ : drop T.o x.pt.1 r = AuxStruct315.rel O (AuxNs3889.shift r x.pt) := (aux_eq_lem_5494 O x.pt r).symm
  have e₄ : drop x.pt.1 T.o r = AuxStruct315.rel x.pt (AuxNs3889.shift r O) := (aux_eq_lem_5494 x.pt O r).symm
  rw [e₁, e₂, e₃, e₄]
  refine add_le_add ?_ ?_
  · refine (AuxStruct315.aux_le_lem_717 _ _ _).trans ?_
    rw [AuxStruct315.aux_sym_7315 (inf_le_left.trans hx), zero_add]
    exact AuxStruct315.aux_le_lem_5168 h_step_52192 _
  · have le : x.pt ⊓ AuxNs3889.shift r O ≤ AuxNs3889.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((AuxNs3889.shift r).monotone h_step_18004))
    refine (AuxStruct315.aux_le_lem_9646 _ le).trans_eq ?_
    rw [AuxStruct315.rel, AuxStruct315.rel, ← inf_assoc, inf_idem]

theorem tendsto_nhds_lem_198 (x : T.toAuxStruct262.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((AuxNs423.integrable_lem_15 AuxNs423.o x).add (AuxNs423.integrable_lem_15 x AuxNs423.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, aux_sym_9886, AuxNs423.aux_eq_lem_10070, aux_sym_1131]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((aux_lem_18065 (trunc x φ).pt.2 hx).add
      (aux_lem_18065 hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (aux_le_lem_6484 _ _ _) (aux_le_lem_6484 _ _ _))]
      exact aux_le_lem_3534 x φ (le_of_lt hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_nhds_lem_229 x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (aux_le_lem_6484 _ _ _) (aux_le_lem_6484 _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (aux_lem_18065 ht hx (le_of_lt hr)) (aux_lem_18065 hx ht (le_of_lt hr))).trans_eq ?_
      rw [aux_eq_lem_136 hx, aux_eq_lem_136 ht, Function.comp_apply, ENNReal.toReal_add
        (AuxStruct262.aux_ne_lem_71 (N := T.toAuxStruct262) _ _) (AuxStruct262.aux_ne_lem_71 (N := T.toAuxStruct262) _ _)]
  rw [integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  have := (lim.const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at this
  exact this.congr fun φ => (aux_lem_575 _ _).symm

end aux_sym_4249.AuxNs3247
