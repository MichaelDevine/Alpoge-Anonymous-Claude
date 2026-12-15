module
public import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs998
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2
variable {T : Closed2} {n : T.toCoreArithmeticNs170.Sub Unit}

theorem integrable_prop_lem_8 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have cover : Ioi (0 : ℝ) ⊆ Icc 0 (max a 0) ∪ Ioi (max a 0) := fun r hr => by
    rcases le_or_gt r (max a 0) with h' | h'
    exacts [.inl ⟨le_of_lt hr, h'⟩, .inr h']
  refine (IntegrableOn.union ((hf.antitoneOn _).integrableOn_isCompact isCompact_Icc) ?_).mono_set cover
  exact integrableOn_zero.congr_fun (fun r hr => (h r ((le_max_left _ _).trans (le_of_lt hr))).symm)
    measurableSet_Ioi

def drop (A B : T.toCoreArithmeticNs170.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.tensorPower (-r) B)).toReal

theorem convex_measure_le_lem_2598 (A B : T.toCoreArithmeticNs170.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem convex_measure_eq_lem_2554 (A B : T.L Unit) (r : ℝ) : ConvexMeasureNs2062.rel A (ConvexMeasureNs1242.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.prop_fld_156, neg_neg, ConvexMeasureNs1682.convex_measure_eq_lem_6992, ENNReal.toReal_ofReal (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)]
  rfl

theorem convex_measure_eq_lem_6880 (x x' : T.toConvexMeasureNs1682.X) (r : ℝ) : Chain2.coeffAbsSumDef x x' r = drop x.pt.1 x'.pt.1 r :=
  convex_measure_eq_lem_2554 x.pt x'.pt r

theorem convex_measure_mem_lem_62 : (ConvexMeasureNs1242.base : T.L Unit).1 = T.o := Closed2.matrix_mem_lem_262 T.o

variable {A A' B B' : T.toCoreArithmeticNs170.Sub Unit}

theorem convex_measure_mem_lem_10 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, convex_measure_mem_lem_46 (T.prop_fld_1106 _ hB)]

theorem convex_measure_eq_zero_lem_644 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r r' h => by
  have le : T.tensorPower (-r) B ≤ T.tensorPower (-r') B := convex_measure_le_lem_3892 (neg_le_neg h) (T.prop_fld_1106 _ hB)
  refine ENNReal.toReal_mono (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (N := T.toConvexMeasureNs1682) ⟨A, hA⟩ ⟨_, tendsto_mem_lem_8 (-r) hB⟩) ?_
  simpa only [T.convex_measure_eq_zero_lem_766 le, add_zero] using T.convex_measure_le_lem_2974 A (T.tensorPower (-r) B) (T.tensorPower (-r') B)

theorem convex_measure_eq_zero_lem_314 (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.tensorPower (-a) T.o) (h' : T.tensorPower b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have hC := T.prop_fld_1106 _ core_arithmetic_le_lem_4830
  have e : T.tensorPower (-r + b) T.o = T.tensorPower (-r) (T.tensorPower b T.o) := core_arithmetic_eq_lem_15122 _ _ hC
  have le : A ≤ T.tensorPower (-r) B := h.trans <| (convex_measure_le_lem_3892 (by linarith) hC).trans <| e.trans_le <|
    (submodule_abs_le_lem_32 _ (T.submodule_lt_lem_10 _ _ hC) (T.prop_fld_1106 _ hB)).2 h'
  rw [drop, T.convex_measure_eq_zero_lem_766 le, ENNReal.toReal_zero]

def core_arithmetic_nonempty_lem (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.tensorPower φ T.o ≤ n) (h' : n ≤ T.tensorPower (-φ) T.o) : T.toConvexMeasureNs1682.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.prop_fld_156 (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((convex_measure_mem_lem_46 (T.prop_fld_1106 _ hn)).ge.trans (convex_measure_le_lem_3892 (neg_nonpos.2 hs) (T.prop_fld_1106 _ hn))).trans this.le
  integrable_eq_fld_4 := by
    simp only [convex_measure_eq_lem_2554, convex_measure_mem_lem_62]
    exact integrable_prop_lem_8 (convex_measure_eq_zero_lem_644 hn core_arithmetic_le_lem_4830) (a := φ + 0) fun r =>
      convex_measure_eq_zero_lem_314 core_arithmetic_le_lem_4830 h' (convex_measure_mem_lem_46 (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)).le
  integrable_eq_fld_2 := by
    simp only [convex_measure_eq_lem_2554, convex_measure_mem_lem_62]
    refine integrable_prop_lem_8 (convex_measure_eq_zero_lem_644 core_arithmetic_le_lem_4830 hn) (a := 0 + φ) fun r => convex_measure_eq_zero_lem_314 hn ?_ h
    rw [neg_zero, convex_measure_mem_lem_46 (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)]

theorem convex_measure_le_lem_418 (x x' : T.toConvexMeasureNs1682.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := Chain2.cont_le_lem_22 x x'
  have rk : ConvexMeasureNs1242.rank (T.L Unit) = 1 := by
    show ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  rw [rk, Real.sqrt_one, one_mul, ConvexMeasureNs2062.convex_measure_le_lem_906] at h
  rw [ConvexMeasureNs1682.convex_measure_eq_lem_6992, ENNReal.toReal_ofReal (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)]
  linarith [ConvexMeasureNs2062.convex_measure_le_lem_3808 x'.pt x.pt]

theorem convex_measure_eq_lem_124 (x x' : T.toConvexMeasureNs1682.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [Chain2.integral_eq_lem_128, convex_measure_eq_lem_6880]

theorem card_prop_lem_98 (x x' : T.toConvexMeasureNs1682.X) {φ : ℝ} (h₁ : T.tensorPower φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.tensorPower (-φ) T.o)
    (h₁' : T.tensorPower φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.tensorPower (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ : 0 ≤ φ := core_arithmetic_le_lem_3500 (h₁.trans h₂)
  have hx := x.pt.2
  have hx' := x'.pt.2
  set g := fun r => drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r
  have anti : Antitone g := (convex_measure_eq_zero_lem_644 hx hx').add (convex_measure_eq_zero_lem_644 hx' hx)
  have zero : ∀ r, φ + φ ≤ r → g r = 0 := fun r hr => by
    simp only [g, convex_measure_eq_zero_lem_314 hx' h₂ h₁' hr, convex_measure_eq_zero_lem_314 hx h₂' h₁ hr, add_zero]
  have int := integrable_prop_lem_8 anti zero
  have split : ∫ r in Ioi (0:ℝ), g r = ∫ r in (0:ℝ)..φ + φ, g r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ φ + φ),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (int.mono_set Ioc_subset_Ioi_self)
        (int.mono_set (Ioi_subset_Ioi (by linarith))),
      show ∫ r in Ioi (φ + φ), g r = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr => zero r (le_of_lt hr),
      add_zero]
  have bound : ∫ r in (0:ℝ)..φ + φ, g r ≤ ∫ _ in (0:ℝ)..φ + φ, g 0 :=
    intervalIntegral.integral_mono_on (by linarith) anti.intervalIntegrable intervalIntegrable_const
      fun r hr => anti hr.1
  have matrixLinearDef_936 : g 0 = (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal := by
    simp only [g, convex_measure_mem_lem_10 hx', convex_measure_mem_lem_10 hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, matrixLinearDef_936] at bound
  have pos : 0 ≤ ∫ r in Ioi (0:ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => add_nonneg (convex_measure_le_lem_2598 _ _ _) (convex_measure_le_lem_2598 _ _ _)
  rw [convex_measure_eq_lem_124, Real.sq_sqrt (mul_nonneg zero_le_two pos), split]
  nlinarith [bound]

def trunc (x : T.toConvexMeasureNs1682.X) (φ : ℕ) : T.toConvexMeasureNs1682.X :=
  core_arithmetic_nonempty_lem (n := x.pt.1 ⊓ T.tensorPower (-(φ : ℝ)) T.o ⊔ T.tensorPower φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (tendsto_mem_lem_8 _ core_arithmetic_le_lem_4830)) (tendsto_mem_lem_8 _ core_arithmetic_le_lem_4830)) le_sup_right
    (sup_le inf_le_right (convex_measure_le_lem_3892 (neg_le_self φ.cast_nonneg) (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)))

theorem convex_measure_eq_lem_998 (x : T.toConvexMeasureNs1682.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.tensorPower (-(φ : ℝ)) T.o ⊔ T.tensorPower φ T.o := rfl

theorem tendsto_eq_lem_464 (x : T.toConvexMeasureNs1682.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [Closed2.matrix_mem_lem_262] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, convex_measure_eq_lem_998]
  rw [add_comm]
  generalize T.tensorPower (-(φ : ℝ)) T.o = P
  generalize T.tensorPower (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.convex_measure_le_lem_2974 X (X ⊓ P) _).trans ?_) ((T.convex_measure_le_lem_2974 _ (Q ⊔ X) X).trans ?_)
  · rw [T.convex_measure_eq_zero_lem_766 le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.convex_measure_le_lem_3536 X P X
  · rw [T.convex_measure_eq_zero_lem_766 (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.convex_measure_le_lem_2880 Q X X

theorem convex_measure_le_lem_1424 (x : T.toConvexMeasureNs1682.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.prop_fld_1106 _ core_arithmetic_le_lem_4830
  let O : T.L Unit := ⟨T.o, core_arithmetic_le_lem_4830⟩
  let P : T.L Unit := ⟨_, tendsto_mem_lem_8 (-(φ : ℝ)) core_arithmetic_le_lem_4830⟩
  let Q : T.L Unit := ⟨_, tendsto_mem_lem_8 (φ : ℝ) core_arithmetic_le_lem_4830⟩
  have h_le_hyp_14432 : Q ≤ O := T.polynomial_rings_le_lem_388 _ φ.cast_nonneg _ hC
  have h_le_hyp_5020 : O ≤ P := (convex_measure_mem_lem_46 hC).ge.trans (convex_measure_le_lem_3892 (neg_nonpos.2 φ.cast_nonneg) hC)
  have hx : x.pt ≤ ConvexMeasureNs1242.shift r x.pt := x.chain r hr
  have e₁ : drop (trunc x φ).pt.1 x.pt.1 r = ConvexMeasureNs2062.rel (x.pt ⊓ P ⊔ Q) (ConvexMeasureNs1242.shift r x.pt) :=
    (convex_measure_eq_lem_2554 _ _ r).symm
  have e₂ : drop x.pt.1 (trunc x φ).pt.1 r = ConvexMeasureNs2062.rel x.pt (ConvexMeasureNs1242.shift r (x.pt ⊓ P ⊔ Q)) :=
    (convex_measure_eq_lem_2554 _ _ r).symm
  have e₃ : drop T.o x.pt.1 r = ConvexMeasureNs2062.rel O (ConvexMeasureNs1242.shift r x.pt) := (convex_measure_eq_lem_2554 O x.pt r).symm
  have e₄ : drop x.pt.1 T.o r = ConvexMeasureNs2062.rel x.pt (ConvexMeasureNs1242.shift r O) := (convex_measure_eq_lem_2554 x.pt O r).symm
  rw [e₁, e₂, e₃, e₄]
  refine add_le_add ?_ ?_
  · refine (ConvexMeasureNs2062.convex_measure_le_lem_306 _ _ _).trans ?_
    rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (inf_le_left.trans hx), zero_add]
    exact ConvexMeasureNs2062.convex_measure_le_lem_2076 h_le_hyp_14432 _
  · have le : x.pt ⊓ ConvexMeasureNs1242.shift r O ≤ ConvexMeasureNs1242.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((ConvexMeasureNs1242.shift r).monotone h_le_hyp_5020))
    refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ le).trans_eq ?_
    rw [ConvexMeasureNs2062.rel, ConvexMeasureNs2062.rel, ← inf_assoc, inf_idem]

theorem integrable_tendsto_eq_lem (x : T.toConvexMeasureNs1682.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((Chain2.integrable_eq_lem_38 Chain2.o x).add (Chain2.integrable_eq_lem_38 x Chain2.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, convex_measure_eq_lem_6880, Chain2.convex_measure_eq_lem_4516, convex_measure_mem_lem_62]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((convex_measure_eq_zero_lem_644 (trunc x φ).pt.2 hx).add
      (convex_measure_eq_zero_lem_644 hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (convex_measure_le_lem_2598 _ _ _) (convex_measure_le_lem_2598 _ _ _))]
      exact convex_measure_le_lem_1424 x φ (le_of_lt hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_eq_lem_464 x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (convex_measure_le_lem_2598 _ _ _) (convex_measure_le_lem_2598 _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (convex_measure_eq_zero_lem_644 ht hx (le_of_lt hr)) (convex_measure_eq_zero_lem_644 hx ht (le_of_lt hr))).trans_eq ?_
      rw [convex_measure_mem_lem_10 hx, convex_measure_mem_lem_10 ht, Function.comp_apply, ENNReal.toReal_add
        (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (N := T.toConvexMeasureNs1682) _ _) (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (N := T.toConvexMeasureNs1682) _ _)]
  rw [integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  have := (lim.const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at this
  exact this.congr fun φ => (convex_measure_eq_lem_124 _ _).symm

end PlacedTensorLiouville.ConvexMeasureNs998
