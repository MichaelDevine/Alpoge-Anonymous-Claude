import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation57
import Proofs.NumberField.NumberFieldValuationMvpoly11

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height
open aux_sym_5167.AuxNs5216.AuxNs5170 aux_sym_5167.AuxNs5216.AuxNs2168

namespace aux_sym_5167.AuxNs4562

theorem aux_lem_1110 : AuxNs1791 := by
  classical
  intro h_step_23226 aux_sym_4284 smooth h_step_37416 aux_sym_1936 h_step_21188 L K _ _ _ _ _ X Δ n E Y aux_sym_2720 hgt
  have h_step_3637 : auxDef_92 X := aux_sym_2720.2.1
  obtain ⟨h_step_32150, p, -, h_step_36968, -⟩ := id hgt
  obtain ⟨m, τ, f, htf⟩ := ((h_step_23226 L K X Δ n aux_sym_2720).2 E p h_step_32150 h_step_36968).1 hgt
  have h_step_23817 : Δ.algHomDef_213 m (fun a => (τ a : K)) fun i => (f i : K) := (aux_sym_4284 L K X Δ n p m _ _ aux_sym_2720).1 htf
  obtain ⟨r, t, aux_sym_11009, G₀, hti, hT₀, hbound⟩ :=
    aux_lem_16324 h_step_37416 L K X Δ p m E τ f (Finset.univ.image fun i => Y.x i / Y.x 0) h_step_36968 h_step_23817
  haveI hr : IsEmpty (Fin r) := ⟨fun i => hti.transcendental i (Algebra.IsAlgebraic.isAlgebraic (t i))⟩
  obtain ⟨G, g, hG, h_step_42222, hbo⟩ := aux_sym_1936 L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X h_step_3637
  let aux_sym_8464 : Finset K := aux_sym_11009 ∪ G₀.image (fun a : E => (a : K)) ∪ Finset.univ.image (fun i => (Y.x i : K)) ∪
    Finset.univ.image (fun aux_sym_6436 : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn aux_sym_6436.1 aux_sym_6436.2))
  obtain ⟨A₁, hA₁⟩ := h_step_37416 L K (Set.range X.x) aux_sym_8464
  refine ⟨G, g, A₀ ∪ A₁, hG, h_step_42222, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hbound d
  refine ⟨(Y.M + 1) * |C| * (1 + d), fun F _ _ _ hd hA S y Q hcp hmaps h_step_10104 => ?_⟩
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_10754 := hA₁ F fun a ha => hA a (Finset.mem_union_right _ ha)
  have h_step_45035 : ∀ a ∈ aux_sym_8464, a ∈ aux_decl_842 X F := fun a ha =>
    mem_of_intermediate_field_lem_13 ((h_step_10754 a ha).1 (by rw [X.intermediate_field_fld_3]; trivial))
  obtain ⟨B, φ, aux_sym_4296⟩ := hA₀ F (fun a ha => hA a (Finset.mem_union_left _ ha)) y hcp.1
  set s : AuxStruct13 K F := ⟨B, φ⟩ with hs
  have h_step_52288 : AuxNs5605 X s.A s.φ y := aux_sym_4296
  obtain ⟨T, h_step_31346, h_step_13241⟩ := h_step_21188 F S
  have aux_sym_8282 : AuxNs4708 Δ T y := h_step_13241 L K X Δ y hcp
  set z := comp (subringDef_26 F) s with hz
  have h_step_19002 : ∀ a ∈ s.A, a ∈ z.A := fun a ha => aux_iff_lem_1306.2 ⟨ha, Subring.mem_top _⟩
  have aux_sym_6080 : ∀ a, z.val a = s.val a := fun a => by rw [hz, aux_eq_lem_15704, aux_eq_lem_14060]
  have h_step_52168 : ∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.auxDef_187.AuxNs168 z w := fun w hw =>
    aux_lem_31839 L K X Δ F F s (subringDef_26 F) y T w h_step_52288 aux_sym_8282 (aux_lem_12430 F)
      (fun j l => h_step_45035 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
      (fun c hc => ⟨Subring.mem_top c, by rw [aux_eq_lem_14060]; exact hw c hc⟩)
  have h_step_31253 : AuxNs5216.finsetDef_360 z aux_sym_11009 := fun a ha => by
    rcases h_step_52288.1 a (h_step_45035 a (by simp [aux_sym_8464, ha])) with h | ⟨h, h0⟩
    · exact Or.inl (h_step_19002 a h)
    · exact Or.inr ⟨h_step_19002 _ h, by rw [aux_sym_6080, aux_sym_6400 s h]; exact h0⟩
  obtain ⟨h_step_17208, h_step_47091, h_step_6022⟩ := hbo F B φ y (algebraMap F L ∘ Q) hcp.1 aux_sym_4296 hmaps h_step_10104
  have h_step_35498 : ∀ a ∈ G₀, (a : K) ∈ z.A := fun a ha => h_step_19002 _ (h_step_47091 a ha (h_step_45035 _ (by simp [aux_sym_8464, ha])))
  have hq : ∀ q : ℚ, (q : K) ∈ z.A := fun q => by
    have e : (q : K) = algebraMap L K (algebraMap F L (q : F)) := by rw [map_ratCast, map_ratCast]
    rw [e]
    exact h_step_19002 _ (h_step_52288.alg_hom_eq_lem_71 (q : F)).1
  have h_step_44248 : Q 0 ≠ 0 := fun h => h_step_17208 (by simp [h])
  have aux_sym_6589 : ∀ i, z.val ((Y.x i / Y.x 0 : E) : K) = Q i / Q 0 := fun i => by
    have e1 : ((Y.x i / Y.x 0 : E) : K) = (Y.x i : K) := by rw [Y.x_zero, div_one]
    obtain ⟨h, hQi⟩ := h_step_6022 i (h_step_45035 _ (by simp [aux_sym_8464]))
    have e2 : Q i = Q 0 * s.val (Y.x i : K) :=
      (algebraMap F L).injective (by rw [map_mul, aux_sym_6400 s h]; exact hQi)
    rw [e1, aux_sym_6080, e2, mul_div_cancel_left₀ _ h_step_44248]
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := log_le_lem_384 F
  have hW : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun w _ => Real.log_nonneg (ideal_lt_lem w).le
  have h_step_49315 : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hT : ∑ c ∈ T, logHeight₁ c ≤ d * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [← hd]
    exact h_step_31346
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_12338 : ∀ i, logHeight₁ (Q i / Q 0) ≤ |C| * (1 + d) *
      (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := fun i => by
    have h1 := hC F z T hd h_step_31253 h_step_35498 hq h_step_52168 (Y.x i / Y.x 0)
      (hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [aux_sym_6589] at h1
    have h_step_54353 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c := by positivity
    have h_step_53387 : 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c ≤ (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := by
      nlinarith
    calc logHeight₁ (Q i / Q 0) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) := h1
      _ ≤ |C| * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_step_54353
      _ ≤ |C| * ((1 + d) * (1 + Real.log |(discr F : ℝ)| +
          ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul_of_nonneg_left h_step_53387 (abs_nonneg _)
      _ = _ := by ring
  have h_step_40344 : Q = Q 0 • fun i => Q i / Q 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc logHeight Q = logHeight (fun i => Q i / Q 0) := by
        conv_lhs => rw [h_step_40344]
        exact logHeight_smul_eq_logHeight _ h_step_44248
    _ ≤ ∑ i, logHeight₁ (Q i / Q 0) := AuxNs5216.AuxNs5358.sum_le_lem_110 _
    _ ≤ ∑ _i : Fin (Y.M + 1), |C| * (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) :=
        Finset.sum_le_sum fun i _ => h_step_12338 i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end aux_sym_5167.AuxNs4562
