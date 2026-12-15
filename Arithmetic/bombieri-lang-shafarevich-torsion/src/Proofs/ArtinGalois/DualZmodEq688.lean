module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1996ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Filter

namespace ArtinGaloisNs2766

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem zmod_eq_lem_688 (hM : 0 < M) (a : CoreArithmeticNs172 g M) :
    ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  exact ⟨fun j => (a j).val, funext fun j => by simp⟩

theorem artin_galois_eq_lem_8758 (n n' : Fin g ⊕ Fin g → ℤ) :
    convex_measure_exists_lem_240 τ (fun j => ((n + n') j : ℚ) / M) =
      convex_measure_exists_lem_240 τ (fun j => (n j : ℚ) / M) + convex_measure_exists_lem_240 τ (fun j => (n' j : ℚ) / M) := by
  rw [convex_measure_exists_lem_240, convex_measure_exists_lem_240, convex_measure_exists_lem_240, ← Matrix.mulVec_add]
  congr 1
  ext j
  simp [add_div]

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem artin_galois_prop_lem_2018 (h : CoreArithmeticNs2250) (hM : 0 < M) (he : Even M) (hτ : SchemesCurvesNs270 τ) {σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ}
    {z w z' w' : Fin g → ℂ} (a : ConvexMeasureNs1152 τ M σ z w) (b : ConvexMeasureNs1152 τ M σ z' w') :
    ConvexMeasureNs1152 τ M σ (z + z') (w + w') := by
  obtain ⟨T, hT⟩ : ∃ T : (Fin 2 → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = y 0 + y 1 :=
    ⟨{ toFun := fun y => y 0 + y 1
       map_add' := fun y y' => by simp only [Pi.add_apply]; abel
       map_smul' := fun c y => by simp [smul_add] }, fun _ => rfl⟩
  have key := h g M hM τ he hτ g M τ (Fin 2) T hM he hτ (fun y hy => by
    obtain ⟨n, hn⟩ := hy 0
    obtain ⟨n', hn'⟩ := hy 1
    refine ⟨n + n', ?_⟩
    rw [hT, hn, hn', convex_measure_exists_lem_240, convex_measure_exists_lem_240, convex_measure_exists_lem_240, ← Matrix.mulVec_add]
    congr 1
    ext j
    simp [mul_add]) σ ![z, z'] ![w, w'] (Fin.forall_fin_two.2 ⟨a, b⟩)
  rwa [hT, hT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at key

def core_arithmetic_prop_of_inj_lem {E : Type} [Field E] [Algebra ArtinGaloisStruct462 E] (f : E →ₐ[ArtinGaloisStruct462] ℂ) (Φ : IntermediateField ArtinGaloisStruct462 ℂ)
    (hf : ∀ y, f y ∈ Φ) : E →ₐ[ArtinGaloisStruct462] Φ where
  toFun y := ⟨f y, hf y⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a b)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a b)
  commutes' c := Subtype.ext (f.commutes c)

end ArtinGaloisNs2766

open ArtinGaloisNs2766 in
theorem artin_galois_eq_lem_9804 : IsCoreArithmeticEqPred976 := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have hs : Tendsto (fun z : Fin 2 → Fin g → ℂ => fun _ : Unit => z 0 + z 1) (residual _) (residual _) := by
    refine tendsto_residual_of_isOpenMap
      (continuous_pi fun _ => (continuous_apply 0).add (continuous_apply 1))
      (IsOpenMap.of_sections fun z => ⟨fun w => ![z 0, w () - z 0], ?_, ?_, fun w => ?_⟩)
    · refine Continuous.continuousAt (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply ()).sub continuous_const
    · funext i
      fin_cases i <;> simp
    · funext u
      cases u
      simp
  obtain ⟨z, ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12, hind⟩, h_step_hyp_25672, h_step_hyp_4152, -⟩ :=
    (dense_of_mem_residual ((gen (Fin 2)).and (hs.eventually (gen Unit)))).nonempty
  replace h_step_hyp_4152 : CombinatoricsGraphAnalyticNs τ x (z 0 + z 1) (h_step_hyp_25672 ()) := h_step_hyp_4152 ()
  set S : Set ℂ := Set.range (ev 0 ∘ x) ∪ Set.range (ev 1 ∘ x)
  set Φ : IntermediateField ArtinGaloisStruct462 ℂ := IntermediateField.adjoin ArtinGaloisStruct462 S
  have hmem : ∀ j y, ev j y ∈ Φ := by
    intro j y
    have hy : y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range x) := hx.1 ▸ IntermediateField.mem_top
    have h1 := (IntermediateField.mem_map (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range x)) (f := ev j)).2 ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono _ _ _ ?_ h1
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    fin_cases j
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr ⟨c, rfl⟩
  have hTop : IntermediateField.adjoin ArtinGaloisStruct462 (((↑) : Φ → ℂ) ⁻¹' S) = ⊤ := by
    apply IntermediateField.lift_injective Φ
    have h_step_hyp_6472 : ((↑) : Φ → ℂ) '' (((↑) : Φ → ℂ) ⁻¹' S) = S := by
      ext c
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        exact hφ
      · intro hc
        exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, h_step_hyp_6472]
  haveI : Countable Φ := by
    have hfin : (((↑) : Φ → ℂ) ⁻¹' S).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn ((Set.finite_range _).union (Set.finite_range _))
    haveI := hfin.to_subtype
    exact ArtinGaloisNs1996.artin_galois_prop_lem_1762 (fun s : (((↑) : Φ → ℂ) ⁻¹' S) => (s : Φ))
      (by rw [Subtype.range_coe]; exact hTop)
  have hμ : ∀ y, h_step_hyp_25672 () y ∈ Φ := by
    intro y
    obtain ⟨φ, hφ⟩ := (hG Φ Φ.val).1 (h_step_hyp_25672 () y) fun σ h_step_hyp_14046 => by
      have fix : ∀ j : Fin 2, ConvexMeasureNs1152 τ M σ (z j) (z j) := fun j => ((V _ _ (matrix_linear_eq_of_mvpoly_poly_lem_12 j)).2.1 σ _).2 (by
        convert matrix_linear_eq_of_mvpoly_poly_lem_12 j using 1
        ext y'
        exact h_step_hyp_14046 ⟨_, hmem j y'⟩)
      exact ((V _ _ h_step_hyp_4152).2.2.2 _).1 ⟨y, rfl⟩ σ (artin_galois_prop_lem_2018 hL hM he hτ (fix 0) (fix 1))
    rw [← hφ]
    exact φ.2
  obtain ⟨i, hi⟩ : ∃ i : Fin 2 → E →ₐ[ArtinGaloisStruct462] Φ, ∀ j y, (i j y : ℂ) = ev j y :=
    ⟨fun j => core_arithmetic_prop_of_inj_lem (ev j) Φ (hmem j), fun _ _ => rfl⟩
  obtain ⟨μ, h_step_hyp_31552⟩ : ∃ μ : E →ₐ[ArtinGaloisStruct462] Φ, ∀ y, (μ y : ℂ) = h_step_hyp_25672 () y := ⟨core_arithmetic_prop_of_inj_lem _ Φ hμ, fun _ => rfl⟩
  refine ⟨Φ, inferInstance, inferInstance, i 0, i 1, μ, ?_⟩
  unfold CoreArithmeticNs2220.MatrixLinearNs1238 IsArtinGaloisPropPred150 IsCompositum
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
  · intro n y hy
    have hA : (algebraMap ArtinGaloisStruct462 E).toAlgebra = ‹Algebra ArtinGaloisStruct462 E› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [hA] at hy
    have hI := hind 0 n y hy
    letI : Algebra E Φ := (↑(i 1) : E →+* Φ).toAlgebra
    rw [Fintype.linearIndependent_iff] at hI ⊢
    intro c hc k
    have hA1 : ∀ k, ev 1 (c k) ∈
        IntermediateField.adjoin ArtinGaloisStruct462 (⋃ (j' : Fin 2) (_ : j' ≠ 0), Set.range (ev j')) := fun k =>
      IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨1, by decide, c k, rfl⟩)
    have hc' : ∑ k, i 1 (c k) * i 0 (y k) = 0 := hc
    have prop_fld_290 := congrArg (fun φ : Φ => (φ : ℂ)) hc'
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hi, IntermediateField.coe_zero] at prop_fld_290
    have h0 := hI (fun k => ⟨ev 1 (c k), hA1 k⟩) prop_fld_290 k
    have h1 : ev 1 (c k) = ev 1 0 := by
      rw [map_zero]
      exact congrArg Subtype.val h0
    exact (ev 1).injective h1
  · rw [eq_top_iff]
    intro φ _
    have hφ : φ ∈ (IntermediateField.adjoin ArtinGaloisStruct462 (((↑) : Φ → ℂ) ⁻¹' S)).toSubfield := by
      rw [hTop]
      trivial
    rw [IntermediateField.adjoin_toSubfield] at hφ
    refine Subfield.closure_mono ?_ hφ
    rintro w (⟨c, rfl⟩ | hw)
    · exact Or.inr ⟨algebraMap ArtinGaloisStruct462 E c, (i 0).commutes c⟩
    · rcases hw with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inr ⟨x c, Subtype.ext ((hi 0 _).trans hc)⟩
      · exact Or.inl ⟨x c, Subtype.ext ((hi 1 _).trans hc)⟩
  · intro σ' a b h₁ h₂ y
    obtain ⟨σ, hσ⟩ := (hG Φ Φ.val).2 (Φ.val.comp σ'.toAlgHom)
    have hσ' : ∀ φ : Φ, σ (φ : ℂ) = (σ' φ : ℂ) := fun φ => hσ φ
    obtain ⟨sum_le_lem_288, rfl⟩ := zmod_eq_lem_688 hM a
    obtain ⟨nb, rfl⟩ := zmod_eq_lem_688 hM b
    have mv : ∀ (j : Fin 2) (n : Fin g ⊕ Fin g → ℤ),
        (∀ y, σ' (i j y) = i j (Θ.t (fun k => (n k : ZMod (M ^ 2))) y)) →
          ConvexMeasureNs1152 τ M σ (z j) (z j + convex_measure_exists_lem_240 τ fun k => n k / M) := by
      intro j n hj
      refine ((V _ _ (matrix_linear_eq_of_mvpoly_poly_lem_12 j)).2.1 σ _).2 ?_
      convert hΘ.value n (z j) (ev j) (matrix_linear_eq_of_mvpoly_poly_lem_12 j) using 1
      ext y'
      simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom]
      rw [← hi, hσ', hj, hi]
    have hm := artin_galois_prop_lem_2018 hL hM he hτ (mv 0 sum_le_lem_288 h₁) (mv 1 nb h₂)
    have core_arithmetic_eq_lem_15176 := ((V _ _ h_step_hyp_4152).2.1 σ _).1 hm
    have hv' := hΘ.value (sum_le_lem_288 + nb) _ _ h_step_hyp_4152
    rw [artin_galois_eq_lem_8758, show z 0 + z 1 + (convex_measure_exists_lem_240 τ (fun j => (sum_le_lem_288 j : ℚ) / M) + convex_measure_exists_lem_240 τ (fun j => (nb j : ℚ) / M)) =
      z 0 + convex_measure_exists_lem_240 τ (fun j => (sum_le_lem_288 j : ℚ) / M) + (z 1 + convex_measure_exists_lem_240 τ (fun j => (nb j : ℚ) / M)) by abel] at hv'
    have heq := (V _ _ hv').1 _ core_arithmetic_eq_lem_15176
    have hab : ((fun j => (sum_le_lem_288 j : ZMod (M ^ 2))) + fun j => (nb j : ZMod (M ^ 2))) =
        fun j => ((sum_le_lem_288 + nb) j : ZMod (M ^ 2)) := by
      funext j
      simp
    apply Subtype.ext
    rw [← hσ', h_step_hyp_31552, h_step_hyp_31552, hab]
    exact congrArg (fun f : E →ₐ[ArtinGaloisStruct462] ℂ => f y) heq

end Arithmetic2.AbelianHeights.Dual
