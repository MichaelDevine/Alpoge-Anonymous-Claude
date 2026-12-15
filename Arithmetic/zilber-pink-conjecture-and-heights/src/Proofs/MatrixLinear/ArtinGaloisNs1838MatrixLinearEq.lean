import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart7
import Proofs.CombinatoricsGraph.MatrixLinearNs1698SchemesCurvesIff
import Proofs.MatrixLinear.MatrixLinearNs1698AbsLt476
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixDetExists
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixEq2980
set_option autoImplicit false
noncomputable section
section
set_option linter.deprecated false
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem matrix_linear_eq_lem_9410 : MatrixLinearNs1698.SubmoduleCardAbsStruct2 := by
  intro κ _ R₀ hR hκ
  classical
  obtain ⟨e, coreArithmeticDef_1016, he⟩ := ((CoreArithmeticNs2786.coreArithmeticDef_352 κ).add (CoreArithmeticNs2786.coreArithmeticDef_352 (Option κ))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨e, coreArithmeticDef_1016, fun ι N A b h => ?_⟩
  have h0 : (coreArithmeticDef_352 κ N : ℤ) + coreArithmeticDef_352 (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := IsSubmoduleMatrixMatrixIffPred A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := IsSubmoduleMatrixMatrixIffPred (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [torusFourierDef, dotProduct, hx]) none
      simp [torusFourierDef, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring
end OptimalSubvarieties.ArtinGaloisNs1838
end
section
set_option linter.deprecated false
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
variable {g r : ℕ}
theorem abs_eq_lem_768 {c e : ℕ} {f : ℕ → ℕ} (h : CoreArithmeticNs2786 e f) (k : c + 2 ≤ e) (n : ℕ) : CoreArithmeticNs2786 (3 ^ n * e) fun N => (F c)^[n] (f N) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have := Nat.le_mul_of_pos_left e (show 0 < 3 ^ n by positivity)
    exact ((CoreArithmeticNs2786.const (c + 2)).mul (ih.mul ih)).mono (by rw [pow_succ', mul_assoc]; omega)
theorem card_le_lem_1138 : IsMatrixLinearExistsPred586 := fun g R₀ hR hg => by
  have c1 : Fintype.card (artinGaloisDef_1040 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, CoreArithmeticNs2786 ((3 ^ 9) ^ S.card * (g + g + 2)) f ∧ ∀ (X : ℕ) (ε : AbelianHeightsNs14 g ℚ), CoreArithmeticNs3798 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, CoreArithmeticNs3798 (f X) α ∧ CoreArithmeticNs3798 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * convexMeasureDef_4 ℚ (fun _ : Fin 1 => j) = t • convexMeasureDef_4 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, CoreArithmeticNs2786.polynomial_rings_eq_lem_6.mono (by simp), fun X ε a b c => ⟨1, one_mem _, ε, combinatorics_graph_eq_lem_4240 (ArtinGaloisNs1838.matrix_lt_lem_138.mono a.nat_deg_exists_lem_2) a.nat_deg_exists_lem_2, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by
        rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
        exact abs_eq_lem_768 hf (Nat.le_mul_of_pos_left _ (by positivity)) 9, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := ih X ε a b c
      obtain ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, ⟨t, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_372⟩, core_arithmetic_le_of_matrix_zmod_lem⟩ : ∃ β β' : AbelianHeightsNs14 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ CoreArithmeticNs3798 ((F (g + g))^[7] (f X)) β ∧ CoreArithmeticNs3798 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * convexMeasureDef_4 ℚ (fun _ : Fin 1 => i) = t • convexMeasureDef_4 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * convexMeasureDef_4 ℚ (fun _ : Fin 1 => j) = convexMeasureDef_4 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := artin_galois_exists_lem_426 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((combinatorics_graph_eq_lem_4240 (ArtinGaloisNs1838.matrix_lt_lem_138.mono h3.nat_deg_exists_lem_2) h3.nat_deg_exists_lem_2).core_arithmetic_prop_lem_12 (g + g) h3)
          refine ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 linear_recurrence_eq_lem_500, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at linear_recurrence_eq_lem_372
            rw [linear_recurrence_eq_lem_372, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact core_arithmetic_le_of_matrix_zmod_lem j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := artin_galois_exists_lem_426 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, ⟨1, .inr rfl, by rw [linear_recurrence_eq_lem_372, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; core_arithmetic_le_of_matrix_zmod_lem j t (fun e => hi (e ▸ hj)) ht⟩
      have h_step_hyp_40408 : ∀ A : AbelianHeightsNs14 g ℚ, CoreArithmeticNs3798 (f X) A → CoreArithmeticNs3798 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have core_arithmetic_eq_lem_21820 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose linear_recurrence_eq_lem_486
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have core_arithmetic_eq_lem_17608 : ∀ M : AbelianHeightsNs14 g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, linear_recurrence_eq_lem_500, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [linear_recurrence_eq_lem_486, mul_assoc, linear_recurrence_eq_lem_500, mul_one])) h1, β * η * β',
        (linear_recurrence_eq_lem_320.mul c1 (h_step_hyp_40408 _ h2)).up _, (linear_recurrence_eq_lem_320.mul c1 (h_step_hyp_40408 _ h3)).mul c1 (linear_recurrence_eq_lem_844.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, core_arithmetic_eq_lem_17608]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, linear_recurrence_eq_lem_486, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, core_arithmetic_eq_lem_21820]
        simp only [mul_assoc]
      · simp only [mul_assoc, core_arithmetic_eq_lem_17608, core_arithmetic_eq_lem_23628]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_372⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, core_arithmetic_le_of_matrix_zmod_lem j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← core_arithmetic_le_of_matrix_zmod_lem j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 linear_recurrence_eq_lem_500, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  rw [Finset.card_univ] at hf
  obtain ⟨c, matrixDef_284, hc⟩ := ((CoreArithmeticNs2786.const (g + g + 2)).mul (hf.mul hf)).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  replace hc : ∀ N, F (g + g) (f N) ≤ (N + 2) ^ c := hc
  refine ⟨c, matrixDef_284, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, core_arithmetic_eq_lem_23628, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((inj_eq_of_matrix_lem _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [convexMeasureDef_4, Matrix.one_apply, h] using this
    · have := congrFun₂ ((inj_eq_of_matrix_lem _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [convexMeasureDef_4, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (convexMeasureDef_4 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((combinatorics_graph_eq_lem_4240 ((combinatorics_graph_eq_lem_3738 _).mono h2.nat_deg_exists_lem_2) h2.nat_deg_exists_lem_2).mvpoly_poly_eq_lem_4.mul c1 h2).mono (hc X), ?_⟩
  · rw [core_arithmetic_eq_lem_17628, transpose_transpose, mul_assoc, core_arithmetic_eq_of_inj_lem_44 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (core_arithmetic_lt_lem_838 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, core_arithmetic_eq_lem_23628, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x
end OptimalSubvarieties.MatrixLinearNs1698
end
section
set_option linter.deprecated false
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem matrix_linear_prop_lem_358 (fr : MatrixLinearNs1854.Frame) (matrix_linear_exists_lem_470 : coreArithmeticDef_964) (g R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg : g ≤ R₀) : ∃ f, CoreArithmeticNs2786 (CoreArithmeticNs1418.E 4 R₀) f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, CoreArithmeticNs3878 D α →
    ∃ γ : IsMultiplicativeSpectrumPoint g, AbelianHeightsNs314 (f D) (combinatoricsGraphDef_32 γ.1 * α) := by
  obtain ⟨c₀, matrix_linear_eq_lem_4104, c0, red⟩ := matrix_linear_exists_lem_470 g R₀ hR hg
  obtain ⟨c, mvpoly_poly_eq_lem_1986, hc, witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_3918 g c₀ c0 _ (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg) matrix_linear_eq_lem_4104
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at mvpoly_poly_eq_lem_1986
  replace mvpoly_poly_eq_lem_1986 := Nat.ceil_le.2 mvpoly_poly_eq_lem_1986
  refine ⟨_, ((CoreArithmeticNs2786.const (Fintype.card (artinGaloisDef_1040 g))).mul (((CoreArithmeticNs2786.const (Fintype.card (artinGaloisDef_1040 g))).mul ((CoreArithmeticNs2786.const 1).mul
    (CoreArithmeticNs2786.polynomial_rings_eq_lem_6.mul (CoreArithmeticNs2786.const ⌈c⁻¹⌉₊)))).mul (.const 1))).mono (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : ArtinGaloisNs1088 g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : ArtinGaloisNs1088 g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : ArtinGaloisNs1088 g) ∈ absDef_314 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := matrix_linear_eq_lem_7024 hD γ.1 1
  rw [matrix_eq_lem_1702, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize combinatoricsGraphDef_32 γ.1 * α = A at *
  obtain ⟨CoreArithmeticNs646, W, hW⟩ := matrix_linear_eq_lem_7024 s2 (J _ ℤ) (J _ ℤ)
  rw [abs_lt_lem_476] at hW
  have tm : ∀ A B : AbelianHeightsNs14 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have matrix_linear_eq_lem_9940 : matrixMatrixDef_250 (artinGaloisDef_1512 A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [matrixMatrixDef_250, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show artinGaloisDef_132 (I • 1 : ArtinGaloisNs1088 g) = J _ ℝ by simp [artinGaloisDef_132, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact MatrixLinearNs1842.G.matrix_eq_lem_2794), matrix_norm_le_lem s1,
      ← show toR (J _ ℚ) = J _ ℝ from MatrixLinearNs1842.G.abs_lt_lem_436 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, abelianHeightsDef_260, complexAnalyticDef_38, -⟩, -⟩ := witt_subspace_eq_lem_3180 _ hγ
  have complexAnalyticDef_128 := fun x => ((fr.val_fld_5668 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [matrix_linear_eq_lem_9940] at complexAnalyticDef_38 complexAnalyticDef_128
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have matrix_linear_eq_lem_8048 := matrix_linear_eq_lem_8914 (D := 1) one_pos (by simpa using matrix_abs_lt_lem_74 (g := g))
  refine (matrix_linear_eq_lem_8048.mul fun x y => ?_).mul matrix_linear_eq_lem_8048
  have D1 : (0 : ℝ) < D := by exact_mod_cast CoreArithmeticNs646
  have matrix_linear_eq_lem_662 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have mvpoly_poly_eq_lem_1986 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have matrix_linear_eq_lem_8308 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [matrix_linear_eq_lem_662, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (complexAnalyticDef_128 x)
    rw [matrix_linear_eq_lem_8308] at this ⊢
    exact_mod_cast this
  have polynomial_rings_eq_lem_4406 := fun x => (le_mul_of_one_le_right hc.le (mvpoly_poly_eq_lem_1986 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (complexAnalyticDef_38 x x)) (sq_nonneg _)))
  have polynomial_rings_eq_lem_3516 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (complexAnalyticDef_38 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (abelianHeightsDef_260 (.inr i))).2 (polynomial_rings_eq_lem_4406 (.inr i))
    · exact (le_mul_inv_iff₀ (abelianHeightsDef_260 (.inr i))).1 (polynomial_rings_eq_lem_4406 (.inl i))
  have polynomial_rings_exists_lem_690 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← matrix_linear_eq_lem_662] at polynomial_rings_exists_lem_690
  have core_arithmetic_le_lem_4402 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_690 (sq_nonneg c)]) D1.le).2
  have val_fld_2500 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 core_arithmetic_le_lem_4402).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast val_fld_2500
theorem matrix_linear_eq_lem_1328 (matrix_linear_exists_lem_470 : coreArithmeticDef_964) : Ext → IsMatrixLinearExistsPred650 := by
  rintro ⟨fr, -, -, ⟨m1, log_sum_prod_exists_lem, -⟩, -⟩ g r R₀ hR hg hr
  obtain ⟨f, hf, H⟩ := matrix_linear_prop_lem_358 fr matrix_linear_exists_lem_470 g R₀ hR hg
  have matrix_linear_eq_lem_4104 := le_refl (CoreArithmeticNs1418.E 4 R₀)
  obtain ⟨e, coreArithmeticDef_1016, he⟩ := (CoreArithmeticNs2786.polynomial_rings_eq_lem_6.mul ((hf.add (.const 1)).add (((CoreArithmeticNs2786.const (Fintype.card (artinGaloisDef_1040 g))).mul
    ((CoreArithmeticNs2786.const (Fintype.card (artinGaloisDef_1040 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (1 * 1) * 1)))))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨e, coreArithmeticDef_1016, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 α).1 hα
  obtain ⟨CoreArithmeticNs646, X, x1, core_arithmetic_le_lem_5742⟩ := core_arithmetic_iff_of_matrix_lem_8.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (core_arithmetic_iff_of_matrix_lem_8.2 ⟨CoreArithmeticNs646, X, x1, ((core_arithmetic_iff_of_matrix_lem_4 x1).1 core_arithmetic_le_lem_5742).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, AbelianHeightsNs314 1 (b'.map Int.cast + combinatoricsGraphDef_32 γ₀.1 * b) :=
    ⟨of fun i j => -round ((combinatoricsGraphDef_32 γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (log_sum_prod_exists_lem g r).2.2.2 γ₀ b' _ ((hc.add ((ArtinGaloisNs1838.matrix_card_abs_le_lem_8 (m1 := m1) (v := b'.map Int.cast)
    (v' := combinatoricsGraphDef_32 γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, sumDef_200, y⟩ := core_arithmetic_iff_of_matrix_lem_8.1 (matrix_linear_eq_lem_7024 hD γ.1 1)
  rw [matrix_eq_lem_1702, mul_one] at y
  rw [h3, (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := (core_arithmetic_iff_of_matrix_lem_4 sumDef_200).1 y
  have matrix_linear_eq_lem_8048 := AbelianHeightsNs314.mul (A := _ᵀ) (fun i j => h2 j i) (matrix_linear_eq_lem_8914 (D := 1) one_pos (by simpa using matrix_abs_lt_lem_74 (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine schemes_curves_iff_lem_200.2 ⟨D, CoreArithmeticNs646, d1, (core_arithmetic_iff_of_matrix_lem_4 d1).2 ⟨(matrix_linear_eq_lem_6820 core_arithmetic_le_lem_1694 h1).mono (le _ (by omega)), (matrix_linear_eq_lem_6820 y2 h2).mono (le _ (by omega)),
    (matrix_linear_eq_lem_6820 h_val_hyp_172 fun i j => (abs_neg _).trans_le (matrix_linear_eq_lem_8048.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (matrix_linear_eq_lem_6820 IsWittSubspaceLtPred50 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact abs_le_lem_1554 (h4 i j) (matrix_linear_eq_lem_8048.mul h2 i j)
theorem matrix_linear_eq_lem_2668 : Ext → IsMatrixLinearIffPred48 → IsMatrixLinearExistsPred650 → IsMatrixLinearExistsPred176 := by
  rintro ⟨fr, -, -, ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, -, val_fld_2816, -⟩, -⟩ val_fld_146 submodule_le_lem_172 g r R₀ hR hg hr
  obtain ⟨c, matrix_linear_eq_lem_4104, submodule_le_lem_172⟩ := submodule_le_lem_172 (g + g) (r + r) _ (hR.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at matrix_linear_eq_lem_4104
  have k := CoreArithmeticNs2786.const (Fintype.card (artinGaloisDef_1040 ((g + g) + (r + r))))
  have p := (CoreArithmeticNs2786.polynomial_rings_eq_lem_6.add (.const 2)).pow c
  obtain ⟨e, coreArithmeticDef_1016, he⟩ := (k.mul ((k.mul (p.mul .polynomial_rings_eq_lem_6)).mul (k.mul ((k.mul ((CoreArithmeticNs2786.const 1).mul p)).mul (.const 1))))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 6) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨e, coreArithmeticDef_1016, fun α α' D 𝔲 Y T T' h h' ⟨CoreArithmeticNs646, Z, IsConvexMeasureExistsPred82⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, polynomial_rings_not_lem_24, ⟨δ, hδ, convexMeasureDef_106⟩, polynomial_rings_le_lem_1608⟩ => ?_⟩
  have hμ := matrix_linear_iff_lem_464 h h'
  have h_eq_hyp_4272 := ArtinGaloisNs1838.det_iff_lem_4 hμ
  have coreArithmeticDef_854 : ∀ {A : AbelianHeightsNs14 (g + r) ℚ}, IsMatrixLinearMemPred2 A → OptimalSubvarieties.toC A * (OptimalSubvarieties.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (ArtinGaloisNs1838.det_iff_lem_4 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r, artinGaloisDef_1512 (matrixLinearDef_806 α α') (zmodDef_96 T T') = zmodDef_96 (artinGaloisDef_1512 α T) (artinGaloisDef_1512 α' T') :=
    fun T a T' a' => by
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (val_fld_1812 g r T a).2.2.2 α h
      obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (val_fld_1812 g r T' a').2.2.2 α' h'
      have c1 := ((val_fld_146 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((val_fld_146 g r g r).1 _ _).1.2 ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩
      obtain ⟨core_arithmetic_le_lem_4402, val_fld_2500, -⟩ := (val_fld_1812 _ _ _ c1).2.2.2 _ hμ
      refine matrix_linear_eq_lem_5806 val_fld_1812 core_arithmetic_le_lem_4402 c2 ?_
      rw [val_fld_2500, ((val_fld_146 g r g r).1 _ _).2.2 c1, ((val_fld_146 g r g r).1 _ _).2.2 c2, polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690,
        show OptimalSubvarieties.toC (matrixLinearDef_806 α α') = matrixLinearDef_806 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') from matrix_linear_eq_lem_2106 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := matrixLinearDef_806 (OptimalSubvarieties.toC α)⁻¹ (OptimalSubvarieties.toC α')⁻¹) (by rw [matrix_eq_lem_304, coreArithmeticDef_854 h, coreArithmeticDef_854 h', matrix_linear_eq_lem_2410]), matrix_eq_lem_304, matrix_eq_lem_304]
  obtain ⟨hT, hT'⟩ := ((val_fld_146 g r g r).1 _ _).1.1 polynomial_rings_not_lem_24.1
  obtain ⟨val_fld_1926, val_lt_lem_128⟩ := ArtinGaloisNs1838.det_exists_lem_54 h_eq_hyp_4272 𝔮
  have deriv_norm_integral_le_lem_2 : CoreArithmeticNs3878 D (matrixLinearDef_806 α α') := ⟨CoreArithmeticNs646, matrixLinearDef_806 Z Z', (matrix_linear_eq_lem_2106 (Int.castRingHom ℚ) _ _).trans (by
    erw [IsConvexMeasureExistsPred82, hZ']; rw [core_arithmetic_eq_lem_7274, core_arithmetic_eq_lem_7274, matrix_lt_lem_112, matrix_lt_lem_112, smul_add])⟩
  have hν := matrix_linear_eq_lem_9974 hμ ((log_sum_prod_exists_lem _ _).2.2.1 _ (MatrixLinearNs1842.G.matrix_linear_eq_lem_3084 hδ)).1
  obtain ⟨γ, hγ, matrix_linear_le_lem_2338⟩ := submodule_le_lem_172 _ D hν (by simpa only [matrix_eq_lem_1702, one_mul] using matrix_linear_eq_lem_7024 deriv_norm_integral_le_lem_2 1 δ⁻¹.1)
  obtain ⟨E, PolynomialRingsNs1206, -, ib⟩ := schemes_curves_iff_lem_200.1 (matrix_linear_le_lem_2338.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨val_fld_1926, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((val_fld_2816 _ _ _ hμ).2.2.2 _ _ val_lt_lem_128).2.2 _ polynomial_rings_not_lem_24.1).2.1 polynomial_rings_not_lem_24,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← ArtinGaloisNs1838.matrix_eq_of_det_lem_14 h_eq_hyp_4272 A] at hA ⊢
    show ArtinGaloisNs1838.IsMatrixLinearIffPred84 (matrixLinearDef_806 α α') ((matrixLinearDef_806 α α')⁻¹ * A * matrixLinearDef_806 α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (convexMeasureDef_106 ((val_lt_lem_128 _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show matrixLinearDef_806 α α' * A * (matrixLinearDef_806 α α')⁻¹ ∈ Submodule.span ℚ _
    have CoreArithmeticNs3744 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 PolynomialRingsNs1206.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero CoreArithmeticNs3744 CoreArithmeticNs3744)).1 (Submodule.subset_span ⟨val_fld_1926.smul_mem _ ((val_lt_lem_128 A).1 a1), ?_⟩)
    obtain ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ((ib.mul (ArtinGaloisNs1838.MatrixLinearNs1146.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((matrix_abs_lt_lem_74.mul ib.mvpoly_poly_eq_lem_4).mul matrix_abs_lt_lem_74).mvpoly_poly_eq_lem_14).mono (he (D + N))
    refine ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans ?_⟩
    have h_eq_hyp_8010 := ArtinGaloisNs1838.det_iff_lem_4 ((log_sum_prod_exists_lem _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← matrix_norm_le_lem (matrix_linear_eq_lem_9974 ((log_sum_prod_exists_lem _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ArtinGaloisNs1838.matrix_mem_lem_264, ArtinGaloisNs1838.matrix_mem_lem_264, inv_inv,
      ← ArtinGaloisNs1838.matrix_mem_lem_264 δ]
    show _ = _ * ((E * E : ℚ) • (matrixLinearDef_806 α α' * A * (matrixLinearDef_806 α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_eq_hyp_8010]
  · rw [← (((val_fld_2816 _ _ _ h).2.2.2 _ _ ((val_fld_2816 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := (val_fld_1812 g r T₁ h1).2.2.2 _ (val_fld_2816 _ _ _ h').1
    have polynomial_rings_eq_lem_3516 := polynomial_rings_eq_lem_4406 _ h'
    rw [mul_nonsing_inv _ (ArtinGaloisNs1838.det_iff_lem_4 h'), ((fr.hL2 _).2.2.1 _).1] at polynomial_rings_eq_lem_3516
    rw [polynomial_rings_eq_lem_3516, ← (((val_fld_2816 _ _ _ h').2.2.2 _ _ ((val_fld_2816 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, polynomial_rings_le_lem_1608 T₀ h0 _ mvpoly_poly_eq_lem_1986 ?_, rfl⟩
    have polynomial_rings_exists_lem_690 := (((val_fld_2816 _ _ _ (val_fld_2816 _ _ _ hμ).1).2.2.2 _ _ (ArtinGaloisNs1838.artin_galois_eq_lem_822 h_eq_hyp_4272 val_lt_lem_128)).2.2 _ ad.1).2.1 ad
    rwa [polynomial_rings_eq_lem_3516, ← act _ h0.1 _ mvpoly_poly_eq_lem_1986, ← ((val_fld_1812 _ _ _ (((val_fld_146 g r g r).1 _ _).1.2 ⟨h0.1, mvpoly_poly_eq_lem_1986⟩)).2.2.2 _ hμ).2.2 _ (val_fld_2816 _ _ _ hμ).1,
      nonsing_inv_mul _ h_eq_hyp_4272, ((fr.hL2 _).2.2.1 _).1] at polynomial_rings_exists_lem_690
end OptimalSubvarieties.MatrixLinearNs1698
end
section
set_option linter.deprecated false
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem submodule_card_prop_lem {𝔰 : Lie g} (h : ∀ A, A ∈ 𝔰 ↔ PolynomialRingsNs660 A) :
    ComplexAnalyticNs60 𝔰.toSubmodule (Fintype.card (artinGaloisDef_1040 g) * (1 * 1) + Fintype.card (artinGaloisDef_1040 g) * (1 * 1)) := by
  refine ⟨{l | ∃ x y : artinGaloisDef_1040 g, l = entryLinearMap ℚ ℚ x y ∘ₗ (LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ))}, ?_, fun A => (h A).trans ⟨?_, fun k =>
      Matrix.ext fun x y => k _ ⟨x, y, rfl⟩⟩⟩
  · rintro _ ⟨x, y, rfl⟩
    exact ArtinGaloisNs1838.matrix_abs_le_lem_22.2 fun i j => ArtinGaloisNs1838.matrix_abs_le_lem_22.1 (((ArtinGaloisNs1838.submodule_matrix_le_lem_12 i j).mvpoly_poly_eq_lem_4.mul matrix_abs_lt_lem_74).add (matrix_abs_lt_lem_74.mul (ArtinGaloisNs1838.submodule_matrix_le_lem_12 i j))) x y
  · rintro k _ ⟨x, y, rfl⟩
    exact congrFun (congrFun k x) y
theorem matrix_linear_prop_lem_370 (fr : MatrixLinearNs1854.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (matrix_linear_eq_lem_4104 : c₀⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀) : ∃ f, CoreArithmeticNs2786 (CoreArithmeticNs1418.E 10 R₀) f ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c₀ τ →
    ∀ D P, MatrixLinearNs26 (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', mvpoly_poly_eq_lem_1986, hc', witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_3918 g c₀ c0 _ (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg) matrix_linear_eq_lem_4104
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at mvpoly_poly_eq_lem_1986
  have hc := lt_min hc' one_pos
  obtain ⟨C, polynomial_rings_eq_lem_4406, witt_subspace_le_lem_560⟩ := matrix_linear_eq_lem_5724 (artinGaloisDef_1040 g × Fin r) _ (pow_pos hc 2) _ (hR.E 4) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))) (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 3) hR
    ((CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (CoreArithmeticNs1418.abs_le_lem_1526 mvpoly_poly_eq_lem_1986 (hR.E 3).core_arithmetic_le_lem_116) (by positivity)).core_arithmetic_eq_lem_16 CoreArithmeticNs1418.Le.abelian_heights_le_lem_14))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at polynomial_rings_eq_lem_4406
  replace polynomial_rings_eq_lem_4406 := Nat.ceil_le.2 polynomial_rings_eq_lem_4406
  refine ⟨_, ((CoreArithmeticNs2786.const ⌈C⌉₊).mul ((CoreArithmeticNs2786.polynomial_rings_eq_lem_6.mul (CoreArithmeticNs2786.polynomial_rings_eq_lem_6.mul (.const (Fintype.card (artinGaloisDef_1040 g × Fin r))))).add (.const 1))).mono (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 9) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.val_fld_3972 _ (Fin r) _ _ _ hc ((fr.val_fld_3972 _ (Fin r) _ _ _ hc' (witt_subspace_eq_lem_3180 τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (matrixMatrixDef_250 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ) from kronecker_one _] at w
  have u : IsUnit (IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ)).det := isUnit_det_of_right_inverse (B := IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ)⁻¹) (by
    rw [← matrix_linear_eq_lem_10842, mul_nonsing_inv _ (by rw [((fr.val_fld_5668 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), matrix_linear_eq_lem_2414])
  have tm : ∀ A B : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ, matrixMatrixDef_80 (A * B) = matrixMatrixDef_80 A * matrixMatrixDef_80 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg matrixMatrixDef_80 h.2.1
  have h3 := congrArg matrixMatrixDef_80 h.2.2.1
  have h4 : IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ) * MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P) = MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P) * IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ) := h.2.2.2
  rw [show MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P) = matrixMatrixDef_80 P by ext; simp [MatrixLinearNs790.submoduleMatrixMatrixDef_2, MatrixLinearNs790.matrixMatrixDef_106, matrixMatrixDef_80]] at h4
  rw [tm, show matrixMatrixDef_80 ((D : ℤ) • P) = (D : ℝ) • matrixMatrixDef_80 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show matrixMatrixDef_80 (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) = IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℝ) from (matrix_linear_eq_lem_1518 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show matrixMatrixDef_80 Pᵀ = (matrixMatrixDef_80 P)ᵀ from rfl] at h3
  have h5 : (matrixMatrixDef_80 P)ᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ) = IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ) * matrixMatrixDef_80 P := by
    rw [matrixMatrixDef_250, matrix_linear_eq_lem_1012, matrix_linear_eq_lem_10842, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have CoreArithmeticNs646 : (0 : ℝ) < D := by exact_mod_cast h.1
  have core_arithmetic_eq_lem_23628 := matrix_linear_eq_of_matrix_lem_750 (e := (D : ℝ)⁻¹ • matrixMatrixDef_80 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ CoreArithmeticNs646.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ CoreArithmeticNs646] at core_arithmetic_eq_lem_23628
  have := witt_subspace_le_lem_560 _ _ (D * (D * Fintype.card (artinGaloisDef_1040 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 CoreArithmeticNs646.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
theorem matrix_linear_eq_lem_1442 (matrix_linear_exists_lem_470 : coreArithmeticDef_964) : Ext → IsSubmoduleMatrixIffPred := by
  rintro ⟨fr, -⟩ g r R₀ hR hg hr
  obtain ⟨c₀, matrix_linear_eq_lem_4104, c0, red⟩ := matrix_linear_exists_lem_470 g R₀ hR hg
  obtain ⟨f, hf, H⟩ := matrix_linear_prop_lem_370 fr g r c0 R₀ hR hg hr matrix_linear_eq_lem_4104
  have mvpoly_poly_eq_lem_1986 := le_refl (CoreArithmeticNs1418.E 10 R₀)
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, core_arithmetic_le_lem_2090, -⟩ := fr.val_fld_1586 g
  obtain ⟨f', hf', H'⟩ : ∃ f', CoreArithmeticNs2786 (CoreArithmeticNs1418.E 10 R₀) f' ∧ ∀ U N, ComplexAnalyticNs60 U N → MatrixLinearNs1724 (U ⊓ 𝔰.toSubmodule) (f' N) :=
    ⟨_, ((CoreArithmeticNs2786.coreArithmeticDef_352 (artinGaloisDef_1040 g × artinGaloisDef_1040 g)).comp (CoreArithmeticNs2786.polynomial_rings_eq_lem_6.add (.const (Fintype.card (artinGaloisDef_1040 g) * (1 * 1) + Fintype.card (artinGaloisDef_1040 g) * (1 * 1))))).mono
      (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 9) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))), fun _ _ hU => ArtinGaloisNs1838.matrix_linear_eq_lem_2854 (hU.convex_measure_prop_lem_8 (submodule_card_prop_lem s1))⟩
  have k := CoreArithmeticNs2786.const (Fintype.card (artinGaloisDef_1040 g))
  obtain ⟨e, coreArithmeticDef_1016, he⟩ := ((hf'.comp ((k.mul ((CoreArithmeticNs2786.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((CoreArithmeticNs2786.coreArithmeticDef_352 (artinGaloisDef_1040 g × Fin r)).comp (hf.add (CoreArithmeticNs2786.polynomial_rings_eq_lem_6.mul (.const 1))))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 10) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨e, coreArithmeticDef_1016, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := matrix_linear_prop_lem_910 fr.hL2 hτ h γ
  have matrixMatrixDef_208 : ∀ A B : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ, MatrixLinearNs790.matrixMatrixDef_106 (A * B) = MatrixLinearNs790.matrixMatrixDef_106 A * MatrixLinearNs790.matrixMatrixDef_106 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have surjDef_24 : ∀ A : AbelianHeightsNs14 g ℤ, MatrixLinearNs790.matrixMatrixDef_106 (IsMvpolyPolyCardExistsPred10 (Fin r) A) = IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 A) := fun A => matrix_linear_eq_lem_1518 A (Int.castRingHom ℚ)
  have core_arithmetic_le_lem_4728 : IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ⁻¹.1) * IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ.1) = 1 := by
    rw [← matrix_linear_eq_lem_10842, ← ArtinGaloisNs1838.matrix_mem_lem_264, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), matrix_linear_eq_lem_2414]
  have core_arithmetic_le_lem_2850 : ∀ w, SchemesCurvesNs450 D (IsMvpolyPolyCardExistsPred10 (Fin r) γ.1 * P * IsMvpolyPolyCardExistsPred10 (Fin r) γ⁻¹.1) (combinatoricsGraphDef_32 γ.1 * w) ↔ SchemesCurvesNs450 D P w := fun w => by
    rw [SchemesCurvesNs450, SchemesCurvesNs450, ← matrix_iff_lem_92, mulVec_mulVec, matrixMatrixDef_208, matrixMatrixDef_208, surjDef_24, surjDef_24, mul_assoc, core_arithmetic_le_lem_4728, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ⁻¹.1)), core_arithmetic_le_lem_4728, one_mulVec] using this
  generalize IsMvpolyPolyCardExistsPred10 (Fin r) γ.1 * P * IsMvpolyPolyCardExistsPred10 (Fin r) γ⁻¹.1 = P' at h' core_arithmetic_le_lem_2850
  have ib : MatrixLinearNs1146 (f D) (MatrixLinearNs790.matrixMatrixDef_106 P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_le_lem_2090 (Set.range fun p : Fin r × Fin r => (MatrixLinearNs790.matrixMatrixDef_106 P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  let ψ : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ →ₗ[ℚ] (artinGaloisDef_1040 g × Fin r → ℚ) := toLin' (MatrixLinearNs790.matrixMatrixDef_106 P' - (D : ℚ) • 1) ∘ₗ (matrixDef_446 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ SchemesCurvesNs450 D P' w := fun w => by
    show (MatrixLinearNs790.matrixMatrixDef_106 P' - (D : ℚ) • 1) *ᵥ polynomialRingsDef_562 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, SchemesCurvesNs450]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    ArtinGaloisNs1838.matrix_linear_eq_of_matrix_lem_1150 (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : artinGaloisDef_1040 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((MatrixLinearNs790.matrixMatrixDef_106 P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((MatrixLinearNs790.matrixMatrixDef_106 P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (matrix_linear_mem_lem_1776 A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    ArtinGaloisNs1838.matrix_linear_eq_of_matrix_lem_1150 (ArtinGaloisNs1838.matrix_linear_eq_lem_2854 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (core_arithmetic_le_lem_2850 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(matrix_linear_ne_zero_lem_38 _).2 ((matrix_linear_eq_lem_5938 _ (MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P'))).1 h'.2.2.2), (s2 _).2 ((fr.val_fld_5668 g).1 _ hγ.1).2.1⟩
  · rw [SchemesCurvesNs450, ← matrix_iff_lem_92, mulVec_mulVec, ← (matrix_linear_eq_lem_5938 _ _).2 ((matrix_linear_mem_lem_1776 a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact ArtinGaloisNs1838.matrix_abs_le_lem_22.2 fun i j => ArtinGaloisNs1838.matrix_abs_le_lem_22.1 (((ArtinGaloisNs1838.submodule_matrix_le_lem_12 i j).mul (ib.sub' (·, p.1) (·, p.2))).core_arithmetic_prop_lem_12
      ((ib.sub' (·, p.1) (·, p.2)).mul (ArtinGaloisNs1838.submodule_matrix_le_lem_12 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine ArtinGaloisNs1838.matrix_abs_le_lem_22.2 fun i j => (ArtinGaloisNs1838.matrix_abs_le_lem_22.1 (ib.core_arithmetic_prop_lem_12 (ArtinGaloisNs1838.matrix_lt_lem_138.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((MatrixLinearNs790.matrixMatrixDef_106 P' - (D : ℚ) • 1) *ᵥ polynomialRingsDef_562 (single i j 1)) p
    rw [show polynomialRingsDef_562 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [polynomialRingsDef_562, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff
end OptimalSubvarieties.MatrixLinearNs1698
end
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]
theorem card_exists_lem_18 (l1 : coefficientNorm) : IsSubmoduleIffPred28 := fun g r R₀ hR hg hr => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (artinGaloisDef_1040 g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, by rw [← hn]; exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))), fun τ hτ B Y hB matrix_eq_zero_lem_168 => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := polynomial_rings_eq_lem_3516.setFinite.fintype
  have combinatoricsGraphDef_234 : Fintype.card b ≤ n := polynomial_rings_eq_lem_3516.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun l : b => (mvpoly_poly_eq_lem_1986 l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (artinGaloisDef_1040 g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = polynomialRingsDef_562 (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, polynomialRingsDef_562, hC, ← matrix_linear_ne_zero_lem_38, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = polynomialRingsDef_562 w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, polynomial_rings_eq_lem_4406]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg polynomialRingsDef_562 h)
  have matrix_linear_eq_lem_12938 : ∀ y ∈ submoduleMatrixSubmoduleDef ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = polynomialRingsDef_562 y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, polynomialRingsDef_562] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => matrix_linear_eq_lem_12938 _ (matrix_eq_zero_lem_168 _ (mvpoly_poly_eq_lem_1986 l.2).1)
  have e : (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_det_eq_lem_370 (E := IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) (j := IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, IsMvpolyPolyCardExistsPred10, IsMvpolyPolyCardExistsPred10, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, IsMvpolyPolyCardExistsPred10, IsMvpolyPolyCardExistsPred10, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ matrixMatrixDef_250 τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← matrix_linear_eq_of_matrix_lem_1358]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 polynomial_rings_eq_lem_3516
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((matrix_linear_eq_of_matrix_lem_1358 (artinGaloisDef_132 τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, polynomialRingsDef_562, mul_apply, hC, ← matrix_linear_ne_zero_lem_38, submoduleMatrixMatrixDef_2, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (abelian_heights_le_lem_520 (abelian_heights_le_lem_520 (A := Cᵀ) (B := IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (matrix_linear_mem_lem_1776 _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (matrix_linear_mem_lem_1776 _ _ _))
  generalize (Cᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ) * C).det = d at d0 linear_recurrence_eq_lem_486 dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at linear_recurrence_eq_lem_486
  have CoreArithmeticNs646 := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨CoreArithmeticNs646, by rw [← Matrix.mul_assoc, linear_recurrence_eq_lem_486, Matrix.smul_mul], linear_recurrence_eq_lem_500, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le combinatoricsGraphDef_234).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) combinatoricsGraphDef_234)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * MatrixLinearNs790.submoduleMatrixMatrixDef_2 _ = MatrixLinearNs790.submoduleMatrixMatrixDef_2 _ * _
    rwa [show MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [SchemesCurvesNs450, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [linear_recurrence_eq_lem_486]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ polynomialRingsDef_562 w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ polynomialRingsDef_562 w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 CoreArithmeticNs646.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (mvpoly_poly_eq_lem_1986 l.2).1
end OptimalSubvarieties.MatrixLinearNs1698
end
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix MatrixLinearNs2372
theorem finrank_exists_lem_8 : IsAbsExistsPred208 := fun r R₀ hR hr => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (MatrixLinearNs1734 r ℚ) = n := ⟨_, rfl⟩
  have matrix_linear_eq_lem_4104 : n ≤ CoreArithmeticNs1418.E 1 R₀ := by
    rw [← hn, Module.finrank_matrix, Module.finrank_self]; exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  obtain ⟨e, mvpoly_poly_eq_lem_1986, he⟩ := ArtinGaloisNs1838.matrix_linear_eq_lem_9410 (Fin n × Fin n) _ (hR.E 2) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at mvpoly_poly_eq_lem_1986
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ MatrixLinearNs748.finrank_submodule_le_lem_16 {A ∈ L | ∃ B : MatrixLinearNs1734 r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have core_arithmetic_eq_lem_23628 : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (core_arithmetic_eq_lem_23628 k).apply]
  have coreArithmeticDef_2492 : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have sumDef_200 : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, witt_subspace_eq_lem_336, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (coreArithmeticDef_2492 (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          coreArithmeticDef_2492 (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_2980 (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ IsConvexMeasureExistsPred82 a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have matrix_linear_eq_lem_4104 : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have mvpoly_poly_eq_lem_1986 : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (matrix_linear_eq_lem_4104 _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have polynomial_rings_eq_lem_4406 : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (matrix_linear_eq_lem_4104 _) (Nat.mul_le_mul_right _ mvpoly_poly_eq_lem_1986)
  have matrix_linear_mem_lem_1776 : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast matrix_linear_mem_lem_1776 p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at witt_subspace_eq_lem_336 matrix_linear_mem_lem_1776 polynomial_rings_eq_lem_4406
  have polynomial_rings_eq_lem_3516 : q ≤ W * (Y + 2) ^ 2 := witt_subspace_eq_lem_336.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) polynomial_rings_eq_lem_3516).trans polynomial_rings_eq_lem_4406, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (core_arithmetic_eq_lem_23628 _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (core_arithmetic_eq_lem_23628 l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast polynomial_rings_eq_lem_4406 : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (coreArithmeticDef_2492 (by rw [Nat.abs_cast]; exact_mod_cast polynomial_rings_eq_lem_3516) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        coreArithmeticDef_2492 (coreArithmeticDef_2492 (coreArithmeticDef_2492 abs_two.le (matrix_linear_mem_lem_1776 p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, matrix_linear_prop_of_sum_lem_102 β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (matrix_linear_ne_zero_lem_38 ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, matrix_linear_prop_of_sum_lem_102 β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)
end OptimalSubvarieties.MatrixLinearNs1698
end
