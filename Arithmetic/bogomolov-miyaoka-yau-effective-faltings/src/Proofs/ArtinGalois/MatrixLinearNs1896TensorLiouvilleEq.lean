import Proofs.ArtinGalois.MatrixLinearNs1896MatrixZmodMem

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

theorem tensor_liouville_eq_lem_146 : IsMatrixLinearEqPred302 := by
  intro ⟨hC, hA⟩ h_step_hyp_41426 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N u hN hu
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨S, T, hS, hT, hST⟩ := hN.1
  have hu' : ∀ c, u ≠ algebraMap Ω F c := hu u (by simp)
  have h1 : (1 : F) ≠ u := fun h => hu' 1 (by simp [← h])
  have h0 : u ≠ 0 := by simpa using hu' 0
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F y hy _ _ (artin_galois_eq_lem_5944 u).matrix_linear_ne_zero_of_matrix_lem_2).convexMeasureDef_638 _ _ hS.matrix_linear_ne_zero_of_matrix_lem_2
  obtain ⟨Q', h_step_hyp_16214, h_step_hyp_21878⟩ := (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F y hy _ _ (artin_galois_eq_lem_5944 u).matrix_linear_ne_zero_of_matrix_lem_2).convexMeasureDef_638 _ _ hT.matrix_linear_ne_zero_of_matrix_lem_2
  let i₀ : ({1, u} : Finset F) := ⟨1, by simp⟩
  let i₁ : ({1, u} : Finset F) := ⟨u, by simp⟩
  have hi : (Finset.univ : Finset ({1, u} : Finset F)) = {i₀, i₁} := by
    ext ⟨s, hs⟩
    simpa only [i₀, i₁, Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] using hs
  have coeff_ne_zero_of_val_lem : i₀ ≠ i₁ := fun h => h1 (congrArg Subtype.val h)
  refine ((((Q ∪ Q').image fun z => z i₁ / z i₀).finite_toSet).union
    (((h_step_hyp_41426 Ω F).2.2 u hu).1.preimage (algebraMap L Ω).injective.injOn)).subset fun c hc => by_contra fun hn => hc ?_
  rw [Set.mem_union, not_or] at hn
  let w : ({1, u} : Finset F) → L := fun s => if s = i₀ then -c else 1
  have hw : ∀ z ∈ Q ∪ Q', w ⬝ᵥ z ≠ 0 := fun z hz h => by
    rw [dotProduct, hi, Finset.sum_pair coeff_ne_zero_of_val_lem] at h
    simp only [w, if_pos, if_neg coeff_ne_zero_of_val_lem.symm] at h
    refine hn.1 (Finset.mem_image.2 ⟨z, hz, div_eq_of_eq_mul (fun h' => ?_) (by linear_combination h)⟩)
    have : z = 0 := funext fun s => by
      rcases Finset.mem_insert.1 (hi ▸ Finset.mem_univ s) with rfl | hs
      · exact h'
      · rw [Finset.mem_singleton.1 hs]
        simpa [h'] using h
    simp [this, witt_subspace_eq_lem_336, h_step_hyp_16214] at hz
  have e : u - IsAbelianHeightsLePred24 Ω c = ∑ s : ({1, u} : Finset F), IsAbelianHeightsLePred24 Ω (w s) * (s : F) := by
    rw [hi, Finset.sum_pair coeff_ne_zero_of_val_lem]
    simp only [w, if_pos, if_neg coeff_ne_zero_of_val_lem.symm, i₀, i₁, IsAbelianHeightsLePred24, map_neg, map_one]
    ring
  obtain ⟨a0, a1, a2⟩ := core_arithmetic_exists_lem_182 w (fun z hz => hw z (Finset.mem_union_left _ hz)) _ e
  obtain ⟨-, -, a3⟩ := h_step_hyp_21878 w (fun z hz => hw z (Finset.mem_union_right _ hz)) _ e
  obtain ⟨s1, -, s2⟩ := (h_step_hyp_41426 Ω F).1 _ (artin_galois_eq_lem_5944 u)
  have key : ∀ P ∈ (core_arithmetic_eq_lem_300 Ω (u - IsAbelianHeightsLePred24 Ω c) + val_iff_lem_160 Ω {1, u}).support, P.nat_deg_exists_lem (u - IsAbelianHeightsLePred24 Ω c) = 1 ∧ val_iff_lem_160 Ω {1, u} P = 0 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 a0] at hP
    have matrix_linear_le_lem_2040 := (P.matrix_linear_iff_lem_570 one_ne_zero).1 ((hC.val_fld_2362 Ω F _ _).1 (s1 1 (by simp)) P)
    have polynomial_rings_le_lem_1078 := (P.matrix_linear_iff_lem_570 h0).1 ((hC.val_fld_2362 Ω F _ _).1 (s1 u (by simp)) P)
    have core_arithmetic_le_lem_1400 : val_iff_lem_160 Ω {1, u} P = 0 ∨ P.nat_deg_exists_lem u = -val_iff_lem_160 Ω {1, u} P := by
      obtain ⟨s, hs, -, h⟩ := (s2 P).2
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl (by simpa [P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308] using h)
      · exact Or.inr (Finset.mem_singleton.1 hs ▸ h)
    have core_arithmetic_le_lem_2942 : ¬2 ≤ P.nat_deg_exists_lem (u - IsAbelianHeightsLePred24 Ω c) := fun h => hn.2 ⟨P, h⟩
    rw [P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308] at matrix_linear_le_lem_2040
    rcases lt_or_ge (P.nat_deg_exists_lem u) 0 with h | h
    · have : P.nat_deg_exists_lem (u - IsAbelianHeightsLePred24 Ω c) = P.nat_deg_exists_lem u := by
        rcases eq_or_ne (algebraMap L Ω c) 0 with h' | h'
        · simp [IsAbelianHeightsLePred24, h']
        · rw [sub_eq_add_neg, P.core_arithmetic_eq_lem_19856 hC h0 (by rwa [P.artin_galois_eq_lem_102 hC.val_eq_lem_308, hC.val_fld_270 Ω F P _ h'])]
      omega
    · have := (P.matrix_linear_iff_lem_570 a0).1 (P.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 (Or.inr h) (P.artin_galois_eq_lem_1500 hC.val_fld_270 _))
      omega
  have e1 : core_arithmetic_eq_lem_300 Ω (u - IsAbelianHeightsLePred24 Ω c) + val_iff_lem_160 Ω {1, u} = ∑ P ∈ (core_arithmetic_eq_lem_300 Ω (u - IsAbelianHeightsLePred24 Ω c) + val_iff_lem_160 Ω {1, u}).support, Finsupp.single P 1 :=
    (Finsupp.sum_single _).symm.trans (Finset.sum_congr rfl fun P hP => by
      simp [supp_eq_lem hC.val_fld_6160 a0, key P hP])
  generalize (core_arithmetic_eq_lem_300 Ω (u - IsAbelianHeightsLePred24 Ω c) + val_iff_lem_160 Ω {1, u}).support = Z at key e1
  refine ⟨Z, ⟨a0, ⟨w, e⟩, e1⟩, fun P hP => ⟨(key P hP).1, (key P hP).2, fun b => ?_⟩, ?_⟩
  · have matrix_linear_le_lem_2040 := (s2 P).1
    rw [(key P hP).2, eq_comm, neg_eq_zero] at matrix_linear_le_lem_2040
    rw [(hL.cl _ (artin_galois_eq_lem_5944 u)).2, core_arithmetic_eq_lem_236, hi, matrix_linear_le_lem_2040]
    simpa [i₀, i₁, P.tensor_liouville_eq_zero_lem_2 hC, P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr (key P hP).1.ge)]
      using b.artin_galois_exists_lem_4 c
  rw [show matrix_eq_of_mvpoly_poly_lem_14 Ω (fun s : ({1, u} : Finset F) => (s : F)) = val_iff_lem_160 Ω {1, u} from rfl, e1, ConvexMeasureNs34.sum_mem_lem_1654] at a2 a3
  obtain ⟨d1, d2⟩ := hL.add _ _ (core_arithmetic_eq_lem_154 K S) hN.1 (artin_galois_eq_lem_7160 hT) fun V hV => by
    rw [core_arithmetic_le_lem_6606, hST V hV, artin_galois_eq_lem_2674, div_mul_cancel₀ _ (artin_galois_ne_zero_lem_692 _ _)]
  have core_arithmetic_eq_lem_15176 := (Inter.ArtinGaloisNs282.mvpoly_poly_eq_lem_20 hm).le hm ⟨a1, rfl⟩ fun b => by
    rcases eq_or_ne (IsAbsExistsPred84 (fun s : ({1, u} : Finset F) => (s : F)) 1 b.1 (u - IsAbelianHeightsLePred24 Ω c)) 0 with h | h
    · rw [h, matrix_linear_eq_zero_lem_502]
    · exact matrix_linear_eq_zero_lem_146 ▸ log_sum_prod_ne_zero_lem (pos_iff_ne_zero.2 h)
        (csInf_le (OrderBot.bddBelow _) (e ▸ ConvexMeasureNs34.matrix_zmod_mem_lem b (artin_galois_eq_lem_5944 u).matrix_linear_ne_zero_of_matrix_lem_2 w))
  have d3 : (0 : ℝ) ≤ (val_iff_lem_160 Ω S).deg_ne_lem - (val_iff_lem_160 Ω T).deg_ne_lem := by
    have := hN.2
    rw [hL.deg N hN.1] at this
    rw [← (hL.cl S hS).1, d1, (hL.cl T hT).1, SchemesCurvesNs8.witt_subspace_le_lem_1044]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (genus Ω F)]
  have core_arithmetic_le_lem_3474 : ∀ P, affineHeight L (fun s : S => (s : F)) t P =
      affineHeight L (fun s : T => (s : F)) t P - integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l N P b) := fun P => by
    have z := hL.size _ hN.1 P
    have z' := hL.size _ (artin_galois_eq_lem_7160 hT) P
    simp only [affineHeight, ← (hL.cl S hS).2, ← (hL.cl T hT).2, d2]
    rw [← neg_add', add_comm, ← hm.val_fld_2324.add _ _ z.2 z'.2]
    exact congrArg (fun φ => -integrable_integral_eq_of_tendsto_lem φ) (funext fun b => artin_galois_le_lem_1172 (z.nat_deg_exists_lem_2 b).ne' (z'.nat_deg_exists_lem_2 b).ne')
  simp only [core_arithmetic_le_lem_3474, Finset.sum_sub_distrib] at a2
  have := mul_nonneg core_arithmetic_eq_lem_15176 d3
  rw [PolynomialRingsChainNs4.sum_eq_lem_42 hB hST.matrix_linear_prop_of_mvpoly_poly_lem_16 PolynomialRingsChainNs4.rfl, sum_eq_lem_42, map_sub, LinearMap.sub_apply, mul_sub, core_arithmetic_eq_lem_154, core_arithmetic_eq_lem_154, core_arithmetic_eq_lem_154, a2, a3]
  unfold submoduleDef_186 val_iff_lem_160 at *
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
