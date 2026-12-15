import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe
import Proofs.ArtinGalois.Data2CoeffEqZero

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_4858 : IsArtinGaloisEqPred628 := by
  intro hp convexMeasureDef_652 core_arithmetic_eq_lem_16174 en mvpoly_poly_ideal_mem_lem_34 mvpoly_poly_tot_deg_exists_lem_18 matrixLinearDef_1624 le g L
  obtain ⟨A, hA, mvpoly_poly_tot_deg_exists_lem_18⟩ := mvpoly_poly_tot_deg_exists_lem_18 L
  refine ⟨g * A, by positivity, fun K _ _ _ X s b V hb hL ⟨f, Z, h1, h2, h3⟩ => ?_⟩
  have hf : LinearRecurrenceNs4 X 1 f := ⟨h1, h2⟩
  obtain ⟨M, Q, hQ⟩ := en ArtinGaloisStruct462 K X s b hb L
  obtain ⟨Z', V', -, hV⟩ := (le K X s g L b hb hL).2 f hf
  obtain ⟨p1, -, p2⟩ := core_arithmetic_eq_lem_16174 ArtinGaloisStruct462 K X s b hb L 1 M Q g f one_pos hL hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf)
  obtain ⟨r1, r2⟩ := convexMeasureDef_652 ArtinGaloisStruct462 (Fin M) g (val_prod_le_lem Q f)
  obtain ⟨σ, hσ⟩ := r1.mp (p1 h1)
  obtain ⟨E, _, _, _, T, hE, IsConvexMeasureExistsPred82⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 hp
    (insert ((val_prod_le_lem Q f).submatrix id σ).det (Finset.univ.image b ∪ (Z ∪ Z')))
  obtain ⟨-, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := mvpoly_poly_ideal_mem_lem_34 E T
  have hr (j : Fin g) : mvpolyPolyDef_48 T (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ∧
      T.matrix_linear_eq_lem_60 (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ≤ finrank ℚ E * (A * (ht b + 1)) := by
    obtain ⟨-, h4, i, i', l, h5, core_arithmetic_eq_lem_23628⟩ : Q (σ j) ∈ measurableDef_6 X b L := hQ ▸ ⟨_, rfl⟩
    exact mvpoly_poly_tot_deg_exists_lem_18 E T s b i i' l _ (by unfold ConvexMeasureNs1206 at hL; omega) h5 (fun i => IsConvexMeasureExistsPred82 _ (by simp)) core_arithmetic_eq_lem_23628 h4
  obtain ⟨a1, a2⟩ := witt_subspace_eq_lem_3180 _ (IsConvexMeasureExistsPred82 _ (Finset.mem_insert_self _ _))
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := s2 _ (-1) a1
  obtain ⟨c1, c2⟩ := witt_subspace_eq_lem_2272 (Fin g) _ fun j => (hr j).1
  obtain ⟨d1, d2, -⟩ := s1 _ _ mvpoly_poly_eq_lem_1986 c1
  have key (v : AbsoluteValue ArtinGaloisStruct462 ℝ) : -Real.log (IsWittSubspaceEqPred1374 v X b L 1 f) ≤ -1 * Real.log (v ((val_prod_le_lem Q f).submatrix id σ).det) +
      ∑ j, -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l)) := by
    have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) 1 j := by
      obtain ⟨c, h, h'⟩ := (p2 v).1 j
      exact h' ▸ v.pos h
    have := Real.log_le_log (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => pos (σ j)))
      ((r2 v _ fun j => (pos j).le).2.1 σ)
    rw [Real.log_mul (v.pos hσ).ne' (Finset.prod_pos fun j _ => pos (σ j)).ne',
      Real.log_prod fun j _ => (pos (σ j)).ne', ← matrixLinearDef_1624 ArtinGaloisStruct462 K X s b hb L 1 M Q g f one_pos hL hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf) v] at this
    simp only [wt, pow_one] at this
    rw [Finset.sum_neg_distrib]
    linarith
  have := (h3 E T fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha])).trans ((s1 _ _ (hV E T fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha])).1 d1).2.2 0
    (fun v => by simpa using key _) fun v => key _)
  rw [d2, polynomial_rings_eq_lem_4406, a2, c2] at this
  have h7 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => (hr j).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact le_of_mul_le_mul_left (by linarith) hE

end Arithmetic2.Parshin.Data2
