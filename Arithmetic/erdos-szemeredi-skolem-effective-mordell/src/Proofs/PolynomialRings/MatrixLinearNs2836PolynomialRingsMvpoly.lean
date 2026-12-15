module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_526 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : ArtinGaloisNs1256.ArtinGaloisNs2364 g I) : ArtinGaloisNs1256.ArtinGaloisNs2364 g' I := by
  obtain ⟨f, hf, h_mem_hyp_2074⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, (combinatorics_graph_eq_lem_6106 σ σ g g' _ 0).1 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded2]⟩
  · obtain ⟨a, ha⟩ := h_mem_hyp_2074 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

public theorem polynomial_rings_eq_lem_926 : IsWittSubspaceEqPred182 := by
  classical
  intro G G' hG g M s T R U hL hT hR hU
  have h := hG.1
  obtain ⟨_, _, _, _, -, hι, -⟩ := hT.sized
  have h_step_hyp_278 : card (T.cone.θ ⊕ T.cone.η) + card (CoreArithmeticNs3768 g M) ≤ s := by
    simpa only [Fintype.card_sum] using hι
  have hΦ : card T.cone.Φ ≤ s := by
    rw [Fintype.card_congr T.val_fld_2292]
    have := hT.level
    omega
  have hgs : g ≤ s := by
    have := hT.level
    omega
  have hE : card (MatrixStruct28 g M) ≤ card (CoreArithmeticNs3768 g M) := Fintype.card_subtype_le _
  have hk : T.cone.k₁ ≤ s * s + 3 * s + 3 := by
    rw [T.k₁_eq, abelianHeightsDef_282]
    have h1 := Nat.div_le_self (g * (g + 1)) 2
    have h2 : g * (g + 1) ≤ s * s + s := by nlinarith
    linarith
  have h1 : s ≤ G^[2] s := h.core_arithmetic_le_lem_262 2 s
  have hsG : s ≤ G' s := hG.le h1 (by norm_num)
  have hsq : (s + 3) * (s + 3) ≤ G' s := hG.le (h.tensor_liouville_le_lem_8 (h.artin_galois_le_lem_3310 3 s) (h.artin_galois_le_lem_3310 3 s)) (by norm_num)
  have hss : s + s * s ≤ G' s := hG.le (h.log_le_lem_14 (h.up h1 (by norm_num)) (h.tensor_liouville_le_lem_8 h1 h1)) (by norm_num)
  have mono : ∀ {σ : Type} {P : MvPolynomial σ ℤ} {t : ℕ}, t ≤ G' s → Bounded2 t P → Bounded2 (G' s) P :=
    fun {σ} {P} {t} ht hP => (combinatorics_graph_eq_lem_6106 σ σ t (G' s) P 0).1 ht hP
  refine ⟨?_, ⟨fun f => mono hsG (hT.forms.1 f), fun E => mono hsG (hT.forms.2.1 _), fun a e e' c => ?_,
    fun α => mono hsG (hU α).1⟩, ?_, fun y => ?_⟩
  · show card (T.cone.θ ⊕ T.cone.η) + card T.cone.Φ + card (MatrixStruct28 g M) + g + T.cone.k₁ ≤ G' s
    nlinarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
      combinatorics_graph_eq_lem_6106 (Option (CoreArithmeticNs3768 g M)) (T.cone.θ ⊕ T.cone.η) s s (R (T.val_fld_4770 a) e e' (T.val_fld_4770 c)) 0
    obtain ⟨-, -, hX, -⟩ := combinatorics_graph_eq_lem_6106 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s 0 0
    refine mono hss (hA ((hR (T.val_fld_4770 a) e e').1 (T.val_fld_4770 c)).1 _ fun o => ?_)
    cases o with
    | none => exact hT.forms.2.2.2
    | some b => exact (combinatorics_graph_eq_lem_6106 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s (X (Sum.inl (T.val_fld_4770.symm b))) 0).1 (by have := hL.1; omega) (hX _)
  · obtain ⟨f, hf, h_exists_hyp_278, -⟩ := hT.artin_galois_iff_of_mvpoly_poly_lem_72
    exact polynomial_rings_prop_of_mvpoly_poly_lem_526 hsG ⟨f, fun j => ⟨(hf j).1, (hf j).2.1⟩, h_exists_hyp_278⟩
  · obtain ⟨f, hf, -, hint, -⟩ := hT.artin_galois_iff_of_mvpoly_poly_lem_72
    obtain ⟨q, hq, hqb, hmem⟩ := hint y
    refine ⟨q, hq, ⟨hqb.1.trans hsG, fun k => mono hsG (hqb.2 k)⟩, Ideal.span_le.2 ?_ hmem⟩
    rintro _ ⟨j, rfl⟩
    exact (hf j).1

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
