import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem matrix_det_ne_zero_lem_26 {k : Type} [Field k] {r : ℕ} {M : Fin r → Fin r → k} (h : ∀ i j, M i j = if i = j then 1 else 0) :
    (Matrix.of M).det ≠ 0 := by
  have : Matrix.of M = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem artin_galois_eq_lem_10554 : IsSchemesCurvesEqPred26 := by
  intro cl sp mvpolyPolyDef_182 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl g n₀ n₁ N L z s b X e hf
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp (hf.mono fun _ h => h.x)
  obtain ⟨⟨l, l'⟩, hle, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic (N, N))).mp
    (hj.mono fun i h => by
      obtain ⟨l, l', h1, h2, h3⟩ := h
      exact (⟨(l, l'), ⟨h1, h2⟩, h3⟩ : ∃ x ∈ Set.Iic (N, N), (X i).x = x.2 + (Φ i (z j) - x.1)⁻¹))
  have hX' : ∀ᶠ i in U, (X i).x = Φ i (l' + (z j - l)⁻¹) := by
    filter_upwards [hx, artin_galois_le_lem_1072 hl (z j) l l'] with i h1 h2
    rw [h1, h2]
  obtain ⟨D, hD⟩ := cl.val_fld_2444 k₀ F₀ (l' + (z j - l)⁻¹) fun c hc => by
    obtain ⟨i, h1, h2⟩ := (hX'.and (hl.comm c)).exists
    exact artin_galois_ne_lem_38 (X i) _ (by rw [h1, hc, h2])
  let X₀ : Frame k₀ F₀ := ⟨_, D, hD⟩
  have hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x := hX'
  obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 I U k₀ F₀ k F φ Φ hl
  obtain ⟨i₀, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := (hf.and <| (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2.and <|
    (sp.val_fld_442 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1.and <| (artin_galois_eventually_lem_26 sp hl hX).and hl.const.mvpoly_poly_eq_lem_20).exists
  have hg : genus k₀ F₀ = g := a2.symm.trans a1.genus
  have hb : MatrixLinearNs118 X₀ b := a3.mp a1.branch
  have mm := (sp.card_prod_le_lem_2 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z
  have key (w : ℕ) : ∃ e₀ : Fin (dim g w) → F₀, w ∈ convex_measure_le_of_zmod_lem n₀ n₁ → (LinearRecurrenceNs4 X₀ w e₀ ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k₀) ∉ Set.range b) ∧
        ∀ i j, core_arithmetic_iff_lem_726 X₀ z (J j) (e₀ i) = if i = j then 1 else 0) ∧ ∀ᶠ i in U, ∀ j, e i w j = Φ i (e₀ j) := by
    by_cases hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h2 := (artin_galois_le_lem_296 a1.low.2.1 a1.low.2.2 hw).1
    have polynomial_rings_eq_lem_4466 := sp.forms I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w
    obtain ⟨J, matrix_eq_zero_lem_168, hJ'⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Iic fun _ : Fin (dim g w) => (N, N, N))).mp (hf.mono fun i h => by
        obtain ⟨J, h1, h2⟩ := (h.basis w hw).2
        exact (⟨J, fun j => (h1 j).1, fun j => (h1 j).2, h2⟩ : ∃ J ∈ Set.Iic fun _ : Fin (dim g w) => (N, N, N),
          (∀ j, ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
            ∀ a j, core_arithmetic_iff_lem_726 (X i) (fun j => Φ i (z j)) (J j) (e i w a) = if a = j then 1 else 0))
    have hm := (hf.and hJ').mono fun i h => (mvpolyPolyDef_182 k (F i) (X i) s _ h.1.branch (fun j => Φ i (z j)) w _ (e i w)
      (h.1.basis w hw).1).2 J h.2.1 (matrix_det_ne_zero_lem_26 h.2.2)
    obtain ⟨f, hf₀⟩ := (sum_exists_lem sp X₀ hg a1.low.1).2 w h2
    obtain ⟨i₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352⟩ := (hJ'.and <| hm.and <|
      (eventually_all.mpr fun j => artin_galois_iff_lem_702 hl.const b (J j).1).and <|
      (polynomial_rings_eq_lem_4466.2 (hg ▸ a1.low.1) (by omega) _ _ hf₀).and <| hl.const.mvpoly_poly_eq_lem_20.and <|
      (hl.const.det (Matrix.of fun i j => core_arithmetic_iff_lem_726 X₀ z (J j) (f i))).and
      (eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (f a))).exists
    have hoff (j) := (polynomial_rings_eq_lem_3516 j).mp (mvpoly_poly_eq_lem_1986.1 j)
    obtain ⟨⟨e₀, c1, c2⟩, -⟩ := (mvpolyPolyDef_182 k₀ F₀ X₀ s b hb z w _ f hf₀).2 J hoff fun h0 => polynomial_rings_eq_lem_4406.2.1 _ polynomial_rings_exists_lem_690 (by
      rw [h0, core_arithmetic_le_lem_4402] at val_fld_2500
      simp only [val_fld_2352]
      exact val_fld_2500.symm)
    refine ⟨e₀, fun _ => ⟨⟨c1, J, fun j => ⟨matrix_eq_zero_lem_168 j, hoff j⟩, c2⟩, ?_⟩⟩
    filter_upwards [hf, hJ', hm, artin_galois_eventually_lem_106 hl.const, eventually_all.mpr fun a => polynomial_rings_eq_lem_4466.1 _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 c1 a),
      eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (e₀ a)] with i d1 d2 d3 core_arithmetic_le_lem_3474 combinatorics_graph_eq_lem_3330 matrix_eq_zero_lem_198 a
    exact d3.2.2 _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 (d1.basis w hw).1 a) _ (combinatorics_graph_eq_lem_3330 a) fun j => by rw [d2.2, matrix_eq_zero_lem_198, c2, core_arithmetic_le_lem_3474]
  choose e₀ he using key
  refine ⟨X₀, e₀, ⟨a1.low, hg, ⟨j, l, l', hle.1, hle.2, rfl⟩, hb, fun i h => a1.ne i (by rw [h, polynomial_rings_le_lem_1056]), ⟨?_, a1.coreArithmeticDef_826.2⟩,
    fun w hw => (he w hw).1⟩, hX.and ((eventually_all_finset _).mpr fun w hw => (he w hw).2)⟩
  have := a1.coreArithmeticDef_826.1
  rwa [ConvexMeasureNs1206, polynomial_rings_le_lem_1128] at this

end Arithmetic2.Parshin.Data2
