import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 Filter

namespace TensorLiouvilleNs204

theorem tensor_liouville_iff_lem_46 {I : Type} {l : Filter I} [l.NeBot] {A : I → Prop} {B : Prop}
    (h : ∀ᶠ i in l, (A i ↔ B)) : (∀ᶠ i in l, A i) ↔ B := by
  refine ⟨fun hA => ?_, fun hB => h.mono fun i hi => hi.2 hB⟩
  obtain ⟨i, h1, h2⟩ := (hA.and h).exists
  exact h2.1 h1

theorem tensor_liouville_iff_lem_2 {I : Type} (U : Ultrafilter I) {A : I → Prop} {B : Prop}
    (h : (∀ᶠ i in U, A i) ↔ B) : ∀ᶠ i in U, (A i ↔ B) := by
  by_cases hB : B
  · exact (h.2 hB).mono fun i hi => iff_of_true hi hB
  · have hn : ∀ᶠ i in U, ¬A i := Ultrafilter.eventually_not.2 (mt h.1 hB)
    exact hn.mono fun i hi => iff_of_false hi hB

theorem core_arithmetic_prop_lem_82 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place k F) {n : ℤ} {a : F}
    (ha : a ∈ P.R) (hn : n ≤ 0) : P.suppSumProdDef n a := by
  refine Or.inr ?_
  unfold Place.nat_deg_exists_lem
  simp only [ha, ↓reduceIte]
  exact hn.trans (Int.natCast_nonneg _)

theorem tensor_liouville_prop_of_inj_lem_4 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) : MatrixLinearNs118 X b ↔ Function.Injective b ∧ 2 ≤ s ∧
      (∀ y : Place k K, y.suppSumProdDef 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b) ∧
      ∀ y : Place k K, y.suppSumProdDef (-1) X.x :=
  ⟨fun h => ⟨h.inj, h.two, h.matrix_linear_ne_zero_lem_412, h.inf⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end TensorLiouvilleNs204

open TensorLiouvilleNs204 in
theorem tensor_liouville_eq_lem_494 : IsArtinGaloisEqPred690 := by
  intro hL hC I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_hyp_59918 X₀ X sp hx mvpoly_poly_submodule_exists_lem_6 s b
  obtain ⟨hK, h_step_hyp_24696, -⟩ := hC I U k₀ F₀ k F φ Φ h_step_hyp_59918 X₀ X sp hx mvpoly_poly_submodule_exists_lem_6
  have hinj : ∀ᶠ i in U, (Function.Injective (fun j => φ i (b j)) ↔ Function.Injective b) := by
    have h2 : ∀ᶠ i in U, ∀ p : Fin s × Fin s, (φ i (b p.1) = φ i (b p.2) ↔ b p.1 = b p.2) :=
      eventually_all.2 fun p => h_step_hyp_59918.const.polynomial_rings_iff_of_mvpoly_poly_lem (b p.1) (b p.2)
    filter_upwards [h2] with i hi
    exact ⟨fun h j j' e => h ((hi (j, j')).2 e), fun h j j' e => h ((hi (j, j')).1 e)⟩
  have h_sum_eq_zero_hyp : (∀ᶠ i in U, ∀ y : Place k (F i), y.suppSumProdDef 0 (X i).x → (X i).K y ≠ 0 →
      y.val (X i).x ∈ Set.range (fun j => φ i (b j))) ↔
      ∀ y : Place k₀ F₀, y.suppSumProdDef 0 X₀.x → X₀.K y ≠ 0 → y.val X₀.x ∈ Set.range b := by
    constructor
    · intro h P hP hKP
      have h1 : ∀ᶠ i in (U : Filter I), P.val X₀.x ∈ Set.range b := by
        filter_upwards [h, hx, mvpoly_poly_submodule_exists_lem_6.ge P 0 X₀.x, hK P, mvpoly_poly_submodule_exists_lem_6.val P X₀.x,
          eventually_all.2 fun j => h_step_hyp_59918.const.polynomial_rings_iff_of_mvpoly_poly_lem (P.val X₀.x) (b j)] with i hi hxi IsSumExistsPred28 h_eq_hyp_2782 core_arithmetic_eq_lem_15176 heq
        obtain ⟨j, hj⟩ := hi (sp i P) (by rw [hxi]; exact IsSumExistsPred28.2 hP) (by rw [h_eq_hyp_2782]; exact hKP)
        rw [hxi, core_arithmetic_eq_lem_15176] at hj
        exact ⟨j, ((heq j).1 hj.symm).symm⟩
      exact h1.exists.elim fun _ h => h
    · intro h0
      filter_upwards [h_step_hyp_24696, hx, (eventually_all_finset X₀.K.support).2 fun P _ => mvpoly_poly_submodule_exists_lem_6.ge P 0 X₀.x,
        (eventually_all_finset X₀.K.support).2 fun P _ => mvpoly_poly_submodule_exists_lem_6.val P X₀.x] with i h1 hxi h2 h3
      intro y hy h_step_hyp_10820
      obtain ⟨P, hP, rfl⟩ := h1 y h_step_hyp_10820
      have h_step_hyp_36616 : P ∈ X₀.K.support := Finsupp.mem_support_iff.2 hP
      rw [hxi] at hy ⊢
      obtain ⟨j, hj⟩ := h0 P ((h2 P h_step_hyp_36616).1 hy) hP
      exact ⟨j, by rw [h3 P h_step_hyp_36616, ← hj]⟩
  have hinf : (∀ᶠ i in U, ∀ y : Place k (F i), y.suppSumProdDef (-1) (X i).x) ↔ ∀ y : Place k₀ F₀, y.suppSumProdDef (-1) X₀.x := by
    constructor
    · intro h P
      have h1 : ∀ᶠ i in (U : Filter I), P.suppSumProdDef (-1) X₀.x := by
        filter_upwards [h, hx, mvpoly_poly_submodule_exists_lem_6.ge P (-1) X₀.x] with i hi hxi IsSumExistsPred28
        exact IsSumExistsPred28.1 (hxi ▸ hi (sp i P))
      exact h1.exists.elim fun _ h => h
    · intro h0
      have : ∀ i, Nonempty (Place k (F i)) := fun i => @Infinite.nonempty _ (hL.val_fld_5518 k (F i))
      refine tensor_liouville_eventually_lem_4 U (fun i (y : Place k (F i)) => y.suppSumProdDef (-1) (X i).x) fun Q => ?_
      rcases mvpoly_poly_submodule_exists_lem_6.all Q with h_supp_mem_hyp_54 | ⟨P, hP⟩
      · filter_upwards [h_supp_mem_hyp_54 X₀.x, hx] with i h1 h2
        rw [h2]
        exact core_arithmetic_prop_lem_82 (Q i) h1 (by norm_num)
      · filter_upwards [hP, hx, mvpoly_poly_submodule_exists_lem_6.ge P (-1) X₀.x] with i h1 h2 h3
        rw [h1, h2]
        exact h3.2 (h0 P)
  refine ⟨tensor_liouville_iff_lem_2 U ?_, fun h => eventually_all.2 fun j => ?_⟩
  · simp only [tensor_liouville_prop_of_inj_lem_4, eventually_and, eventually_const]
    rw [tensor_liouville_iff_lem_46 hinj, h_sum_eq_zero_hyp, hinf]
  · rcases h j with ⟨n, hn⟩ | ⟨y, hy0, h_step_hyp_17542, hyv⟩
    · filter_upwards [h_step_hyp_59918.const.natCast n] with i hi
      exact Or.inl ⟨n, by rw [hn, hi]⟩
    · filter_upwards [hx, mvpoly_poly_submodule_exists_lem_6.ge y 0 X₀.x, hK y, mvpoly_poly_submodule_exists_lem_6.val y X₀.x] with i h1 h2 h3 h4
      exact Or.inr ⟨sp i y, by rw [h1]; exact h2.2 hy0, by rw [h3]; exact h_step_hyp_17542, by rw [h1, h4, hyv]⟩

end Arithmetic2.Parshin.CoreArithmeticNs48
