import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_212 : IsArtinGaloisEqPred1522 := by
  intro core_arithmetic_eq_lem_17194 ce K _ A
  have al := core_arithmetic_eq_lem_17194.alg K A
  have mvpolyPolyDef_182 := core_arithmetic_eq_lem_17194.mon K A
  have tr := core_arithmetic_eq_lem_17194.trop K A
  have h1 (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K) (hb : ∀ i, b i ∈ A) (hξ : ∀ j, ξ j ∈ A) (j) :
      CombinatoricsGraphNs4 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j :=
    mvpolyPolyDef_182.pow _ w (mvpolyPolyDef_182.inf _ _ fun l => mvpolyPolyDef_182.atom _ (al.sub _ _ (al.atom _ (hξ j)) (al.atom _ (hb l))))
  refine ⟨h1, fun S z ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138, val_fld_5732⟩ => ?_⟩
  have sub (f g) (hf : MatrixLinearRingNs2 A f) (hg : MatrixLinearRingNs2 A g) : MatrixLinearRingNs2 A fun τ => f τ - g τ := by
    simpa [sub_eq_add_neg] using tr.add _ _ hf (tr.neg _ hg)
  have mul (f) (c : ℝ) (n : ℤ) (h : c = n) (hf : MatrixLinearRingNs2 A f) : MatrixLinearRingNs2 A fun τ => c * f τ := h ▸ tr.int f n hf
  have h2 (n) : MatrixLinearRingNs2 A fun τ => artin_galois_exists_lem_16 τ.v (z.map τ.φ).b (z.map τ.φ).u n :=
    tr.log _ (mvpolyPolyDef_182.sup _ _ fun q => mvpolyPolyDef_182.sup _ _ fun σ => mvpolyPolyDef_182.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (log_sum_prod_exists_lem _ _)) (al.atom _ (log_sum_prod_exists_lem _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (ν) : MatrixLinearRingNs2 A fun τ => (z.map τ.φ).coreArithmeticDef_22 τ.v ν := by
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (val_fld_5732 ν)
      fun w j => h1 _ _ w _ _ m1 abelian_heights_eq_lem_2914 j
    exact tr.add _ _ (tr.add _ _ (mul _ _ (2 * S.g - 2) (by simp) (sub _ _ (tr.add _ _ c1 (h2 _)) (h2 _)))
      (mul _ _ (3 * (ν : ℕ)) (by simp) (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (mvpolyPolyDef_182.atom _ (al.atom _ (val_fld_5732 ν).1)))))))
      (mul _ _ S.A (by simp) c2)
  have h4 : MatrixLinearRingNs2 A fun τ => (z.map τ.φ).sumDef_256 τ.v :=
    tr.min _ _ (mul _ _ (2 * S.g - 2) (by simp) (h2 _)) (tr.inf _ _ h3)
  exact ⟨h4, sub _ _ (tr.add _ _ (mul _ _ (S.m.choose 2) (by simp [Nat.cast_choose_two]) h4)
    (tr.log _ (core_arithmetic_eq_lem_17194.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (val_fld_2816 i j)) (h1 _ _ _ _ _ m1 val_fld_1812)).1))
    (tr.log _ (core_arithmetic_eq_lem_17194.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (val_fld_4138 i j)) (h1 _ _ _ _ _ m1 val_fld_5106)).1)⟩

end Arithmetic2.Parshin.Data2
