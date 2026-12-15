import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_3088 : IsArtinGaloisEqPred486 := by
  intro core_arithmetic_eq_lem_17194 S K _ A z ν ω ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138⟩ hω
  have al := core_arithmetic_eq_lem_17194.alg K A
  have mvpolyPolyDef_182 := core_arithmetic_eq_lem_17194.mon K A
  have a0 : WittSubspaceNs1056 A fun _ => 0 := by simpa using al.nat 0
  have a1 : WittSubspaceNs1056 A fun _ => 1 := by simpa using al.nat 1
  have h1 (i t) : WittSubspaceNs1056 A fun τ => (z.map τ.φ).complex_analytic_eq_lem_98 ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (abelian_heights_eq_lem_2914 _ _).1) (al.atom _ (abelian_heights_eq_lem_2914 _ _).2))
        (al.mul _ _ (al.atom _ (abelian_heights_eq_lem_2914 _ _).1) (al.atom _ (abelian_heights_eq_lem_2914 _ _).2))) (al.atom _ (val_fld_1812 _ _))
    · simp only [PolynomialRingsNs50.complex_analytic_eq_lem_98, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (log_sum_prod_exists_lem _ _)) (al.atom _ (val_fld_5106 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (val_fld_2816 _ _))
  have h2 (i t) : WittSubspaceNs1056 A fun τ => (z.map τ.φ).IsSubmoduleAbsExistsPred66 ν i t := by
    rcases t with t | t
    · simp only [PolynomialRingsNs50.IsSubmoduleAbsExistsPred66, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      exacts [a1, a0]
    · refine al.det _ _ fun j l => ?_
      simp only [Matrix.updateCol_apply]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (log_sum_prod_exists_lem _ _)) (al.atom _ (val_fld_5106 _ _)), h1 _ _]
  have h3 (t) : CombinatoricsGraphNs4 A fun τ => (z.map τ.φ).artinGaloisDef_1142 τ.v ν t := by
    rcases t with t | t
    exacts [mvpolyPolyDef_182.one, mvpolyPolyDef_182.inv _ (core_arithmetic_eq_lem_17194.mat K _ A _ _ (fun _ => 1) h1 fun _ => mvpolyPolyDef_182.one).1]
  have h4 {r} (M : Matrix (Fin r) (Fin S.M) K) (h : ∀ i j, M i j ∈ (A : Set K)) (w) :
      CombinatoricsGraphNs4 A fun τ => coreArithmeticDef_98 τ.v (M.map τ.φ) (ω τ w) :=
    (core_arithmetic_eq_lem_17194.mat K _ A _ (fun τ => M.map τ.φ) (fun τ => ω τ w) (fun i j => al.atom _ (h i j)) (hω w)).2.1
  exact ⟨(core_arithmetic_eq_lem_17194.trop K A).log _ (mvpolyPolyDef_182.max _ _ mvpolyPolyDef_182.one (mvpolyPolyDef_182.sup _ _ fun a =>
      (core_arithmetic_eq_lem_17194.mat K _ A _ _ _ h2 h3).2.2 (fun τ => (z.map τ.φ).p a) fun i => al.atom _ (val_fld_4138 a i))),
    (core_arithmetic_eq_lem_17194.trop K A).log _ (mvpolyPolyDef_182.mul _ _ (mvpolyPolyDef_182.mul _ _ (mvpolyPolyDef_182.mul _ _ (mvpolyPolyDef_182.mul _ _ (h4 _ log_sum_prod_exists_lem _) (h4 _ (fun i j => (abelian_heights_eq_lem_2914 i j).1) _))
      (h4 _ val_fld_1812 _)) (h4 _ val_fld_5106 _)) (h4 _ val_fld_2816 _))⟩

end Arithmetic2.Parshin.Data2
