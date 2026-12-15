import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3
import Proofs.SchemesCurves.HyperbolicSchemesCurvesIdealPart2

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2

namespace SchemesCurvesNs878

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem schemes_curves_prop_of_scheme_lem_46 {Y : ArtinGaloisNs80 k K} {X X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X} (g : X' ⟶ X) [IsIso g]
    (h : IsSchemePropPred18 Y f η) : IsSchemePropPred18 Y (g ≫ f) (η ≫ inv g) := by
  obtain ⟨ι, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

theorem schemes_curves_prop_of_scheme_lem_130 {X : Scheme.{0}} (t : SchemesCurvesNs936.SchemesCurvesNs174 X) :
    IsIso (t.schemesCurvesDef_52 0) := by
  have hd : t.ideal_prime_eq_zero_lem (Nat.zero_le 0) = 𝟙 _ := by
    rw [SchemesCurvesNs936.SchemesCurvesNs174.ideal_prime_eq_zero_lem, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rw [SchemesCurvesNs936.SchemesCurvesNs174.schemesCurvesDef_52, hd]
  infer_instance

theorem schemes_curves_exists_of_scheme_lem_6 (h_step_hyp_47444 : IdealStruct44) {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    (t : SchemesCurvesNs936.SchemesCurvesNs174 X) (hY : IsSchemePropPred18 Y f η) (htop : Nonempty t.top) :
    ∀ i, i ≤ t.length → ∃ (Y' : ArtinGaloisNs80 k K) (η' : Spec (CommRingCat.of K) ⟶ t.IsAbsEqPred4 i),
      IsSchemePropPred18 Y' (t.schemesCurvesDef_52 i ≫ f) η' ∧ η' ≫ t.schemesCurvesDef_52 i = η ∧
        ∀ b', ∃ b, Y.artin_galois_eq_lem_7100 b ≤ Y'.artin_galois_eq_lem_7100 b' := by
  intro i
  induction i with
  | zero =>
    intro _
    have := schemes_curves_prop_of_scheme_lem_130 t
    exact ⟨Y, η ≫ inv (t.schemesCurvesDef_52 0), schemes_curves_prop_of_scheme_lem_46 _ hY, by simp,
      fun b' => ⟨b', le_rfl⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨h_matrix_hyp_28, h_ne_zero_hyp_1258, h_le_hyp_6506, h_eventually_hyp_204, hle⟩ := ih (Nat.le_of_succ_le hi)
    have coeff_ne_zero_of_val_lem : Nonempty (t.IsAbsEqPred4 (i + 1)) := ⟨(t.ideal_prime_eq_zero_lem hi).base htop.some⟩
    obtain ⟨Y', η', hY', val_fld_128, hle'⟩ := schemes_curves_prop_of_ideal_scheme_lem_110 h_step_hyp_47444 h_matrix_hyp_28 (t.schemesCurvesDef_52 i ≫ f) h_ne_zero_hyp_1258
      (t.schemesCurvesDef_78 i) (t.center i) h_le_hyp_6506 (t.prop_fld_1030 i hi) coeff_ne_zero_of_val_lem
    have hs : t.schemesCurvesDef_78 i ≫ t.schemesCurvesDef_52 i = t.schemesCurvesDef_52 (i + 1) :=
      t.schemes_curves_eq_lem_1100 (Nat.le_succ i)
    refine ⟨Y', η', ?_, ?_, fun b' => ?_⟩
    · rw [← hs, Category.assoc]
      exact hY'
    · rw [← hs, ← Category.assoc, val_fld_128, h_eventually_hyp_204]
    · obtain ⟨b, hb⟩ := hle' b'
      obtain ⟨b₀, hb₀⟩ := hle b
      exact ⟨b₀, hb₀.trans hb⟩

end SchemesCurvesNs878

theorem schemes_curves_eq_lem_128 : IsCoreArithmeticEqPred1812 := by
  intro h_step_hyp_47444 k K _ _ _ Y X f η t hY htop
  exact SchemesCurvesNs878.schemes_curves_exists_of_scheme_lem_6 h_step_hyp_47444 t hY htop t.length le_rfl

end Arithmetic2.Hyperbolic.Log2
