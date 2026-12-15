import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNsPrimeSpectrumIdeal
import Proofs.SchemesCurves.AbelianSettingAlgebraic2
set_option autoImplicit false

open CategoryTheory NumberField Module Additive in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_62 (wd : AbelianSetting.CMFieldProperties) (matrix_linear_le_lem_368 : ∃ B, AbelianSetting.Count2 B) : CanonicalHeights.IsAbelianHeightsEqPred394 := by
  intro K _ g H
  obtain ⟨B, c⟩ := matrix_linear_le_lem_368
  obtain ⟨l, -, hl⟩ := c (g + _) (_ + _ + ⌈Real.exp H⌉₊) K (le_min (Nat.le_add_left _ g) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨l.map fun A : AbelianSetting.AbelianVariety K => Arithmetic2.AbelianHeights.AbelianVariety.mk A.toGrp.X A.toGrp.grp A.proper A.integral, fun A d ⟨_, ⟨S, s1, s2⟩, _⟩ => ?_⟩
  obtain ⟨A', m, ⟨e⟩⟩ := hl ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨d.le.trans (Nat.le_add_right _ _), fun w u => (((wd.1 K).2 _).2.1 w).2 (by
    intro p _ e s n P h1 h2 h3 h4
    exact congrArg (fun Q : A.SchemesCurvesStruct210 => (toMul Q).left) (s1 w (fun a => u (AbelianHeightsNs.computable_abs_exists_lem s2 (Nat.le_add_left _ _) a)) 
      (AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun q => by rw [eq_ratCast (algebraMap ℚ _) q, map_ratCast]) (fun x => s.commutes x)
      ⟨p, inferInstance, e, h1, h2⟩ n (ofMul P) h3 h4))⟩
  exact ⟨_, List.mem_map_of_mem m, AbelianHeightsNs.prime_spectrum_ideal_norm_ideal_le_lem_2 e⟩
