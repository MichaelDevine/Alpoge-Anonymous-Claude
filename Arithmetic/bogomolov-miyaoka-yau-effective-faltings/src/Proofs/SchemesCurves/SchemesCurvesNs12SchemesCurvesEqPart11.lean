import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry Module Height AbelianHeightsStateNs

theorem schemes_curves_eq_lem_3316 : IsCoreArithmeticEqPred60 := by
  intro Γ artin_galois_eq_lem_7100 Φ n N f polynomial_rings_iff_lem_218
  obtain ⟨ν, P, cover⟩ := Γ.val_fld_3986 Φ.toSchemesCurvesNs914
  choose c hc using fun j l => artin_galois_eq_lem_7100 Φ (P j).toComplexAnalyticNs64 ((P j).u l) n N f polynomial_rings_iff_lem_218
  refine ⟨∑ j, ∑ l, c j l, fun E L _ _ _ _ q W p z G a α core_arithmetic_eq_lem_6578 pl _ val => ?_⟩
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover.ge (Set.mem_univ (sum_eq_lem_44 q)))
  have e : Φ.π (sum_eq_lem_44 q) = sum_eq_lem_44 (p 0 ≫ Φ.π) :=
    (congrArg sum_eq_lem_44 core_arithmetic_eq_lem_6578.generic.1).trans (congrArg (p 0 ≫ Φ.π) (Subsingleton.elim (α := Spec (.of E)) _ _))
  obtain ⟨g, coreArithmeticDef_2634, b⟩ := ((P j).smooth _ ((P j).le m)).1 (e.symm ▸ core_arithmetic_eq_lem_6578.generic.2.2.2)
  obtain ⟨φ, hφ⟩ := ((Γ.val_fld_4532 _ (P j).U L).1 q).1 m
  let ψ : (P j).B →+* L := φ
  have k : ψ (algebraMap (P j).A (P j).B g) ≠ 0 :=
    (hφ _).2.2 ((Scheme.basicOpen_appLE Φ.π _ _ (P j).le g).ge ⟨m, b⟩)
  rw [(P j).eq' g coreArithmeticDef_2634, map_sum] at k
  obtain ⟨l, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_mul] at k
  exact (hc j l E L q W p z G a α core_arithmetic_eq_lem_6578 pl ((hφ _).2.1 (right_ne_zero_of_mul k)) val).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) (add_nonneg (add_nonneg (Finset.sum_nonneg
        fun _ _ => zero_le_logHeight₁ _) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)) (Nat.cast_nonneg _)))

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
