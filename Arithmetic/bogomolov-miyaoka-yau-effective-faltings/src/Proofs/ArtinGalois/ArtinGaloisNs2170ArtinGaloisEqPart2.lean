module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart10

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

private theorem artin_galois_eq_of_deg_lem_10 {W D : CoreArithmeticNs1746 k F} (hW : LinearRecurrenceNs6 W) (P : CoreArithmeticNs226 k F)
    (hD : (W - D + IsConvexMeasureExistsPred2 P).degree < 0) : tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) + 1 = tensorLiouvilleDef_12 D := by
  have matrix_linear_exists_lem_288 : (IsConvexMeasureExistsPred2 P).degree = 1 := by simp
  have e1 : tensorLiouvilleDef_12 (W - D) = 0 := by
    rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 ?_, finrank_bot]
    rw [map_add, matrix_linear_exists_lem_288] at hD
    omega
  have e2 : tensorLiouvilleDef_12 (W - (D - IsConvexMeasureExistsPred2 P)) = 0 := by
    rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 ?_, finrank_bot]
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  have h1 := hW D
  have h2 := hW (D - IsConvexMeasureExistsPred2 P)
  rw [e1] at h1
  rw [e2, map_sub, matrix_linear_exists_lem_288] at h2
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_508 {D : CoreArithmeticNs1746 k F} {P : CoreArithmeticNs226 k F} {f : F} (hf : f ∈ matrixDef_200 D)
    (hP : f ∉ matrixDef_200 (D - IsConvexMeasureExistsPred2 P)) : P.nat_deg_exists_lem f = -D P := by
  have linear_recurrence_eq_lem_96 : f ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  rw [artin_galois_iff_lem_798 linear_recurrence_eq_lem_96] at hf
  by_contra coeff_ne_zero_of_val_lem
  refine hP ((artin_galois_iff_lem_798 linear_recurrence_eq_lem_96).2 fun Q => ?_)
  by_cases hQ : Q = P
  · subst hQ
    have := hf Q
    simp
    omega
  · simpa [Finsupp.single_apply, Ne.symm hQ] using hf Q

private theorem supp_mem_lem_68 {D : CoreArithmeticNs1746 k F} {P : CoreArithmeticNs226 k F} {f : F} (linear_recurrence_eq_lem_96 : f ≠ 0)
    (h : f ∈ matrixDef_200 (D - IsConvexMeasureExistsPred2 P)) : P ∈ (val_iff_lem_160 k f + D).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, supp_eq_lem_4]
  have := (artin_galois_iff_lem_798 linear_recurrence_eq_lem_96).1 h P
  simp at this
  omega

theorem artin_galois_eq_lem_1076 {x : F} (hx : IsDerivCoeffExistsPred2 k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ genus k F) :
    ∃ s ∈ submoduleDef_316 k x n, ∃ s' ∈ submoduleDef_316 k x n, s ≠ 0 ∧ s' ≠ 0 ∧
      ∀ P : CoreArithmeticNs226 k F, P.nat_deg_exists_lem s = -((n : ℤ) • submoduleSuppDef k x) P ∨ P.nat_deg_exists_lem s' = -((n : ℤ) • submoduleSuppDef k x) P := by
  have hW := artin_galois_eq_lem_3216 hx
  obtain ⟨IsPolyCoeffNatDegLePred6, -⟩ := hW.deg_ne_lem
  set W := submoduleSuppDef k x
  set D : CoreArithmeticNs1746 k F := (n : ℤ) • W with hD
  have hneg (P : CoreArithmeticNs226 k F) : (W - D + IsConvexMeasureExistsPred2 P).degree < 0 := by
    have e : (W - D + IsConvexMeasureExistsPred2 P).degree = (1 - (n : ℤ)) * W.degree + 1 := by
      simp [D, map_sub]
      ring
    rw [e, IsPolyCoeffNatDegLePred6]
    have h1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
    nlinarith
  have h_step_hyp_2004 (P : CoreArithmeticNs226 k F) : ¬ matrixDef_200 D ≤ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) := fun h => by
    have a := Submodule.finrank_mono h
    have b := artin_galois_eq_of_deg_lem_10 hW P (hneg P)
    unfold tensorLiouvilleDef_12 at b
    omega
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (CoreArithmeticNs226 k F))
  have hbot : matrixDef_200 D ≠ ⊥ := fun h => h_step_hyp_2004 P₀ (h ▸ bot_le)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p : Option (val_iff_lem_160 k s + D).support → Submodule k (matrixDef_200 D) := fun i =>
    i.elim ⊥ fun P => (matrixDef_200 (D - IsConvexMeasureExistsPred2 P.1)).comap (matrixDef_200 D).subtype
  have hcov : ⋃ i, (p i : Set (matrixDef_200 D)) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    rcases i with _ | P
    · have : (⟨s, hs⟩ : matrixDef_200 D) ∈ (⊥ : Submodule k (matrixDef_200 D)) := by
        simp only [p, Option.elim] at hi
        rw [hi]
        trivial
      exact hs0 (by simpa using this)
    · exact h_step_hyp_2004 P.1 (Submodule.comap_subtype_eq_top.1 hi)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : (v : F) ≠ 0 := fun h => core_arithmetic_eq_lem_15176 none (by simp [p, Subtype.ext_iff, h])
  refine ⟨s, hs, v, v.2, hs0, abs_sum_le_lem_246, fun P => ?_⟩
  by_cases h : s ∈ matrixDef_200 (D - IsConvexMeasureExistsPred2 P)
  · right
    refine artin_galois_eq_lem_508 v.2 fun hv' => core_arithmetic_eq_lem_15176 (some ⟨P, supp_mem_lem_68 hs0 h⟩) ?_
    simpa [p] using hv'
  · exact Or.inl (artin_galois_eq_lem_508 hs h)

theorem submodule_eq_lem_218 {x : F} (hx : IsDerivCoeffExistsPred2 k x) {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (hg : 2 ≤ genus k F) :
    Submodule.span k (Set.image2 (· * ·) (submoduleDef_316 k x n : Set F) (submoduleDef_316 k x m)) = submoduleDef_316 k x (n + m) := by
  obtain ⟨s, hs, s', hs', hs0, h_ne_zero_hyp_1960, h_supp_mem_hyp_54⟩ := artin_galois_eq_lem_1076 hx hn hg
  have hW := artin_galois_eq_lem_3216 hx
  obtain ⟨IsPolyCoeffNatDegLePred6, -⟩ := hW.deg_ne_lem
  set W := submoduleSuppDef k x
  have hsum : (m : ℤ) • W + (n : ℤ) • W = ((n + m : ℕ) : ℤ) • W := by
    push_cast
    rw [← add_smul, add_comm (m : ℤ)]
  have h_mem_hyp_1406 : tensorLiouvilleDef_12 (W - (m : ℤ) • W + (n : ℤ) • W) = 0 := by
    rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 ?_, finrank_bot]
    have e : (W - (m : ℤ) • W + (n : ℤ) • W).degree = (1 - (m : ℤ) + n) * W.degree := by
      simp [map_sub]
      ring
    rw [e, IsPolyCoeffNatDegLePred6]
    have h1 : (n : ℤ) + 2 ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
    nlinarith
  have key := artin_galois_eq_lem_3328 (D := (m : ℤ) • W) (D' := (n : ℤ) • W) hW hs hs' hs0 h_ne_zero_hyp_1960 h_supp_mem_hyp_54 h_mem_hyp_1406
  rw [hsum] at key
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := artin_galois_mem_lem_690 ha hb
    rwa [add_comm, hsum] at this
  · change matrixDef_200 _ ≤ _
    rw [key]
    refine sup_le ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s, hs, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s', hs', b, hb, rfl⟩

end ArtinGaloisNs2170
