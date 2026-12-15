module
public import Proofs.PolynomialRings.ArtinGaloisNs1264ArtinGaloisIff
public import Proofs.ArtinGalois.LogCotangentArtinGaloisLe
public import Proofs.MatrixLinear.LogCotangentDeriv96

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1264
open MvPolynomial PolynomialRingsNs1216
variable (S : MatrixLinearNs708)

def ArtinGaloisStruct554 (A : Set (S.G.CoreArithmeticNs62 S.E)) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (W : S.G.CoreArithmeticNs62 L),
    S.IsMvpolyPolyEqZeroPred46 A W → ∀ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), W.ConvexMeasureNs74 y → S.ω.IsAbelianHeightsEqZeroPred8 b y →
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ≤ d

theorem ArtinGaloisStruct328 (A : Set (S.G.CoreArithmeticNs62 S.E)) (hA : (0 : S.G.CoreArithmeticNs62 S.E) ∈ A) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L) (_ : IsScalarTower S.k S.E L)
      (W : S.G.CoreArithmeticNs62 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), S.ω.IsAbelianHeightsEqZeroPred8 b y ∧ W.ConvexMeasureNs74 y ∧ S.IsMvpolyPolyEqZeroPred46 A W ∧
      (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ∧ ArtinGaloisStruct554 S A d := by
  classical
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (W : S.G.CoreArithmeticNs62 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L),
      S.ω.IsAbelianHeightsEqZeroPred8 b y ∧ W.ConvexMeasureNs74 y ∧ S.IsMvpolyPolyEqZeroPred46 A W ∧ (n : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))
  have hP0 : P 0 := by
    obtain ⟨b, y, hy, hW⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (0 : S.G.CoreArithmeticNs62 S.E)
    exact ⟨S.E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW,
      fun q e hq h => h 0 hA, by simp⟩
  have h_abs_le_hyp_186 : ∀ n, P n → n ≤ S.r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, -, hn⟩
    exact_mod_cast hn.trans (ArtinGaloisNs2386.artin_galois_le_lem_2636 S.E y)
  have h_eq_hyp_4996 : P (Nat.findGreatest P (S.r + 1)) := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, h_step_hyp_45492, hd⟩ := h_eq_hyp_4996
  refine ⟨Nat.findGreatest P (S.r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy,
    hW, h_step_hyp_45492, hd, ?_⟩
  intro L' _ _ _ _ W' h_step_hyp_40116 b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((ArtinGaloisNs2386.artin_galois_le_lem_2636 S.E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest P (S.r + 1) < m := by exact_mod_cast hlt
  have hP1 : P (Nat.findGreatest P (S.r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', h_step_hyp_40116, by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_abs_le_hyp_186 _ hP1) hP1

theorem artin_galois_mem_lem_658 {A : Set (S.G.CoreArithmeticNs62 S.E)} (hA : ∀ p : S.G.CoreArithmeticNs62 S.E, S.IsMvpolyPolyEqZeroPred46 A p → p ∈ A) {K : Type}
    [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.CoreArithmeticNs62 K} (hP : S.IsMvpolyPolyEqZeroPred46 A P)
    {p : S.G.CoreArithmeticNs62 S.E} (hp : p ∈ S.abelianHeightsDef_224 P) : p ∈ A :=
  hA p fun q e hq h0 => hp q e hq (hP q e hq h0)

theorem artin_galois_prop_lem_2086 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (p : S.G.CoreArithmeticNs62 S.E) : p.Specialises S.E (S.const L p) :=
  CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 (AlgHom.id S.E S.E) Function.injective_id (Algebra.ofId S.E L) p.1.rep
    (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p) (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p))

theorem artin_galois_prop_lem_564 (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E))
    (hH : ∀ p : S.G.CoreArithmeticNs62 S.E, S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) p → p ∈ H) {d : ℕ}
    (hd : ArtinGaloisStruct554 S (H : Set (S.G.CoreArithmeticNs62 S.E)) d) {K K' : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K']
    {Z : S.G.CoreArithmeticNs62 K} (IsConvexMeasureExistsPred82 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.ConvexMeasureNs74 y) (hb : S.ω.IsAbelianHeightsEqZeroPred8 b y) (h_step_hyp_33460 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))) {η : S.G.CoreArithmeticNs62 K'}
    (hη : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) η) {z w c : S.G.CoreArithmeticNs62 S.E} (hz : z ∈ S.abelianHeightsDef_224 Z)
    (hw : w ∈ S.abelianHeightsDef_224 η) (hc : c ∈ S.abelianHeightsDef_224 η) : z + w - c ∈ S.abelianHeightsDef_224 Z := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hwH : w ∈ H := artin_galois_mem_lem_658 S hH hη hw
  have mvpoly_poly_coeff_eq_lem_106 : ∀ t : S.G.CoreArithmeticNs62 S.E, S.const S.E t = t := fun t => S.G.matrix_linear_eq_lem_228 S.homogeneous t
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E K K'
  have hZ' : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (Z + S.const K w) := polynomial_rings_prop_lem_1886 S H IsConvexMeasureExistsPred82 hwH
  have hX := polynomial_rings_prop_of_inj_lem_4 S H i i' hi hZ' hη
  have hXZ : (S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
      S.G.map S.homogeneous (i'.restrictScalars S.k) η).Specialises S.E Z := by
    have h1 : (Z + S.const K w).Specialises S.E (Z + S.const K w) := fun _ _ _ h => h
    have h2 : η.Specialises S.E (S.const K w) := CoreArithmeticNs62.Specialises.trans hw (artin_galois_prop_lem_2086 S w)
    have := S.G.polynomial_rings_prop_of_inj_lem_60 S.homogeneous i i' hi h1 h2
    rwa [add_sub_cancel_right] at this
  set X := S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
    S.G.map S.homogeneous (i'.restrictScalars S.k) η with h_step_hyp_53260
  have coeff_ne_zero_of_val_lem : X.1.rep b ≠ 0 := hXZ.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 X) hy (by rw [hb.2.1]; exact one_ne_zero)
  have h_step_hyp_56816 : X.ConvexMeasureNs74 ((X.1.rep b)⁻¹ • X.1.rep) := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 X).smul (inv_ne_zero coeff_ne_zero_of_val_lem)
  have h_mem_hyp_2296 : ((X.1.rep b)⁻¹ • X.1.rep) b = 1 := by simp [inv_mul_cancel₀ coeff_ne_zero_of_val_lem]
  have h_step_hyp_35494 : S.ω.IsAbelianHeightsEqZeroPred8 b ((X.1.rep b)⁻¹ • X.1.rep) :=
    ⟨hb.1, h_mem_hyp_2296, fun j => h_step_hyp_56816.mvpoly_poly_iff_lem_6 S.homogeneous j⟩
  have h_eq_hyp_4346 : Z.Specialises S.E X :=
    hXZ.artin_galois_prop_lem_134 h_step_hyp_56816 hy h_mem_hyp_2296 hb.2.1 ((hd K₂ X hX b _ h_step_hyp_56816 h_step_hyp_35494).trans h_step_hyp_33460)
  have h3 : (Z + S.const K w).Specialises S.E (z + w) := by
    have := MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_prop_lem_350 S hz w
    rwa [mvpoly_poly_coeff_eq_lem_106] at this
  have h4 := S.G.polynomial_rings_prop_of_inj_lem_60 S.homogeneous i i' hi h3 hc
  exact h_eq_hyp_4346.trans h4

end Corollaries.LogCotangent.ArtinGaloisNs1264
