import Proofs.SchemesCurves.LinearRecurrenceNs164AbsStruct48
import Proofs.CoreArithmetic.PureShimuraCardExistsPred64
import Proofs.ArtinGalois.ArtinGaloisNs1886MatrixLinearLe
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff
import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.MatrixLinear.LMatrixLinearMem
import Proofs.MatrixLinear.AbelianHeightsNs16PolynomialRingsMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LinearRecurrenceNs164
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 Set
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
variable {D : PolynomialRingsNs280} {U V W : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

def IsFinrankExistsPred8 (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) : Prop := ∃ c : ℕ, ∀ y k, (S.C D).ArtinGaloisNs846 k y → D.CombinatoricsGraphNs366 y → ∃ N, D.CoreArithmeticNs2664 y N ∧ N ≤ (finrank ℚ k + 2) ^ c

theorem finrank_submodule_le_lem_18 (h : D.ArtinGaloisNs1668 U y) (h' : D.ArtinGaloisNs1668 V y) (l : V ≤ U) (m : D.finrankDef_12 U y ≤ D.finrankDef_12 V y) : matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 l)) (by rw [finrank_eq_lem_152 h, finrank_eq_lem_152 h']; omega)).ge.trans inf_le_left
theorem matrix_linear_le_lem_1784 (h : D.ArtinGaloisNs1668 U y) (t : D.CoreArithmeticNs236 V y) (l : V ≤ U) (m : D.finrankDef_12 U y ≤ D.finrankDef_12 V y) : V ≤ matrixLinearDef_916 D U V := by
  have p := finrank_submodule_le_lem_18 h t.1 l m
  have i : ∀ v, v ∈ matrixLinearDef_916 D U V ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ v ∈ V := fun v => by simp [matrixLinearDef_916, Submodule.mem_iInf]
  refine (t.2 (V ⊓ matrixLinearDef_916 D U V) (fun a a1 b mvpoly_poly_eq_lem_1986 => ⟨t.1.2.1 a a1.1 b mvpoly_poly_eq_lem_1986.1, (i _).2 fun u c => ?_⟩) fun w a =>
    submodule_eq_lem_226.ge ⟨a.1, matrix_linear_iff_lem_1258.2 fun φ => (i _).2 fun u c => ?_⟩).trans inf_le_right
  · rw [matrix_linear_eq_lem_128]
    exact add_mem (t.1.2.1 _ ((i a).1 a1.2 u c) b mvpoly_poly_eq_lem_1986.1) (t.1.2.1 a a1.1 _ ((i b).1 mvpoly_poly_eq_lem_1986.2 u c))
  · rw [← matrix_iff_lem_134, ← matrix_eq_lem_2154]
    have n := matrix_linear_mem_of_submodule_lem_232 h.2.2 _ (h.2.2 u c)
    obtain ⟨a1, w, rfl : ad D.L ℝ y *ᵥ w = _⟩ := a
    have z : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u) *ᵥ y = 0 := by
      rw [matrix_eq_lem_1910, mulVec_add, matrix_linear_eq_lem_10982 h.1 (x := ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u) ⟨_, rfl⟩, add_neg_cancel, neg_zero]
    have j := matrix_linear_eq_lem_128 (L := D.L) (matrix_linear_prop_of_prime_lem_26 u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u) y w
    rw [z, sum_eq_zero_lem_176, zero_mulVec, zero_add] at j
    have k := p ⟨matrix_linear_iff_lem_510 h.2.1 _ (add_mem (submodule_iff_lem_144 c) n) _ (matrix_linear_iff_lem_238.2 l a1), _, j.symm⟩
    rw [Lie.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec] at k
    exact matrix_linear_iff_lem_1258.1 ((add_mem_cancel_right (matrix_linear_iff_lem_510 t.1.2.1 _ (p ⟨n, _, rfl⟩) _ a1)).1 k) φ
theorem matrix_linear_le_lem_810 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (h : D.ArtinGaloisNs1668 U y) (t : D.CoreArithmeticNs236 V y) (l : V ≤ U) (m : D.finrankDef_12 U y ≤ D.finrankDef_12 V y) (h' : D.ArtinGaloisNs1668 U x)
    (t' : D.CoreArithmeticNs236 W x) (l' : W ≤ U) : W ≤ V := by
  have ir := matrix_linear_mem_of_submodule_lem_100 (L := D.L) (U := U) (V := V) (W := matrixLinearDef_666 V) fun u a v b =>
    submodule_iff_lem_144 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (matrix_linear_le_lem_1784 h t l m b) u) a)
  have n : D.ArtinGaloisNs1668 V x := ⟨h'.1, t.1.2.1, fun v b => by
    obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D U x h').2.2.1
    have := matrix_linear_iff_lem_1038.1 a2 _ (submodule_iff_lem_144 (l b))
    rw [matrix_eq_lem_1910, neg_eq_zero, matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (submodule_iff_lem_144 b)⟩
  exact t'.2 V t.1.2.1 ((inf_le_inf_right _ (matrix_linear_iff_lem_238.2 l')).trans (finrank_submodule_le_lem_18 h' n l ((finrank_le_lem_46 h h'.1).trans (m.trans (finrank_le_lem_46 n h.1)))))
theorem polynomial_rings_eq_lem_3604 {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ} (g : γ ∈ Γ) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : abelian_heights_le_lem_94 Γ (arithmeticAction γ '' S) = abelian_heights_le_lem_94 Γ S := Subset.antisymm
  (by rintro _ ⟨δ, a, _, ⟨z, b, rfl⟩, rfl⟩; exact ⟨δ * γ, mul_mem a g, z, b, (WittSubspaceNs26.core_arithmetic_eq_lem_24950 _ _ _).symm⟩)
  (by rintro _ ⟨δ, a, z, b, rfl⟩; exact ⟨δ * γ⁻¹, mul_mem a (inv_mem g), _, ⟨z, b, rfl⟩, by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩)
theorem mvpoly_poly_abs_ne_zero_lem_6 {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ} (g : γ ∈ Γ) {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (h : x ∈ abelian_heights_le_lem_94 Γ S) : arithmeticAction γ x ∈ abelian_heights_le_lem_94 Γ S :=
  let ⟨δ, a, z, b, e⟩ := h; ⟨γ * δ, mul_mem g a, z, b, by rw [WittSubspaceNs26.core_arithmetic_eq_lem_24950, e]⟩
theorem norm_le_of_abs_lem (lv : F.CanonicalHeights) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (h : D.ArtinGaloisNs1668 U y) (a : x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)) : ∃ V, D.ArtinGaloisNs1668 V x ∧
    abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef V x) = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y) ∧ (D.CoreArithmeticNs236 U y → D.CoreArithmeticNs236 V x) ∧ ∀ N, D.SchemesCurvesNs30 U N → D.SchemesCurvesNs30 V N := by
  obtain ⟨γ, g, z, b, rfl⟩ := a
  have artinGaloisDef_260 := (((lv D 3).1 γ).1 g).1
  obtain ⟨c1, c2, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 artinGaloisDef_260 (matrix_linear_le_lem_94 h b)
  refine ⟨_, c1, by rw [← c2, polynomial_rings_eq_lem_3604 g, WittSubspaceNs26.closed_eq_lem_28 b.2], fun t => ?_, fun N => WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260⟩
  have := (complex_analytic_eq_lem_634 D D _ U z ((lv D 3).2 γ artinGaloisDef_260) (matrix_linear_le_lem_94 h b)).2.2.2.2 (((val_fld_3346 D U y).2 t).1 z b)
  rwa [WittSubspaceNs26.matrix_linear_eq_lem_8040] at this
theorem matrix_linear_eq_lem_9106 {t} (h : D.ArtinGaloisNs1668 U y) (a : D.ConvexMeasureNs1540 V y) (l : U ≤ V) (m : D.finrankDef_12 V y ≤ D.finrankDef_12 U y) (p : MatrixLinearNs946 D U t y) : D.CombinatoricsGraphNs366 y := by
  refine (matrix_linear_iff_lem_880 h.1).2 (eq_bot_iff.2 fun w b => neg_eq_zero.1 ?_)
  have c := (ArtinGaloisNs1886.matrix_linear_iff_lem_232 h.1).2 (p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _))
  have : ad D.L ℝ y *ᵥ w = 0 := matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (U := U ⊓ D.submoduleDef_14 y) (fun z e => p.2 z e.1 (matrix_linear_iff_lem_1120.1 c z e.2)) w
    (submodule_eq_lem_226.ge ⟨finrank_submodule_le_lem_18 (abelian_heights_eq_lem_404 a) h l m ⟨matrix_linear_iff_lem_238.2 (sInf_le a.2) b.1, b.2⟩, b.1⟩)
  rw [← matrix_linear_eq_lem_10982 h.1 b.2, this, mulVec_zero]

theorem finrank_exists_lem_4 (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (m0 : MatrixLinearNs14) (pt : IsNormExistsPred54) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_le_lem_2088 : PolynomialRingsNs1402) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (C : D.LinearRecurrenceNs6) (X : ℕ) :
    ∃ c : ℕ, ∀ y₀ k, C.ArtinGaloisNs846 k y₀ → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ U, D.CoreArithmeticNs236 U (arithmeticAction γ y₀) → D.SchemesCurvesNs30 U X → ∃ y₁ ∈ D.submoduleAbsDef U (arithmeticAction γ y₀), ∃ t k₁,
      MatrixLinearNs946 D U t y₁ ∧ C.ArtinGaloisNs846 k₁ y₁ ∧ finrank ℚ k₁ ≤ finrank ℚ k * c := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose A artin_galois_le_lem_820 using fun P => artin_galois_le_lem_820 D P c c0
  choose κ matrix_linear_le_lem_2088 using fun P P' => matrix_linear_le_lem_2088 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := ArtinGaloisNs1886.abs_le_lem_2110 D t
  refine ⟨PP.sup fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P', fun y₀ k hk => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk.1
  replace hk := (matrix_linear_lt_lem_352 D _ k y₀ hk).1 γ hγ
  refine ⟨γ, hγ, fun U convexMeasureDef_126 de => ?_⟩
  generalize arithmeticAction γ y₀ = y at *
  obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := artin_galois_le_lem_820 P U y X hr convexMeasureDef_126.1 de
  obtain ⟨y₁, w, core_arithmetic_eq_lem_13896⟩ := t1 D t U y X v pt convexMeasureDef_126.1 ⟨de.1, coreArithmeticDef_584⟩
  choose Q IsZmodLePred10 hQ using fun P' => matrix_linear_le_lem_2088 P P' y U X (B * ⌈A P * X ^ 2⌉₊ ^ 2) hr convexMeasureDef_126 de
  have tr := hB v ⌈A P * X ^ 2⌉₊ fun p q => by exact_mod_cast (core_arithmetic_eq_lem_15176 p q).trans (Nat.le_ceil _)
  obtain ⟨k₁, i₁, d₁⟩ := (matrix_linear_lt_lem_352 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (matrix_linear_lt_lem_352 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := t2 D _ σ y u U _ y₁ mk convexMeasureDef_126 w core_arithmetic_eq_lem_13896
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (polynomial_rings_le_lem_1128 ▸ tr) r'⟩, _,
      ((m0 D (matrixLinearDef_1564 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  exact ⟨y₁, w, _, k₁, core_arithmetic_eq_lem_13896, i₁, d₁.trans (Nat.mul_le_mul_left _ ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun P' _ => IsZmodLePred10 P')).trans (Finset.le_sup 
      (f := fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P') hP)))⟩
theorem polynomial_rings_le_lem_388 {a b d e : ℕ} (d0 : 0 < d) (c : ℕ) : (a * d ^ e + b) ^ c ≤ (a + b) ^ c * d ^ (e * c) := by
  rw [pow_mul, ← mul_pow, add_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos d0 e)) _) c

def IsAbsEqPred46 (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) : Prop := ∀ V, MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 ((S.C D).θ 3)) V → {Q | CombinatoricsGraphNs978 D.PolynomialRingsNs272 V Q}.Finite
theorem matrix_linear_prop_lem_1054 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs2372.F.MatrixLinearNs1854) (a0 : AbsStruct48) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856)
    (val_fld_3346 : F.PolynomialRingsNs1912) (val_fld_5530 : F.ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (t0 : F.IsAbsIffPred14) (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (al : ArtinGaloisStruct436)
    (IsNormAbsLtPred : IsAbsExistsPred366) (sc : InjStruct50) (polynomial_rings_lt_lem_158 : G.IsComplexAnalyticExistsPred82) (ge : G.IsMvpolyPolyIdealExistsPred162) (m0 : MatrixLinearNs14) (pt : IsNormExistsPred54) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_le_lem_2088 : PolynomialRingsNs1402) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (matrix_linear_eq_lem_12402 : PolynomialRingsNs16)
    (matrix_linear_prop_lem_1706 : MatrixLinearNs2380) (S : WittSubspaceNs1120) (artinGaloisDef_132 : IsFinrankExistsPred8 S D) : IsAbsEqPred46 S D := fun V v => by
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨s1, s2⟩ := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  replace al := al D 3 _ _ _ three_pos dvd_rfl B
  obtain ⟨𝒰, f, ge⟩ := ge D 3 _ _ _ three_pos dvd_rfl B V v
  have f' := f.biUnion (t := fun U => {W | ∃ y, D.ArtinGaloisNs1668 U y ∧ W ≤ U ∧ D.CoreArithmeticNs236 W y ∧ D.finrankDef_12 U y ≤ D.finrankDef_12 W y}) fun U _ =>
    Set.Subsingleton.finite fun W ⟨x, a1, a2, a3, polynomial_rings_le_lem_1128⟩ W' ⟨y, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ =>
      (matrix_linear_le_lem_810 core_arithmetic_le_lem_6338 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 a1 a3 a2).antisymm (matrix_linear_le_lem_810 core_arithmetic_le_lem_6338 a1 a3 a2 polynomial_rings_le_lem_1128 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406)
  choose! X hX using fun (W : MatrixLinearNs1520 D.n) (h : ∃ y, D.ArtinGaloisNs1668 W y) => (core_arithmetic_le_lem_6338 D W _ h.choose_spec).1
  choose c pd using finrank_exists_lem_4 re artin_galois_le_lem_820 m0 pt t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 (S.C D)
  obtain ⟨M, hM⟩ := (f'.image fun W => X W + c (X W)).bddAbove
  obtain ⟨e, fl⟩ := ArtinGaloisNs1886.polynomialRingsDef_528 (κ := Fin ((S.C D).r 3)) hζ
  obtain ⟨c₁, artinGaloisDef_132⟩ := artinGaloisDef_132
  obtain ⟨c₂, matrix_linear_prop_lem_1706⟩ := matrix_linear_prop_lem_1706 D
  refine a0 _ _ _ _ _ _ _ _ _ B.model (sc S D) (IsNormAbsLtPred D _ _ _ B) V v.1
    ⟨((e * M + 2) ^ c₁ + (M + 2)) ^ c₂, 1 * c₁ * c₂, fun Q q d x hx g => ?_⟩
  obtain ⟨U₂, y₂, h_step_hyp_26432, e₂⟩ := (s1 Q).1 q.1.1
  have ws : G.CoreArithmeticNs3754 D 3 Q := ⟨U₂, y₂, abelian_heights_eq_lem_404 h_step_hyp_26432, e₂⟩
  obtain ⟨U, u, y, n, i⟩ := ge Q (abs_exists_lem_112 n1 (tensorKronecker _ _ _ _ _ B.model).1 (polynomial_rings_lt_lem_158 D 3 _ _ _ three_pos dvd_rfl B).1 ⟨⟨ws, q.1.2⟩, by
    rintro _ ⟨⟨U, y, n, rfl⟩, t⟩ l
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := closure_nonempty_iff.1 ⟨_, (abs_subset_lem D).2.2 U₂ y₂ h_step_hyp_26432⟩
    obtain ⟨W, n', e', -⟩ := norm_le_of_abs_lem lv val_fld_3346 complex_analytic_eq_lem_634 n (l (e₂.ge (WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ matrix_linear_mem_lem_1776)))
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (val_fld_5530 D W z).2 n'
    rw [((abs_subset_lem D).2.1 z matrix_linear_mem_lem_1776.1).1 matrix_linear_ne_zero_lem_38] at linear_recurrence_eq_lem_500
    exact q.2 ⟨(s1 _).2 ⟨_, z, linear_recurrence_eq_lem_486, by rw [← e', ((val_fld_3436 D W z n').2.1 _ (abelian_heights_eq_lem_404 linear_recurrence_eq_lem_486) fun w a =>
                           ⟨a.1, matrix_linear_iff_lem_238.2 le_sup_left a.2⟩).2   (by omega)]⟩, t⟩ l⟩)
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := (val_fld_3346 D U y).1 n
  have coreArithmeticDef_482 : Q = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef W y) := complexAnalyticDef_128 ▸ i.1.2.antisymm (i.2 ⟨ws, subset_rfl⟩)
  have hm : X W + c (X W) ≤ M := hM ⟨W, mem_biUnion u ⟨y, n, abelianHeightsDef_260, complexAnalyticDef_38, ((val_fld_3436 D U y n).2.1 W complexAnalyticDef_38.1 complexAnalyticDef_128.ge).1⟩, rfl⟩
  obtain ⟨d0, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, IsHasSumEqPred⟩ := fl d _ g
  obtain ⟨γ, hγ, pd⟩ := pd (X W) x k ⟨(CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 v.1).1 (q.1.2 hx), linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩
  obtain ⟨W', n', e', convexMeasureDef_126, de⟩ := norm_le_of_abs_lem lv val_fld_3346 complex_analytic_eq_lem_634 complexAnalyticDef_38.1 (mvpoly_poly_abs_ne_zero_lem_6 hγ (coreArithmeticDef_482.le hx))
  replace convexMeasureDef_126 := convexMeasureDef_126 complexAnalyticDef_38
  replace de := de _ (hX W ⟨y, complexAnalyticDef_38.1⟩)
  obtain ⟨y₁, a1, t, k₁, a2, a3, polynomial_rings_le_lem_1128⟩ := pd W' convexMeasureDef_126 de
  generalize arithmeticAction γ x = x' at *
  rw [← coreArithmeticDef_482] at e'
  obtain ⟨δ, hδ, artin_galois_le_lem_2234⟩ := (matrix_linear_le_lem_842 D U₂ y₂ (abelian_heights_eq_lem_404 h_step_hyp_26432)).2 3 W' x' n' ((WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _).trans (e'.trans e₂).le)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (((lv D 3).1 δ).1 hδ).1 (abelian_heights_eq_lem_404 h_step_hyp_26432)
  rw [polynomial_rings_eq_lem_4406] at artin_galois_le_lem_2234
  have le := ((val_fld_3346 D W' x').2 convexMeasureDef_126).2.2 _ _ mvpoly_poly_eq_lem_1986 artin_galois_le_lem_2234
  have h_mem_hyp_2354 := fun z (a : z ∈ D.submoduleAbsDef W' x') => ((val_fld_5530 D _ _).1 ⟨mvpoly_poly_eq_lem_1986.1, mvpoly_poly_eq_lem_1986.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 h_step_hyp_26432.2.2⟩).1 z (artin_galois_le_lem_2234 a)
  have m₃ := fun z (a : z ∈ D.submoduleAbsDef W' x') => (((val_fld_3436 D _ _ mvpoly_poly_eq_lem_1986).1 z (artin_galois_le_lem_2234 a)).2.trans polynomial_rings_eq_lem_3516).trans (al _ _ (abelian_heights_eq_lem_404 h_step_hyp_26432)).2.symm
  rw [← e₂] at m₃
  obtain ⟨N₁, c1, c2⟩ := artinGaloisDef_132 y₁ k₁ a3 (matrix_linear_eq_lem_9106 (matrix_linear_le_lem_94 n' a1) (h_mem_hyp_2354 _ a1) le (by
    rw [m₃ _ a1, ((val_fld_3436 D _ _ n').1 _ a1).2, ← (al _ _ n').2, e']) a2)
  obtain ⟨p, p1, -, p2⟩ := gen p2 core_arithmetic_ne_zero_lem_70 B.model (sc S D) artin_galois_exists_lem_488 q.1.1
  obtain ⟨β, hβ, p₀, core_arithmetic_ne_zero_lem_70, rfl⟩ := e'.ge p1
  have e₀ : D.matrixLinearDef_428 p₀ = Q := ((s2 p₀ core_arithmetic_ne_zero_lem_70.1).1.2 ⟨q.1.1, e'.le (WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ core_arithmetic_ne_zero_lem_70)⟩).antisymm (p2.ge.trans
    ((s2 _ ((CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 v.1).1 (q.1.2 p1))).1.2 ⟨(s2 p₀ core_arithmetic_ne_zero_lem_70.1).1.1.1, mvpoly_poly_abs_ne_zero_lem_6 hβ (s2 p₀ core_arithmetic_ne_zero_lem_70.1).1.1.2⟩))
  obtain ⟨N, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_prop_lem_1706 W' p₀ y₁ _ N₁ (matrix_linear_le_lem_94 n' core_arithmetic_ne_zero_lem_70) ((((val_fld_3346 D W' x').2 convexMeasureDef_126).1 p₀ core_arithmetic_ne_zero_lem_70).2 _ (matrix_linear_eq_lem_13516 core_arithmetic_ne_zero_lem_70.1).2.1
    ((inf_le_inf_right _ (matrix_linear_iff_lem_238.2 le)).trans (finrank_submodule_le_lem_18 (abelian_heights_eq_lem_404 (h_mem_hyp_2354 _ core_arithmetic_ne_zero_lem_70)) (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 core_arithmetic_ne_zero_lem_70.1)) (sInf_le (h_mem_hyp_2354 _ core_arithmetic_ne_zero_lem_70).2)
      (by rw [m₃ _ core_arithmetic_ne_zero_lem_70, ← e₀]; exact (s2 p₀ core_arithmetic_ne_zero_lem_70.1).2.1.le)))) ((WittSubspaceNs26.closed_eq_lem_28 core_arithmetic_ne_zero_lem_70.2).ge a1) de c1
  refine ⟨N, combinatoricsGraphDef_634.trans (le_trans (Nat.pow_le_pow_left ?_ _) (polynomial_rings_le_lem_388 d0 c₂)),
    e₀ ▸ ((s2 p₀ core_arithmetic_ne_zero_lem_70.1).2.2 N).2 (((matrix_linear_eq_lem_12402 D).2 p₀ core_arithmetic_ne_zero_lem_70.1).2 N matrix_linear_eq_lem_12938).2⟩
  have : N₁ ≤ (e * M + 2) ^ c₁ * d ^ (1 * c₁) := c2.trans (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (polynomial_rings_le_lem_1128.trans
    ((Nat.mul_le_mul IsHasSumEqPred (show _ ≤ M by omega)).trans_eq (by ring))) 2) _) (polynomial_rings_le_lem_388 d0 c₁))
  omega

open AbelianHeightsNs16 in
theorem core_arithmetic_eq_of_matrix_lem_476 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (artin_galois_le_lem_2710 : MatrixLinearNs2372.F.AbsStruct64) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (lv : F.CanonicalHeights) (matrixDef_896 : MvpolyPolyCoeffStruct26) (primeDef_258 : IsMatrixLinearLtPred70) (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14)
    (fr : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (sp : AbelianHeightsNs16.IsPolynomialRingsExistsPred454) (linear_recurrence_exists_of_matrix_lem_4 : IsLogNeZeroPred6) (S : WittSubspaceNs1120) (h : ∀ D, IsAbsEqPred46 S D) : IsCardExistsPred64 := by
  suffices k : ∀ (D : PolynomialRingsNs280) Γ, SchemesCurvesGaloisNs D.L D.y₀ Γ → ∀ V, Subvariety D.L D.y₀ Γ V → {Q | CombinatoricsGraphNs978 (WittSubspaceNs904 D.L D.y₀ Γ) V Q}.Finite ∧
      ∀ T, WittSubspaceNs904 D.L D.y₀ Γ T → T ⊆ V → ∃ Q, CombinatoricsGraphNs978 (WittSubspaceNs904 D.L D.y₀ Γ) V Q ∧ T ⊆ Q from
    fun n L J Γ m ar => ⟨linear_recurrence_exists_of_matrix_lem_4 n L J Γ m ar, k ⟨n, L, J, m⟩ Γ ar⟩
  intro D Γ ar V v
  obtain ⟨Λ, g1, core_arithmetic_le_lem_1308, le, core_arithmetic_eq_lem_11026, nm, c, c', n0, n', -, sp, e⟩ := matrix_linear_eq_lem_7804 (D := D) n1 tensorKronecker p2 lv matrixDef_896 primeDef_258 ho mvpolyPolyIdealDef_138 fr sp
    ((S.C D).base 3 three_pos dvd_rfl).1 ar
  have s : ∀ Q, WittSubspaceNs904 D.L D.y₀ Λ Q → MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Λ) Q := by
    rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_exists_lem_634 (D := D) ⟨b.1, a, b.2⟩
    exact (congrArg (fun W => MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Λ) (abelian_heights_le_lem_94 Λ W)) linear_recurrence_eq_lem_500).mpr (sp U x linear_recurrence_eq_lem_486)
  have s2 : ∀ Q, WittSubspaceNs904 D.L D.y₀ Γ Q ↔ ∃ T, WittSubspaceNs904 D.L D.y₀ Λ T ∧ Q = MatrixLinearNs2372.F.IsAbsExistsPred10 (fun γ : Γ => arithmeticAction γ.1) ⊤ T := fun Q => by
    simpa only [matrix_linear_le_lem_1054 (D := D)] using complex_analytic_prop_lem_118 (D := D) le Q
  have polynomial_rings_not_lem_24 := (artin_galois_le_lem_2710 _ _ (fun γ : Γ => arithmeticAction γ.1) ⊤ D.X (matrixMatrixDef_114 D Λ) (matrixMatrixDef_114 D Γ) _ (fun Q => ∃ T, _ ∧ Q = _) n' c'.act c'.polynomial_rings_eq_lem_4466 c'.cl
    (fun T t γ g => CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_prop_lem_1472 c'.act c'.polynomial_rings_eq_lem_4466 g t) (fun _ => Iff.rfl)
    ⟨fun _ t => t, fun W w => ⟨W, ⟨w, subset_rfl⟩, fun _ t => t.2⟩⟩).1
  refine ⟨abs_eq_lem_1476 n1 n' c' s s2 (abs_finite_lem_2 n1 n' c s
    (fun Q => by simpa only [matrix_linear_le_lem_1054 (D := D)] using complex_analytic_prop_lem_118 (D := D) core_arithmetic_eq_lem_11026 Q) n0 ?_ (h D)) (e ▸ v.1), fun T => matrix_linear_exists_lem_796 n1 polynomial_rings_not_lem_24 fun Q q => ?_⟩
  · rintro _ ⟨U, a, b, rfl⟩ γ
    obtain ⟨U', a', e⟩ := matrix_linear_exists_lem_714 (D := D) lv (core_arithmetic_le_lem_1308 γ.2) a
    exact ⟨U', a', e ▸ b.image _, (matrix_linear_eq_lem_14052 nm (core_arithmetic_le_lem_1308 γ.2) _).trans (congrArg _ e)⟩
  · obtain ⟨T, t, rfl⟩ := (s2 Q).1 q
    exact c'.core_arithmetic_prop_lem_12 (s T t)
end PureShimura.LinearRecurrenceNs164
