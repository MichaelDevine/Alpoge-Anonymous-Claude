module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolynomialRings430Part2
public import Proofs.CombinatoricsGraph.CorollariesPolynomialRingsEqPart2
public import Proofs.PolynomialRings.CorollariesPolyCoeffEqPart2
public import Proofs.ArtinGalois.CorollariesArtinGaloisMem
public import Proofs.MatrixLinear.CorollariesReductionZmodEq1018Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart86

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev ZmodStruct16 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0} × Fin 3

private theorem zmod_ne_zero_lem_92 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply core_arithmetic_eq_lem_15176
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance ZmodStruct16.val_fld_820 (p : ℕ) :
    MulAction SL(2, ℤ) (ZmodStruct16 p) where
  smul g a := (⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1, zmod_ne_zero_lem_92 g a.1.2⟩, a.2)
  one_smul a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 = a.1.1
    simp
  mul_smul g h a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private noncomputable def IsPrimeZmodZmodExistsPred (p : ℕ) (a : ZmodStruct16 p) (τ : ℍ) : ℂ :=
  (abelianHeightsDef_274 a.2 p : ℂ) * absZmodDef_24 a.2 p a.1.1 τ

private theorem zmod_eq_of_prime_lem_26 (p : ℕ) (g : SL(2, ℤ)) (a : ZmodStruct16 p) (τ : ℍ) :
    IsPrimeZmodZmodExistsPred p (g • a) τ =
      (abelianHeightsDef_274 a.2 p : ℂ) * absZmodDef_24 a.2 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1) τ :=
  rfl

private theorem PolynomialRingsNs2194.artin_galois_eq_of_prime_lem_32 {p : ℕ} [Fact p.Prime] {A : ℕ} {f : ℍ → ℂ}
    {φ : ℕ → ℂ} (hφ : ∀ n, φ n ∈ matrixZmodPrimeDef p) (hf : PolynomialRingsNs2194 p A f φ) (B : ℕ) :
    ∃ β : ℕ → matrixZmodPrimeDef p, PolynomialRingsNs2194 p (A + B) f fun n => (β n : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n => ⟨if B ≤ n then φ (n - B) else 0, ?_⟩, hf.shift B⟩
  split_ifs
  · exact hφ _
  · exact zero_mem _

private theorem artin_galois_prop_of_poly_coeff_lem_6 (F : Subfield ℂ) {z : ℂ} {P : Polynomial ℂ}
    (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ F) (hz : P.eval z = 0) : IsIntegral F z := by
  have hl : P ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  refine ⟨q, hqm, ?_⟩
  change q.eval₂ F.subtype z = 0
  rw [← Polynomial.eval_map, hq, hz]

theorem ConvexMeasureNs256.artin_galois_prop_of_matrix_prime_lem_8 (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_le_hyp_14504 : IsAbelianHeightsExistsPred18) (h_eq_hyp_7568 : IsPrimeZmodEqPred4)
    (h_computable_hyp_72 : IsPrimeZmodExistsPred2) (h_step_hyp_9082 : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (h_coeff_eq_hyp_4 : IsAbelianHeightsEqPred250)
    (hF : IsAbelianHeightsExistsPred152) {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hp : 37 ≤ p)
    (hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ ι.fieldRange) (τ : ℍ) (hj : discrMatrixDef τ ∈ ι.fieldRange)
    (hw : ∀ k v, v ≠ 0 → absZmodDef_24 k p v τ ∈ ι.fieldRange) (hL : ConvexMeasureNs256 t N A r b β n m R)
    (i : Fin r) : b i τ ∈ ι.fieldRange := by
  classical
  obtain ⟨T, hTfin, h_step_hyp_27082, f, γ, c, hfc, -, -, hfe, hfi, -⟩ := hL.LinIndepSubmoduleSubmoduleStruct
  have matrix_linear_eq_lem_5150 : ∀ a : T ⊕ ZmodStruct16 p, ∃ β' : ℕ → matrixZmodPrimeDef p,
      PolynomialRingsNs2194 p (A + p) (Sum.elim f (IsPrimeZmodZmodExistsPred p) a) fun k => (β' k : ℂ) := by
    rintro (a | w)
    · exact PolynomialRingsNs2194.artin_galois_eq_of_prime_lem_32 (fun k => (γ a k).2) (hfe a) p
    · obtain ⟨φ, hφ, h_step_hyp_4032⟩ := h_computable_hyp_72 w.2 p w.1.1 w.1.2
      rw [add_comm]
      exact PolynomialRingsNs2194.artin_galois_eq_of_prime_lem_32 hφ h_step_hyp_4032 A
  choose β' hβ' using matrix_linear_eq_lem_5150
  have hinv : ∀ (g : SL(2, ℤ)) a τ', Sum.elim f (IsPrimeZmodZmodExistsPred p) (g • a) (g • τ') =
      Sum.elim f (IsPrimeZmodZmodExistsPred p) a τ' := by
    rintro g (a | w) τ'
    · exact hfi g a τ'
    · change IsPrimeZmodZmodExistsPred p (g • w) (g • τ') = IsPrimeZmodZmodExistsPred p w τ'
      rw [zmod_eq_of_prime_lem_26, h_eq_hyp_7568]
      rfl
  let K := IntermediateField.adjoin ι.fieldRange
    (Set.range fun a : T ⊕ ZmodStruct16 p => Sum.elim f (IsPrimeZmodZmodExistsPred p) a τ)
  have hFE : ι.fieldRange ≤ K.toSubfield := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  have h_le_hyp_5604 : ∀ a, Sum.elim f (IsPrimeZmodZmodExistsPred p) a τ ∈ K.toSubfield := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hint : ∀ a, IsIntegral ι.fieldRange (Sum.elim f (IsPrimeZmodZmodExistsPred p) a τ) := by
    intro a
    obtain ⟨P, h_step_hyp_1450, hPc, hPe⟩ := poly_coeff_eq_zero_of_prime_lem h_step_hyp_22306 (Sum.elim f (IsPrimeZmodZmodExistsPred p)) (A + p)
      (fun a => ⟨fun k => (β' a k : ℂ), fun k => (β' a k).2, hβ' a⟩) hinv ι.fieldRange hcyc τ hj a
    exact artin_galois_prop_of_poly_coeff_lem_6 _ h_step_hyp_1450 hPc hPe
  have : Algebra.IsAlgebraic ι.fieldRange K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨a, rfl⟩; exact hint a)
  have halg : ∀ z ∈ K.toSubfield, ∃ P : Polynomial ℂ, P ≠ 0 ∧ (∀ k, P.coeff k ∈ ι.fieldRange) ∧
      P.eval z = 0 := by
    intro z hz
    have hi : IsIntegral ι.fieldRange (⟨z, hz⟩ : K) :=
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    obtain ⟨q, hqm, hq⟩ := (IntermediateField.isIntegral_iff).1 hi
    refine ⟨q.map ι.fieldRange.subtype, (hqm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (q.coeff k).2
    · rw [Polynomial.eval_map]
      exact hq
  have h_eq_hyp_6258 : b i τ ∈ K.toSubfield := by
    rw [← hfc i]
    exact h_le_hyp_5604 (Sum.inl (c i))
  refine artin_galois_mem_of_poly_coeff_lem ι.fieldRange K.toSubfield hFE halg (b i τ) h_eq_hyp_6258 fun s hs => ?_
  obtain ⟨g, hg⟩ := polynomial_rings_prop_of_prime_lem_24 h_step_hyp_22306 h_le_hyp_14504 (Sum.elim f (IsPrimeZmodZmodExistsPred p)) β' (A + p) hβ'
    hinv (RingEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) K.toSubfield
    (fun x hx => hFE (hcyc x hx)) s (fun x hx => hs x (hcyc x hx)) τ τ h_le_hyp_5604 (hFE hj)
    (hs _ hj).symm
  have h_step_hyp_55456 : ∀ (k : Fin 3) v, v ≠ 0 →
      absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = absZmodDef_24 k p v τ := by
    intro k v core_arithmetic_eq_lem_15176
    have hmem : (abelianHeightsDef_274 k p : ℂ) *
        absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ ∈ ι.fieldRange :=
      mul_mem (natCast_mem _ _) (hw k _ (zmod_ne_zero_lem_92 g core_arithmetic_eq_lem_15176))
    have h3 : (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ =
        (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p v τ :=
      (hs _ hmem).symm.trans (hg (Sum.inr (⟨v, core_arithmetic_eq_lem_15176⟩, k)))
    refine mul_left_cancel₀ ?_ h3
    exact Nat.cast_ne_zero.2
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  obtain ⟨γ', h_coeff_hyp_50, h_step_hyp_17702⟩ := zmod_eq_of_prime_lem_48 h_eq_hyp_7568 h_step_hyp_9082 matrix_eq_zero_lem_168 h_coeff_eq_hyp_4 hF hp τ g h_step_hyp_55456
  have h4 : f (g • c i) τ = b i τ := by
    calc f (g • c i) τ = f (g • c i) (g • g⁻¹ • τ) := by rw [smul_inv_smul]
      _ = f (c i) (g⁻¹ • τ) := hfi g (c i) _
      _ = b i (γ' • τ) := by rw [hfc, h_step_hyp_17702]
      _ = b i τ := hL.level γ' i h_coeff_hyp_50 τ
  have he : (⟨b i τ, h_eq_hyp_6258⟩ : K.toSubfield) =
      ⟨Sum.elim f (IsPrimeZmodZmodExistsPred p) (g • Sum.inl (c i)) τ, h_le_hyp_5604 _⟩ :=
    Subtype.ext h4.symm
  rw [he, hg (Sum.inl (c i))]
  exact congrFun (hfc i) τ

end Corollaries
