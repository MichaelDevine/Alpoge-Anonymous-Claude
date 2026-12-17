module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.MvPolynomial.MvpolyPolyMatrix127
public import Proofs.Matrix.MatrixRingHomZmodEq8
public import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero13
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomMem3
public import Proofs.Matrix.MatrixSubmoduleZmodEq
public import Proofs.Polynomial.PolyMatrixRingHomEq7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev zmodDef_71 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0} × Fin 3

private theorem zmod_ne_zero_lem_19 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply aux_sym_6589
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, aux_sym_6395, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance zmodDef_71.h_step_6728 (p : ℕ) :
    MulAction SL(2, ℤ) (zmodDef_71 p) where
  smul g a := (⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1, zmod_ne_zero_lem_19 g a.1.2⟩, a.2)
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

private noncomputable def complexDef_531 (p : ℕ) (a : zmodDef_71 p) (τ : ℍ) : ℂ :=
  (aux_sym_3180 a.2 p : ℂ) * zmodComplexDef_17 a.2 p a.1.1 τ

private theorem matrix_zmod_lem_4 (p : ℕ) (g : SL(2, ℤ)) (a : zmodDef_71 p) (τ : ℍ) :
    complexDef_531 p (g • a) τ =
      (aux_sym_3180 a.2 p : ℂ) * zmodComplexDef_17 a.2 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1) τ :=
  rfl

private theorem AuxNs6518.complex_exists_of_prime_lem {p : ℕ} [Fact p.Prime] {A : ℕ} {f : ℍ → ℂ}
    {φ : ℕ → ℂ} (hφ : ∀ n, φ n ∈ aux_sym_540 p) (hf : AuxNs6518 p A f φ) (B : ℕ) :
    ∃ β : ℕ → aux_sym_540 p, AuxNs6518 p (A + B) f fun n => (β n : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n => ⟨if B ≤ n then φ (n - B) else 0, ?_⟩, hf.shift B⟩
  split_ifs
  · exact hφ _
  · exact zero_mem _

private theorem of_poly_subfield_lem (F : Subfield ℂ) {z : ℂ} {P : Polynomial ℂ}
    (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ F) (hz : P.eval z = 0) : IsIntegral F z := by
  have hl : P ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  refine ⟨q, hqm, ?_⟩
  change q.eval₂ F.subtype z = 0
  rw [← Polynomial.eval_map, hq, hz]

theorem AuxNs1031.mem_of_matrix_ring_hom_lem_2 (h_step_19722 : mvpolyPolyRingHomDef) (h_step_52469 : complexDef_59) (h_step_43374 : matrixZmodDef_19)
    (h_step_40647 : zmodComplexDef_3) (h_step_7988 : zmodComplexDef_18) (aux_sym_5952 : complexDef_569) (h_step_3617 : auxDef_3268)
    (hF : weierstrassComplexDef_18) {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hp : 1000 ≤ p)
    (hcyc : ∀ x ∈ aux_sym_540 p, x ∈ ι.fieldRange) (τ : ℍ) (hj : aux_sym_10519 τ ∈ ι.fieldRange)
    (hw : ∀ k v, v ≠ 0 → zmodComplexDef_17 k p v τ ∈ ι.fieldRange) (hL : AuxNs1031 t N A r b β n m R)
    (i : Fin r) : b i τ ∈ ι.fieldRange := by
  classical
  obtain ⟨T, hTfin, h_step_23949, f, γ, c, hfc, -, -, hfe, hfi, -⟩ := hL.aux_lem_31564
  have aux_sym_4200 : ∀ a : T ⊕ zmodDef_71 p, ∃ β' : ℕ → aux_sym_540 p,
      AuxNs6518 p (A + p) (Sum.elim f (complexDef_531 p) a) fun k => (β' k : ℂ) := by
    rintro (a | w)
    · exact AuxNs6518.complex_exists_of_prime_lem (fun k => (γ a k).2) (hfe a) p
    · obtain ⟨φ, hφ, h_step_3547⟩ := h_step_40647 w.2 p w.1.1 w.1.2
      rw [add_comm]
      exact AuxNs6518.complex_exists_of_prime_lem hφ h_step_3547 A
  choose β' hβ' using aux_sym_4200
  have hinv : ∀ (g : SL(2, ℤ)) a τ', Sum.elim f (complexDef_531 p) (g • a) (g • τ') =
      Sum.elim f (complexDef_531 p) a τ' := by
    rintro g (a | w) τ'
    · exact hfi g a τ'
    · change complexDef_531 p (g • w) (g • τ') = complexDef_531 p w τ'
      rw [matrix_zmod_lem_4, h_step_43374]
      rfl
  let K := IntermediateField.adjoin ι.fieldRange
    (Set.range fun a : T ⊕ zmodDef_71 p => Sum.elim f (complexDef_531 p) a τ)
  have hFE : ι.fieldRange ≤ K.toSubfield := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  have h_step_20144 : ∀ a, Sum.elim f (complexDef_531 p) a τ ∈ K.toSubfield := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hint : ∀ a, IsIntegral ι.fieldRange (Sum.elim f (complexDef_531 p) a τ) := by
    intro a
    obtain ⟨P, h_step_1237, hPc, hPe⟩ := poly_complex_eq_zero_of_subfield_lem h_step_19722 (Sum.elim f (complexDef_531 p)) (A + p)
      (fun a => ⟨fun k => (β' a k : ℂ), fun k => (β' a k).2, hβ' a⟩) hinv ι.fieldRange hcyc τ hj a
    exact of_poly_subfield_lem _ h_step_1237 hPc hPe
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
  have h_step_36039 : b i τ ∈ K.toSubfield := by
    rw [← hfc i]
    exact h_step_20144 (Sum.inl (c i))
  refine mem_of_poly_ring_hom_lem_2 ι.fieldRange K.toSubfield hFE halg (b i τ) h_step_36039 fun s hs => ?_
  obtain ⟨g, hg⟩ := eq_of_ring_hom_subfield_lem_2 h_step_19722 h_step_52469 (Sum.elim f (complexDef_531 p)) β' (A + p) hβ'
    hinv (RingEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) K.toSubfield
    (fun x hx => hFE (hcyc x hx)) s (fun x hx => hs x (hcyc x hx)) τ τ h_step_20144 (hFE hj)
    (hs _ hj).symm
  have h_step_49102 : ∀ (k : Fin 3) v, v ≠ 0 →
      zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = zmodComplexDef_17 k p v τ := by
    intro k v aux_sym_6589
    have hmem : (aux_sym_3180 k p : ℂ) *
        zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ ∈ ι.fieldRange :=
      mul_mem (natCast_mem _ _) (hw k _ (zmod_ne_zero_lem_19 g aux_sym_6589))
    have h3 : (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ =
        (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p v τ :=
      (hs _ hmem).symm.trans (hg (Sum.inr (⟨v, aux_sym_6589⟩, k)))
    refine mul_left_cancel₀ ?_ h3
    exact Nat.cast_ne_zero.2
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  obtain ⟨γ', h_step_33313, h_step_15608⟩ := zmod_eq_of_matrix_prime_lem_2 h_step_43374 h_step_7988 aux_sym_5952 h_step_3617 hF hp τ g h_step_49102
  have h4 : f (g • c i) τ = b i τ := by
    calc f (g • c i) τ = f (g • c i) (g • g⁻¹ • τ) := by rw [smul_inv_smul]
      _ = f (c i) (g⁻¹ • τ) := hfi g (c i) _
      _ = b i (γ' • τ) := by rw [hfc, h_step_15608]
      _ = b i τ := hL.level γ' i h_step_33313 τ
  have he : (⟨b i τ, h_step_36039⟩ : K.toSubfield) =
      ⟨Sum.elim f (complexDef_531 p) (g • Sum.inl (c i)) τ, h_step_20144 _⟩ :=
    Subtype.ext h4.symm
  rw [he, hg (Sum.inl (c i))]
  exact congrFun (hfc i) τ

end AuxNs3019
