import Proofs.NumberField.NumberFieldMatrixDet14
import Proofs.Matrix.MatrixTraceRingHom
import Proofs.NumberField.NumberFieldMatrixRingHom3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly35

namespace AuxNs4304

open SchemeGaloisNs CategoryTheory

variable {K : AuxStruct297} [NumberField K] {A A' : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ} {ι : Type}

section
open Matrix

omit [NumberField K] in
private theorem AuxNs4899.aux_lem_16274 (F : AuxNs4899 A e g) (F' : AuxNs4899 A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : AuxNs257 g => (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

private theorem AuxNs5872.aux_eq_lem_43 {P : Matrix (Fin g) (AuxNs257 g) ℂ} {j : Matrix (AuxNs257 g) (AuxNs257 g) ℝ} (p : AuxNs5872 P j)
    {c : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i => ((1 : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
private theorem AuxNs4899.aux_lem_913 (F : AuxNs4899 A e g) (N : ℕ+) (m : AuxNs257 g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (aux_sym_3628.map A e rfl : AuxStruct92 A →+ _) := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem AuxNs128.aux_lem_19266 (h : AuxNs128) (F : AuxNs4899 A e g) (F' : AuxNs4899 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : AuxNs181 K) (P : AuxStruct92 A) (P' : AuxStruct92 A') z w, IsOfFinAddOrder P → aux_sym_3628.map A e rfl P = F.exp z →
      aux_sym_3628.map A' e rfl P' = F'.exp (T z) → aux_sym_3628.map A e rfl (s • P) = F.exp w → aux_sym_3628.map A' e rfl (s • P') = F'.exp (T w)) :
    AuxNs6453 A A' := by
  obtain ⟨a, ha⟩ := F.aux_lem_16274 F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.aux_lem_16274 F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.fld_501.aux_eq_lem_43 ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_complex_iff_lem F.fld_501 F'.fld_501).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_of_number_field_lem_3 F' linear
  have value : ∀ q, aux_sym_3628.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (aux_sym_3628.map A' e rfl : AuxStruct92 A' →+ _) := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (AuxNs4899.aux_iff_lem_2012 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.fld_491 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.aux_lem_913 N m) (F.map_torsion _) (value _) (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

private theorem eq_of_scheme_lem_459 {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : ev P (f ⁻¹ᵁ U) (f.app U s) = ev (P ≫ f) U s := by
  unfold ev
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : AuxNs6103 Y ι) (f : X ≅ Y)

private instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

private noncomputable def AuxNs6103.aux_sym_254 : AuxNs6103 X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  aux_sym_6992 j := by rw [c.aux_sym_6992, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [eq_of_scheme_lem_459, eq_of_scheme_lem_459, eq_of_scheme_lem_459]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [eq_of_scheme_lem_459]
    exact hp R e (P ≫ f.hom) hP

private theorem AuxNs6103.iff_of_scheme_lem_21 {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) :
    (c.aux_sym_254 f).AuxNs2941 P x ↔ c.AuxNs2941 (P ≫ f.hom.left) x := by
  simp only [AuxNs6103.AuxNs2941, AuxNs6103.aux_sym_254, eq_of_scheme_lem_459]
  rfl

end

omit [NumberField K] in
theorem AuxNs5695.aux_lem_7345 {H : ℕ} {p : K → Prop} (h : AuxNs5695 H p A') (i : AuxNs6453 A A') :
    AuxNs5695 H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : AuxStruct92 A, (φ P).aux_decl_92 = P.aux_decl_92 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.aux_sym_254 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.iff_of_scheme_lem_21, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.iff_of_scheme_lem_21 f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (c.iff_of_scheme_lem_21 f _ y).2 ?_⟩
    have : P.aux_decl_92 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end AuxNs4304
