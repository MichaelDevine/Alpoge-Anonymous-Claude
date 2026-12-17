import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixRingHomEq5

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs CategoryTheory AlgebraicGeometry MonObj aux_sym_4240.aux_sym_7528

namespace AuxNs1231

variable {K : AuxStruct297} {A : AuxNs4256 K} {R : Type} [CommRing R] {i : K →+* R}

noncomputable def aux_sym_7524 (f : A.X ⟶ A.X) [IsMonHom f] : aux_sym_3628 A i →+ aux_sym_3628 A i where
  toFun P := Additive.ofMul (P.hom ≫ f)
  map_zero' := one_comp f
  map_add' P Q := mul_comp P.hom Q.hom f

theorem aux_lem_20103 (f : A.X ⟶ A.X) [IsMonHom f] :
    AuxNs372.AuxNs6412 (A := aux_sym_3836 A) (B := aux_sym_3836 A) (aux_sym_7524 f : AuxStruct92 A →+ AuxStruct92 A) :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition],
    fun P s h₁ _ => by
      rw [← Category.assoc, h₁]
      rfl⟩

theorem eq_of_ring_hom_alg_hom_lem_41 (f : A.X ⟶ A.X) [IsMonHom f]
    (h : AuxNs372.AuxNs6412 (A := aux_sym_3836 A) (B := aux_sym_3836 A) (aux_sym_7524 f : AuxStruct92 A →+ AuxStruct92 A))
    (e : aux_sym_4014 →+* ℂ) (P : AuxNs372.aux_sym_3628 (aux_sym_3836 A) (e.comp (algebraMap K aux_sym_4014))) :
    (AuxNs372.aux_sym_6736.ext h e rfl rfl P).aux_decl_92 = P.aux_decl_92 ≫ f.left := by
  have hm : AuxNs372.aux_sym_6736.aux_decl_92 h = Limits.pullback.fst _ _ ≫ f.left := AuxNs372.aux_sym_6736.aux_lem_32278
    ((AuxNs372.aux_sym_6736.alg_hom_eq_lem_343 h).trans (by
      rw [Category.assoc, Over.w]
      exact Limits.pullback.condition.symm))
    (fun P => (AuxNs372.aux_sym_6736.ring_hom_eq_lem_92 h P).trans (by rw [AuxNs372.aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6_assoc]; rfl))
  change AuxNs372.aux_sym_6736.aux_decl_349 e rfl P ≫ AuxNs372.aux_sym_6736.aux_decl_92 h = _
  rw [hm, AuxNs372.aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6_assoc]

end AuxNs1231

open AuxNs1231 in
theorem aux_sym_7041 : AuxNs1231 := by
  intro K _ A e m c U t u x k Z X f law
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (dim A)) (Fin (dim A)) ℂ, ∀ z,
      (u (T *ᵥ z)).aux_decl_92 = (u z).aux_decl_92 ≫ f.hom.hom.left := by
    have h := aux_lem_20103 (A := A) f.hom.hom
    obtain ⟨T, hT⟩ := matrix_complex_eq_lem_2 (A := aux_sym_3836 A) (B := aux_sym_3836 A) (e := e) (t := t) (t' := t)
      (u := u) (u' := u) h ⟨x.1, x.2, x.3, x.4⟩ ⟨x.1, x.2, x.3, x.4⟩
    exact ⟨T, fun z =>
      (congrArg AuxNs372.aux_sym_3628.aux_decl_92 (hT z)).symm.trans (eq_of_ring_hom_alg_hom_lem_41 f.hom.hom h e (u z))⟩
  obtain ⟨E, hE⟩ := Z.aux_sym_5808.aux_lem_29120
  set M := Z.linear⁻¹ * T * Z.linear with hM
  let real : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A)) :=
    E.symm.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars ℝ) ∘ₗ E.toLinearMap
  have h_step_20250 (a) : aux_sym_5201 Z.Ω (real a) = M *ᵥ aux_sym_5201 Z.Ω a := by
    simp [real, ← hE]
  have h_step_30233 (a) : (Z.cover (real a)).aux_decl_92 = (Z.cover a).aux_decl_92 ≫ f.hom.hom.left := by
    rw [Z.aux_sym_7629, Z.aux_sym_7629, h_step_20250, mulVec_mulVec, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ Z.det_ne_zero.isUnit, Matrix.one_mul, ← mulVec_mulVec, hT]
  have hcov (a) : Z.cover (real a) = aux_sym_7524 f.hom.hom (Z.cover a) := aux_sym_3628.ext (h_step_30233 a)
  have rat (l) : IsRat (real (aux_sym_5846 l)) := by
    obtain ⟨l', hl'⟩ := Z.kernel (real (k • aux_sym_5846 l)) (by rw [hcov, Z.exponent, map_zero])
    exact ⟨k, l', Z.ne_zero, by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hl']⟩
  obtain ⟨p, hp⟩ := aux_lem_6292 rat
  refine ⟨⟨p, real, fun a => (hp a).symm, ⟨M, fun a => by rw [law.period, h_step_20250]⟩,
    fun a ha => ?_, fun σ a a' ha => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := AuxNs3983.aux_iff_lem_123.1 ((law.periods (aux_sym_152 (p a))).2 (by
      rw [hp, hcov, (law.periods (aux_sym_152 a)).1 (AuxNs3983.aux_iff_lem_123.2 ⟨a, ha, rfl⟩), map_zero]))
    rwa [← AuxNs4764.aux_injective_lem_41 hb']
  · refine (law.action σ _ _).2 ?_
    have hm := (law.action σ a a').1 ha
    unfold AuxNs6204.AuxNs3684 at hm ⊢
    rw [hp, hp, h_step_30233, h_step_30233, hm, Category.assoc]
  · change (Z.cover (real a)).hom = _
    rw [hcov]
    rfl

end AuxNs4304.AuxNs98
