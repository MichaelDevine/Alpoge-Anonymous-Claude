import Proofs.Scheme.SchemeNumberFieldMvpoly7
import Proofs.Scheme.SchemeNumberFieldMvpolyNonempty

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem AuxNs6453.aux_nonempty_lem_90 {K : intermediateFieldDef_13} {A B : SchemeStruct7 K} (h : AuxNs6453 A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    aux_eq_lem_5402 (S := Set.univ) (Set.image_univ ▸ of_scheme_ring_hom_lem_5
      (algebraMap K aux_sym_7787) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg AuxNs3789.aux_sym_4280 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem aux_lem_12552 : numberFieldDef_27 := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.aux_nonempty_lem_90.map (· ≪≫ ψ)⟩

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open NumberField MvPolynomial TensorProduct

theorem AuxNs5432.aux_sym_254 {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {ι F Ω : Type} [Field F] [Field Ω]
    {c : AuxNs6103 A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : AuxNs5432 c O π (ψ.comp i) T) :
    AuxNs5432 c O π i (T.comap ψ) := by
  let c' : AuxNs1505 A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, AuxNs48 (T.comap ψ) x 1 ↔ AuxNs48 T (fun k => ψ (x k)) 1 := by
    simp [AuxNs48]
  have co : ∀ {P : AuxNs3789 A i} {x}, c.AuxNs2941 P.schemeRingHomDef x →
      c.AuxNs2941 (AuxNs3789.ringHomDef_94 A ψ rfl P).schemeRingHomDef fun k => ψ (x k) :=
        fun h => AuxNs1505.AuxNs3792.map c' ψ h
  refine ⟨fun P Q x y hx hy aux_sym_5889 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx aux_sym_5889 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 aux_sym_5889) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.aux_lem_29750 (P - Q).schemeRingHomDef
    obtain ⟨a, rfl⟩ :=
      (AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 c' (co hz)).1
      (map_sub (AuxNs3789.ringHomDef_94 A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 c' hz).2 ⟨_, rfl⟩,
      one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 aux_sym_5889)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem aux_lem_5480 : numberFieldLocalRingRingHomDef := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K aux_sym_7787)).toAlgebra
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K aux_sym_7787 := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := alg_hom_complex_nonempty_lem K F
  have hw : w = aux_sym_9762.idealAlgHomNormDef_2 (E.e.comp (algebraMap K aux_sym_7787)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ :=
    local_ring_ring_hom_eq_of_alg_hom_lem ψ ⟨e, fun _ => rfl⟩ (S := aux_decl_438 E.e) hR (Subring.ext fun z =>
    (aux_sym_9762.norm_iff_lem_17 (E.e.comp (algebraMap K aux_sym_7787))).symm.trans (hw ▸ .rfl))
  exact .aux_sym_254 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end AuxNs4304

end
