import Proofs.Scheme.SchemeNumberFieldMvpoly
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapNonempty2
import Proofs.Scheme.SchemeMvpolyIdeal3

namespace AuxNs4304

open SchemeGaloisNs NumberField MvPolynomial aux_sym_1701 TensorProduct

theorem AuxNs5432.aux_sym_254 {K : AuxStruct297} {A : AuxNs4256 K} {ι F Ω : Type} [Field F] [Field Ω] {c : AuxNs6103 A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : AuxNs5432 c O π (ψ.comp i) T) :
    AuxNs5432 c O π i (T.comap ψ) := by
  let c' : AuxStruct9 A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, AuxNs48 (T.comap ψ) x 1 ↔ AuxNs48 T (fun k => ψ (x k)) 1 := by simp [AuxNs48]
  have co : ∀ {P : aux_sym_3628 A i} {x}, c.AuxNs2941 P.aux_decl_92 x →
      c.AuxNs2941 (aux_sym_3628.map A ψ rfl P).aux_decl_92 fun k => ψ (x k) := fun h => AuxStruct9.aux_sym_6738.map c' ψ h
  refine ⟨fun P Q x y hx hy aux_sym_5889 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx aux_sym_5889 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 aux_sym_5889) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.aux_sym_4273 (P - Q).aux_decl_92
    obtain ⟨a, rfl⟩ := (AuxStruct9.aux_sym_6738.smul c' (co hz)).1 (map_sub (aux_sym_3628.map A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (AuxStruct9.aux_sym_6738.smul c' hz).2 ⟨_, rfl⟩, one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 aux_sym_5889)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem aux_lem_5480 : numberFieldLocalRingRingHomDef := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K aux_sym_4014)).toAlgebra
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := alg_hom_complex_nonempty_lem K F
  have hw : w = AuxNs1944.AuxNs5077.aux_decl_50 (E.e.comp (algebraMap K aux_sym_4014)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ := local_ring_ring_hom_eq_of_alg_hom_lem ψ ⟨e, fun _ => rfl⟩ (S := aux_decl_438 E.e) hR (Subring.ext fun z =>
    (AuxNs1944.AuxNs5077.norm_iff_lem_20 (E.e.comp (algebraMap K aux_sym_4014))).symm.trans (hw ▸ .rfl))
  exact .aux_sym_254 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end AuxNs4304
