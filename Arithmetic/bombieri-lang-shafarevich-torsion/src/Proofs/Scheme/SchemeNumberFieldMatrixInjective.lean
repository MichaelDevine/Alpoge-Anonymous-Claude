import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.NumberField.NumberFieldPadicIdeal
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq14

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs Matrix CategoryTheory AlgebraicGeometry NumberField AuxNs3983

namespace AuxNs5974

theorem aux_lem_266 {K R R' : Type} [Field K] [Field R] [Field R'] (A : AuxNs4256 K) {i : K →+* R}
    {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : Function.Injective (aux_sym_3628.map A ψ h) := by
  intro P Q e
  have : Flat (schemeRingHomDef_27 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (schemeRingHomDef_27 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (schemeRingHomDef_27 ψ)
  exact aux_sym_3628.ext ((cancel_epi (schemeRingHomDef_27 ψ)).mp (congrArg aux_sym_3628.aux_decl_92 e))

theorem aux_eq_lem_7905 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    schemeRingHomDef_27 g ≫ schemeRingHomDef_27 f = schemeRingHomDef_27 (g.comp f) := by
  simp [schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end AuxNs5974

theorem aux_sym_5557 : AuxNs5974 := by
  intro K _ A e m c U t u hu k Z X S w hL hS hw γ ⟨E, f⟩ n P hn hP
  obtain ⟨ψ, hψ⟩ := aux_sym_2950.T.complex_eq_of_ring_hom_lem_21 e γ.1
  let σ : SchemeGaloisNs.aux_sym_34 (e '' K) := ⟨ψ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ, γ.2 z hz]⟩
  have pS : E.p ∉ S := fun mem => hw E.p mem E.prime.out (by
    have := (aux_iff_lem_249 E E.p).2 dvd_rfl
    simpa [aux_sym_4569] using this)
  have fix := hS e E.p E.e σ γ.1 pS (fun z => hψ z) f
  have n₀ : n ≠ 0 := by
    rintro rfl
    exact hn ((aux_iff_lem_249 E 0).2 (dvd_zero _))
  obtain ⟨a, ha⟩ : ∃ a, Z.cover a = aux_sym_3628.map A e rfl P := by
    obtain ⟨v, aux_sym_6589⟩ := hu.surj (aux_sym_3628.map A e rfl P)
    obtain ⟨w', rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.aux_sym_5808.aux_lem_29120
    obtain ⟨x, rfl⟩ := R.surjective w'
    exact ⟨x, by rw [Z.aux_sym_7629, ← hR]; exact aux_sym_6589⟩
  obtain ⟨b, hb, hba⟩ := AuxNs3983.aux_iff_lem_123.1 ((hL.periods (n • a)).2 (by
    rw [map_nsmul, ha, ← map_nsmul, hP, map_zero]))
  set y : aux_sym_9092 (Fin (dim A)) := (n : ℚ)⁻¹ • b with hy
  have ry : aux_sym_152 y = a := by
    have nR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    ext i
    · have := congrFun (congrArg Prod.fst hba) i
      simp [aux_sym_152, y] at this ⊢
      rw [this]
      field_simp
    · have := congrFun (congrArg Prod.snd hba) i
      simp [aux_sym_152, y] at this ⊢
      rw [this]
      field_simp
  have ny : n • (y : aux_sym_9092 (Fin (dim A)) ⧸ X.lattice) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n₀), one_smul]
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  have mv := (hL.action σ y y).1 (fix n _ (fun d => hn ((aux_iff_lem_249 E n).2 d)) ny)
  rw [ry] at mv
  refine AuxNs5974.aux_lem_266 A e rfl ?_
  apply aux_sym_3628.ext
  have e₁ : (aux_sym_3628.map A e rfl P).aux_decl_92 = schemeRingHomDef_27 e ≫ P.aux_decl_92 := rfl
  have e₂ : (aux_sym_3628.map A e rfl (γ • P)).aux_decl_92 = schemeRingHomDef_27 e ≫ schemeRingHomDef_27 (γ.1 : aux_sym_4014 →+* aux_sym_4014) ≫ P.aux_decl_92 := rfl
  rw [e₂, ← ha, mv, ha, e₁, ← Category.assoc, ← Category.assoc, AuxNs5974.aux_eq_lem_7905, AuxNs5974.aux_eq_lem_7905]
  congr 2
  exact (RingHom.ext fun z => hψ z).symm

end AuxNs4304.AuxNs98
