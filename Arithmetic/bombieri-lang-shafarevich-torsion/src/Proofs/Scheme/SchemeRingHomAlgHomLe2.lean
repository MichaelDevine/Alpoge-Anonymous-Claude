import Proofs.Scheme.SchemeMvpolyMatrixEq2
import Proofs.Matrix.MatrixLinearMapRingHomEq4
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Scheme.SchemeMatrixDetIff
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs1038
open CategoryTheory AlgebraicGeometry
open AuxNs1944 (AuxNs4256 AuxStruct297 aux_sym_4014)
open aux_sym_4240.aux_sym_7528 (AuxStruct232 aux_sym_4629)

theorem aux_sym_970 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : AuxNs4256 K) {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : AuxNs372.aux_sym_3628 A i) {U : A.X.left.Opens} (m : ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ U) :
    ⊤ ≤ (AuxNs372.aux_sym_3628.map A ψ h P).aux_decl_92 ⁻¹ᵁ U ∧ ∀ s, AuxNs372.ev (AuxNs372.aux_sym_3628.map A ψ h P).aux_decl_92 U s = ψ (AuxNs372.ev P.aux_decl_92 U s) := by
  rw [AuxNs372.eq_of_ring_hom_lem_208]
  exact AuxNs372.aux_sym_5868.aux_lem_29786 m ψ

theorem aux_decl_209 {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} (P : AuxStruct232 A e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z), aux_sym_4629 A (fun z _ => k z) P = P) :
    ∃ P' : AuxNs372.AuxStruct92 A, AuxNs372.aux_sym_3628.map A e rfl P' = P := by
  obtain ⟨y, hy⟩ := aux_sym_4240.aux_sym_7528.scheme_eq_of_ring_hom_complex_lem_3 e P.aux_decl_92 fun σ k => (AuxNs372.eq_of_ring_hom_lem_208 A _ _ P).symm.trans (congrArg AuxNs372.aux_sym_3628.aux_decl_92 (h σ k))
  have := aux_sym_4240.aux_sym_7528.of_ring_hom_complex_lem_26 e
  have w : y ≫ A.X.hom = AuxNs372.schemeRingHomDef_27 (algebraMap K aux_sym_4014) := aux_sym_158 (algebraMap K aux_sym_4014) e A.X.hom y ((congrArg (· ≫ A.X.hom) hy).trans (Over.w P.hom))
  let P' : AuxNs372.AuxStruct92 A := Additive.ofMul (Over.homMk (U := AuxNs372.spec (algebraMap K aux_sym_4014)) (V := A.X) y w)
  exact ⟨P', AuxNs372.aux_sym_3628.ext ((AuxNs372.eq_of_ring_hom_lem_208 A e rfl P').trans hy)⟩

theorem aux_sym_5830 {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : AuxNs372.ev P U 1 = 1 :=
  (dif_pos h).trans (aux_sym_62 P U h)

theorem aux_sym_2598 {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) {U U' : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : AuxNs372.ev P U s ≠ 0)
    (e : U ⊓ U' = Y.basicOpen s) : ⊤ ≤ P ⁻¹ᵁ U' :=
  (aux_iff_lem_47 P U').2 ((e.ge.trans inf_le_right) ((aux_iff_lem_47 P _).1 (aux_decl_33 P U h s fun z => n ((dif_pos h).trans z))))

end aux_sym_3085.P.AuxNs1038
