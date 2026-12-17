import Proofs.NumberField.NumberFieldMatrixFinrank24
import Proofs.Matrix.MatrixZmodComplexEq5
import Proofs.Matrix.MatrixDetLinearMapEq12
import Proofs.Matrix.MatrixSubmoduleAlgHomExists

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.aux_sym_7951
open Matrix AuxNs4304

theorem aux_sym_4782 {K : SchemeGaloisNs.AuxStruct297} {A : SchemeGaloisNs.AuxNs4256 K} {e : SchemeGaloisNs.aux_sym_4014 →+* ℂ} {g : ℕ} (F : AuxNs4899 A e g) :
    ∃ E, AuxNs1974 F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : AuxNs372.RingHomComplexDerivStruct (X := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) F.parameter F.exp := ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
  obtain ⟨H, h1, h2⟩ := aux_sym_2950.T.aux_sym_2536 (B := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) x (AuxNs372.aux_lem_14224 K (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := aux_sym_198 h1 F.fld_501.1 F.fld_501.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem aux_sym_208 {K : SchemeGaloisNs.AuxStruct297} {χ : SchemeGaloisNs.AuxNs181 K →* AuxNs1836} (h : AuxNs947 χ) (s : SchemeGaloisNs.AuxNs181 K) : χ s ∈ aux_sym_6885 := by
  simp only [aux_sym_6885, Subring.mem_iInf]
  exact fun N N' d => aux_sym_6375 s.1 (χ s) (h s) N N' d

theorem aux_decl_130 {K : SchemeGaloisNs.AuxStruct297} [NumberField K] {A : SchemeGaloisNs.AuxNs4256 K} {e : SchemeGaloisNs.aux_sym_4014 →+* ℂ} {g : ℕ}
    (F : AuxNs4899 A e g) {χ : SchemeGaloisNs.AuxNs181 K →* AuxNs1836} (h : AuxNs947 χ) :
    ∃ E, auxDef_65 F.complex E ∧ ∀ s, AuxNs3118 (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := aux_sym_4782 F
  obtain ⟨c1, c2⟩ := aux_lem_27006 K A e g F χ h E 0 hE
  let v : AuxNs1836 →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine aux_decl_264 F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (auxDef_65 F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (eq_of_matrix_lem_185 (R := ℝ) a b)).mpr this

end aux_sym_9716.P.aux_sym_7951

open aux_sym_9716.P.aux_sym_7951 Matrix in
theorem aux_sym_9716.P.aux_sym_5331 (_ : aux_sym_9716.aux_sym_655) : aux_sym_9716.auxDef_4762 := by
  intro K _
  obtain ⟨χ, h⟩ := AuxNs4304.aux_exists_lem_585 K
  refine ⟨fun s => ⟨χ (aux_sym_9716.aux_sym_7594 s), aux_sym_208 h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := aux_decl_130 F h
  refine ⟨E, by rw [hj]; exact aux_sym_273 F.fld_501.1 F.fld_501.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (aux_sym_9716.aux_sym_7594 s))ᵀ * E.map (↑) * F.law (aux_sym_9716.aux_sym_7594 s) = χ (aux_sym_9716.aux_sym_7594 s) • E.map (↑) := c (aux_sym_9716.aux_sym_7594 s)
  rw [← hl] at k
  have z : (aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 E).map aux_sym_9716.aux_sym_6885.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast aux_sym_9716.aux_sym_6885.subtype (E i l)
  apply Matrix.map_injective (f := aux_sym_9716.aux_sym_6885.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
