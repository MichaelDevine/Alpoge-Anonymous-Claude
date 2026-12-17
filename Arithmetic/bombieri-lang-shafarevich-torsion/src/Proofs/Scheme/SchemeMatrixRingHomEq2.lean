import Proofs.NumberField.NumberFieldMatrixFinrank12
import Proofs.Matrix.MatrixRingHomZmod4

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs4574
open Matrix AuxNs4304 CategoryTheory AlgebraicGeometry

theorem aux_sym_288 {K : SchemeGaloisNs.AuxStruct297} {A : SchemeGaloisNs.AuxNs4256 K} {e : SchemeGaloisNs.aux_sym_4014 →+* ℂ} (F : AuxNs4899 A e (SchemeGaloisNs.dim A))
    {U : A.X.left.Opens} {t : Fin (SchemeGaloisNs.dim A) → Γ(A.X.left, U)}
    {u : (Fin (SchemeGaloisNs.dim A) → ℂ) →+ SchemeGaloisNs.aux_sym_3628 A (e.comp (algebraMap K _))} (x : SchemeGaloisNs.RingHomComplexDerivStruct t u) :
    ∃ P, AuxNs146 u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : AuxNs372.RingHomComplexDerivStruct (X := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : AuxNs372.RingHomComplexDerivStruct (X := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) F.parameter F.exp := ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
  obtain ⟨T, h⟩ := matrix_complex_eq_lem_23 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (e := e) a b
  obtain ⟨T', h'⟩ := matrix_complex_eq_lem_23 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (e := e) b a
  exact ⟨_, aux_decl_33 u F.exp h h' ⟨F.fld_501.2, F.kernel, F.fld_501.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem aux_decl_3 {K : SchemeGaloisNs.AuxStruct297} {A : SchemeGaloisNs.AuxNs4256 K} {e : SchemeGaloisNs.aux_sym_4014 →+* ℂ} {g : ℕ} (F : AuxNs4899 A e g)
    (s : SchemeGaloisNs.AuxNs181 K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : AuxNs257 g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).aux_decl_92 =
      SchemeGaloisNs.schemeRingHomDef_27 τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).aux_decl_92) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : AuxNs257 g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      SchemeGaloisNs.aux_sym_3628.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (SchemeGaloisNs.aux_sym_3628.map A (i := algebraMap K SchemeGaloisNs.aux_sym_4014) e rfl) :=
    AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e rfl
  refine (F.fld_491 s n m q).1 (inj (SchemeGaloisNs.aux_sym_3628.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : SchemeGaloisNs.aux_sym_4014 →+* SchemeGaloisNs.aux_sym_4014) = τ.comp e := RingHom.ext h
  show SchemeGaloisNs.schemeRingHomDef_27 e ≫ SchemeGaloisNs.schemeRingHomDef_27 (s.1 : SchemeGaloisNs.aux_sym_4014 →+* SchemeGaloisNs.aux_sym_4014) ≫ P.aux_decl_92 =
    SchemeGaloisNs.schemeRingHomDef_27 τ ≫ SchemeGaloisNs.schemeRingHomDef_27 e ≫ P.aux_decl_92
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end aux_sym_9716.P.AuxNs4574

open aux_sym_9716.P.AuxNs4574 Matrix in
theorem aux_sym_9716.P.aux_lem_19838 (res : aux_sym_9716.AuxNs3175) : aux_sym_9716.auxDef_5186 := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := aux_sym_288 F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ aux_sym_9716.aux_sym_4831 (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine aux_sym_196 e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (aux_sym_352 (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := aux_decl_3 F (aux_sym_9716.aux_sym_7594 (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
