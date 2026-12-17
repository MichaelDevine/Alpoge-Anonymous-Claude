import Proofs.Matrix.MatrixSubmoduleLinearMapEq66

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxStruct26
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54

theorem aux_lem_18450 : auxDef_2365 := by
  intro aux_sym_5655 m0 k aux_sym_3262 aux_sym_1390 sp hx pc aux_sym_8744 aux_sym_1338 rc D D' C C' σ α y y' y'' u v h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  obtain ⟨a, a', -, aux_sym_1945, -⟩ := C.wf _ _ _ _ m
  obtain ⟨b, b', -⟩ := C'.wf _ _ _ _ m'
  have ho := fun x => aux_sym_1338 D' (auxDef_13783 C') σ _ _ v x (pc D' D' C' C') m'
  obtain ⟨β, aux_sym_2211, -, li, aux_sym_741, z, r⟩ := aux_sym_216 (T := auxDef_13783 C) (T' := auxDef_13783 C') m0 aux_sym_1390 hx aux_sym_8744 (pc D D' C C') h m m' c c' t fun x p =>
    (ho _ (aux_lem_23446 h.1 ((c' x).1 p y a))).imp fun _ => And.right
  obtain ⟨v', w, -⟩ := (m0 D' (auxDef_13783 C') σ _ _ v m').1
  have d := ((aux_sym_5655 D U y).2 (t y a).1).2.1
  have im : ∀ (γ : aux_sym_9930 D'.n D.n ℚ), ∀ x ∈ D.X, aux_sym_4062 γ *ᵥ x ∈ aux_sym_4713 (U.map γ.mulVecLin) := fun γ x p => by
    rw [aux_lem_7492]; exact ⟨x, (t x p).2.1, rfl⟩
  have c1 : AuxNs339 v (U.map α.mulVecLin) (U.map β.mulVecLin) := aux_lem_5489 w.c (by
    rintro _ ⟨x, p, rfl⟩
    rw [mulVecLin_apply, ← aux_sym_587, mulVec_mulVec, (aux_iff_lem_888 aux_sym_1945 w.c).1 li, ← mulVec_mulVec]
    exact aux_mem_lem_322 (fun z q => Submodule.mem_map_of_mem q) ((aux_iff_lem_713 aux_sym_1945).1 aux_sym_741 _ (aux_iff_lem_1497.2 p)))
  let W := LinearMap.ker (toBilin' (aux_sym_9261 D'.L ℝ) y'')
  have c2 := (aux_sym_3262 D' v v' w).2.1 (D'.aux_sym_5619 (U.map α.mulVecLin)) ((W.restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℝ).compLeft _)) fun x p => by
    have q : aux_sym_8701 D' (aux_sym_4062 α *ᵥ y) x := aux_iff_lem_1689.1 (aux_sym_7515 p) _ (im α y a)
    obtain ⟨x', -, l⟩ := ho x q
    have := rc D' C' σ (aux_sym_4062 α *ᵥ y) _ v x x' m' q l
    rw [((sp D').2 _ b).2.2 _ (aux_eq_lem_1252 h.1 d) _ (im α y a) _ (aux_sym_7515 p), Complex.ofReal_zero, mul_zero, map_zero] at this
    exact ⟨x', (toBilin'_apply' _ _ _).trans (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      Complex.I_ne_zero)), l⟩
  have aux_sym_10146 : aux_sym_4713 (D'.aux_sym_5619 (U.map β.mulVecLin)) ≤ W := aux_lem_31391.2 fun x p => by
    have := (aux_iff_lem_713 w.c).1 c2 _ ((aux_iff_lem_713 w.symm.c).1 (k D' v v' w _ _ c1).2.2.2.1 _ (aux_iff_lem_1497.2 p))
    rwa [w.aux_sym_1850, aux_iff_lem_1497] at this
  have zc : y'' - aux_sym_4062 β *ᵥ y' ∈ aux_sym_4713 (D'.aux_sym_5619 (U.map β.mulVecLin)) := aux_iff_lem_1689.2 fun x p => by
    rw [aux_eq_lem_10312, neg_eq_zero]
    exact aux_sym_10238 (W := ⊥) (by rintro _ ⟨x, p, rfl⟩; exact z x p) x p
  have e : y'' = aux_sym_4062 β *ᵥ y' := sub_eq_zero.1 (((sp D').2 _ b').2.1 _ (by
    have := aux_sym_6513 (L := D'.L) (y'' - aux_sym_4062 β *ᵥ y')
    rwa [aux_sym_6328, sub_mulVec, aux_iff_lem_1689.1 zc _ (im β y' a'), sub_zero] at this) (by
    rw [aux_decl_12, sub_dotProduct, ← toBilin'_apply', aux_sym_10146 zc]
    exact (sub_eq_zero.2 (((sp D').2 _ b).2.2 _ (aux_eq_lem_1252 aux_sym_2211 d) _ (im β y' a') _ zc).symm).ge))
  exact ⟨β, (r e).1, li, e⟩

end aux_sym_6671.aux_sym_2902.AuxStruct26
