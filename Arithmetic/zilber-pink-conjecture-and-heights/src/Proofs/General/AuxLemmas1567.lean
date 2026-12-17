import Proofs.IntermediateField.IntermediateFieldRingHomSubgroupDefs
import Proofs.Complex.ComplexMod14
import Proofs.MvPolynomial.MvpolySubgroupComplex5
import Proofs.IntermediateField.IntermediateFieldMvpolyComplexLe4

set_option autoImplicit false
namespace aux_sym_4729.AuxNs6148.AuxNs2754
open aux_sym_6671

theorem aux_decl_103 (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : B.aux_sym_7322) (n1 : aux_sym_9078.F.aux_sym_10678) (a : AuxNs108) (b : AuxNs896) : complexDef_363 :=
    fun n L J M s m aux_sym_10448 M0 aux_sym_7414 l r θ ζ aux_sym_1403 => by
  have aux_sym_6072 := F.aux_sym_1183.aux_lem_9369 aux_sym_1403 (aux_le_lem_151 s)
  have e : auxDef_147 L J θ M fun ω => aux_sym_10288 (ω + s) := fun Γ u v S => by
    have k : ∀ W, S = aux_sym_1032 Γ W → aux_sym_1032 (aux_sym_5807 L J M) S = S := by
      rintro W rfl
      exact AuxStruct23.of_subgroup_lem_10.2 fun γ h => AuxStruct23.of_subgroup_lem_10.1 (AuxStruct23.aux_lem_19605 (D := ⟨n, L, J, m⟩) le_rfl W) γ (u h)
    obtain ⟨p, q⟩ := (b n L J M s m aux_sym_10448 M0 aux_sym_7414 l r θ ζ aux_sym_1403).2 Γ (Q.aux_sym_4329 (D := ⟨n, L, J, m⟩) lv M0 u v) S
    exact ⟨fun ω c => c.elim fun _ z => Eq.subst (motive := mvpolyComplexOptionDef_6 L J θ _) (k _ z.2.2) (p ω c), fun V W o c => c.1.1.elim fun _ z =>
      Eq.subst (motive := fun Z => AuxNs5 L J Γ W (V ∩ Z)) (k _ z.2.2) (q V W o c)⟩
  exact ⟨a n L J M s m aux_sym_10448 M0 aux_sym_7414 l r θ ζ aux_sym_1403, e, Q.H.aux_sym_1270 (D := ⟨n, L, J, m⟩) lv fr ho aux_sym_4243 aux_sym_1793 n1 aux_sym_10448.1 M0 aux_sym_6072 (a n L J M (aux_sym_10288 s) m
    ⟨aux_sym_10448.1.trans (aux_le_lem_151 s), fun i j k => (aux_sym_10448.2 i j k).trans (by exact_mod_cast aux_le_lem_151 s)⟩ M0 aux_sym_7414 (l.trans (aux_le_lem_151 s)) r θ ζ aux_sym_6072) e⟩
end aux_sym_4729.AuxNs6148.AuxNs2754
