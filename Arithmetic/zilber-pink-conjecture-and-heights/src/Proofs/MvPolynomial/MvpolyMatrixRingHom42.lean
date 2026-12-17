import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq38
import Proofs.Derivation.DerivationMvpolyPolyIff3

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.C.AuxNs5027
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P aux_sym_4729.K aux_sym_4729.AuxNs924 aux_sym_4729.K.P
open aux_sym_4702 (aux_sym_6157 AuxNs895 aux_sym_4014)
open AuxNs6498 (AuxNs38 aux_decl_38)
open M (aux_sym_6799 aux_sym_67 complexDef_498 aux_sym_5458 AuxStruct27 auxDef_4192 complexDef_352)
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {R R' : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem aux_lem_8788 (h : aux_sym_67 m R) (l : R ≤ R') : aux_sym_67 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, aux_lem_13039 h.2.2.2.2.2 l⟩
theorem aux_lem_11723 {f : T.R} (h : aux_sym_5458 m R f) (l : R ≤ R') : aux_sym_5458 m R' f := h.imp fun _ p => ⟨aux_sym_2248 p.1 l, p.2⟩
theorem aux_decl_187 (h : AuxStruct27 ξ) : ∃ ε, aux_sym_11009 ξ ε := by
  have v : ∀ f : T.F, f ∈ subringSubgroupDef_2 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.aux_sym_1453 (T.φ f)).1 ⟨f, rfl⟩
    by_cases z : q = 0
    · rw [z, map_zero, div_zero, _root_.map_eq_zero] at e
      exact e ▸ zero_mem _
    have z' : T.ev ξ q ≠ 0 := fun e => z (h (e.trans (map_zero _).symm))
    exact ⟨T.ev ξ p / T.ev ξ q, j, p, aux_mem_lem_1802 p, q, aux_mem_lem_1802 q, dp, dq, z', by
      rw [e]; exact div_mul_cancel₀ _ fun e => z (aux_injective_lem_259 (e.trans (map_zero _).symm)), div_mul_cancel₀ _ z'⟩
  exact ⟨(ringHomSubgroupComplexDef_5 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ v), h, fun f => aux_sym_7126 ⟨f, v f⟩⟩
theorem aux_sym_7136 (h : aux_sym_11009 ξ ε) {f : T.F} {u Φ : T.R} {e : ℕ} (q : T.φ f * T.ι u ^ e = T.ι Φ) : ε f * T.ev ξ u ^ e = T.ev ξ Φ := by
  obtain ⟨j, p, -, r, -, -, -, z, e1, e2⟩ := h.2 f
  have : Φ * r = p * u ^ e := aux_injective_lem_259 (by rw [map_mul, map_mul, map_pow, ← q, ← e1]; ring)
  have := congrArg (T.ev ξ) this
  rw [map_mul, map_mul, map_pow, ← e2] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem complex_lem_70 (h : aux_sym_67 m R) {f : T.R} (p : aux_sym_5458 m R f) (x : T.X) : aux_sym_9152 ℂ (A 1 R) (aux_sym_6799 m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := p
  refine aux_lem_21178 h.1 h.2.1 (P := MvPolynomial.map (algebraMap aux_sym_4014 ℂ) P) (Q := C ((1 : ℤ) : ℂ))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans p.1, fun i => by
      rw [MvPolynomial.coeff_map]; exact aux_sym_2284 _ (p.2 i)⟩ (mvpoly_lem_295 (aux_lem_17504 (by exact_mod_cast aux_sym_105 h.1 (k := 1)) (aux_sym_105 h.1))) (by simp) ?_
  rw [eval_C, Int.cast_one, mul_one, eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval]
  rfl
theorem aux_lem_21590 (h : aux_sym_67 m R) (i : m.κ) : aux_sym_5458 m R (m.z i) := ⟨X i, aux_sym_10128 (aux_sym_105 h.1) i, (aeval_X _ _).symm⟩
variable {D : AuxStruct54} {K : aux_sym_2962.AuxStruct76 D} {μ : aux_sym_601 K} {n N : ℕ} (c : aux_sym_7961.AuxNs165 μ n) {y : aux_sym_3583 D.n ℝ}
theorem aux_lem_5700 (w w' : Fin N → List (Fin n)) (b b' : Fin N → Fin n) (i j) : ((of fun i => c.row (w i) (b i)) * (aux_sym_9261 D.L μ.M)⁻¹ *
    (of fun i => c.row (w' i) (b' i))ᵀ) i j = aux_decl_156 c (w i) (b i) (w' j) (b' j) := by
  rw [Matrix.mul_assoc]; rfl
theorem coeff_eq_of_mvpoly_lem_77 (hy : y ∈ D.X) {S : aux_sym_5046 N μ.M} {S'} (h : AuxNs3395 μ y S S') (Q : MvPolynomial (Fin N) ℤ) (e) :
    μ.val y ((aux_sym_6682 (Int.castRingHom μ.M) S Q).coeff e) = (aux_sym_6682 (Int.castRingHom ℂ) S' Q).coeff e := by
  obtain ⟨η, q⟩ := (μ.hom y hy).1
  obtain ⟨W, rfl, rfl⟩ := lift hy h q
  rw [RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
    RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← mvpoly_eq_of_matrix_ring_hom_lem_2, ← mvpoly_eq_of_matrix_ring_hom_lem_2, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact (q _).symm
end aux_sym_4729.C.AuxNs5027
