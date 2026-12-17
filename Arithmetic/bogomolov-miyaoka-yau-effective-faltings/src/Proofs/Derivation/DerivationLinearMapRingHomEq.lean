import Proofs.Derivation.DerivationMatrixDet33
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationLinearMapNs

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def conj (j : F ≃+* F) (a : Derivation ℤ F F) : Derivation ℤ F F :=
  Derivation.mk'
    { toFun := fun f => j (a (j.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by simp only [map_zsmul, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

theorem aux_eq_lem_202 (j : F ≃+* F) (a : Derivation ℤ F F) (f : F) : conj j a f = j (a (j.symm f)) := rfl

def derivationLinearMapRingHomDef_3 (j : AuxNs1877 k F F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun f => j.σ (D (j.σ.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
        simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, j.comm, RingEquiv.apply_symm_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

variable [AuxNs699 k F]

theorem aux_iff_lem_290 (hT : auxDef_5780) (j : AuxNs1877 k F F) (P : aux_sym_9762 k F) (n : ℤ) (f : F) :
    (P.aux_sym_166 j).aux_decl_218 n (j.σ f) ↔ P.aux_decl_218 n f := by
  unfold aux_sym_9762.aux_decl_218
  rw [(hT k F F j P f).1, map_eq_zero_iff _ j.σ.injective]

theorem aux_eq_lem_599 (hT : auxDef_5780) (j : AuxNs1877 k F F) (P : aux_sym_9762 k F) (z f : F) (m : ℕ) :
    (P.aux_sym_166 j).aux_decl_320 (j.σ z) (j.σ f) m = j.σ (P.aux_decl_320 z f m) := by
  induction m with
  | zero => simp only [aux_sym_9762.aux_decl_320, map_mul, map_zpow₀, (hT k F F j P f).1]
  | succ m ih =>
    simp only [aux_sym_9762.aux_decl_320, ih, map_div₀, map_sub, j.comm, (hT k F F j P _).2]

theorem aux_eq_lem_13239 (hT : auxDef_5780) (j : AuxNs1877 k F F) (P : aux_sym_9762 k F) (z f : F) (i : ℤ) :
    (P.aux_sym_166 j).aux_decl_4 (j.σ z) i (j.σ f) = j.τ (P.aux_decl_4 z i f) := by
  unfold aux_sym_9762.aux_decl_4
  rw [(hT k F F j P f).1]
  split_ifs
  · simp
  · rw [aux_eq_lem_599 hT, (hT k F F j P _).2]

end DerivationLinearMapNs

open DerivationLinearMapNs

theorem aux_lem_2628 : auxDef_5266 := by
  intro hC _ hL hS k F _ _ _ _ X j d d' a h_step_12493 ha
  have hT := hC.fld_2163
  have h_step_36498 := hC.fld_1474
  obtain ⟨⟨D, N, hP⟩, h_step_26621⟩ := hL k F X d a ha
  set a' := conj j.σ a with h_step_10003
  have ha' : AuxNs1031 d' a' := fun c => by
    have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
    rw [h_step_10003, aux_eq_lem_202, hs, ha, j.comm, ← h_step_12493, RingEquiv.apply_symm_apply]
  have h_step_17915 : X.D (j.σ X.x) ≠ 0 ∧ ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := by
    have h1 : derivationLinearMapRingHomDef_3 j X.D (j.σ X.x) = 1 := by
      simp [derivationLinearMapRingHomDef_3, X.hD]
    have h2 := hC.fld_949 k F (derivationLinearMapRingHomDef_3 j X.D) X.D (j.σ X.x) h1
    have h3 : ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := fun w => by
      conv_lhs => rw [h2]
      simp [derivationLinearMapRingHomDef_3]
    refine ⟨fun h0 => ?_, h3⟩
    have := congrArg (fun D : Derivation k F F => D X.x) h2
    simp [h0, X.hD] at this
  obtain ⟨hD0, h_step_10580⟩ := h_step_17915
  set D' := D.image (aux_sym_9762.aux_sym_166 j) with h_step_17383
  set z' : aux_sym_9762 k F → F := fun P' => j.σ (P'.aux_sym_166 j.symm).aux_sym_350 with h_step_34876
  have hinj : Set.InjOn (aux_sym_9762.aux_sym_166 j) (D : Set (aux_sym_9762 k F)) :=
    fun P _ Q _ h => (aux_sym_9762.aux_bijective_lem_27 j).1 h
  have hP' : AuxNs1001 a' D' z' N := by
    refine ⟨fun P' h_step_44899 => ?_, fun P' h_step_44899 => ?_⟩
    · obtain ⟨P, h_step_49761, rfl⟩ := Finset.mem_image.mp h_step_44899
      simp only [h_step_34876, aux_sym_9762.aux_eq_lem_8697, h_step_10003, aux_eq_lem_202, RingEquiv.symm_apply_apply]
      refine ⟨?_, (aux_iff_lem_290 hT j P _ _).2 (hP.1 P h_step_49761).2⟩
      rw [(hT k F F j P _).1]
      exact (hP.1 P h_step_49761).1
    · set P₀ := P'.aux_sym_166 j.symm with hP₀
      have h_step_45029 : P₀ ∉ D := fun h => h_step_44899 (Finset.mem_image.mpr ⟨P₀, h, aux_sym_9762.aux_eq_lem_7345 j P'⟩)
      have hw : P₀.aux_sym_61 (j.σ.symm P'.aux_sym_350) = 1 := by
        rw [hP₀]
        exact (hT k F F j.symm P' P'.aux_sym_350).1.trans (P'.aux_eq_lem_12895 h_step_36498)
      have hw0 : P₀.aux_decl_218 0 (j.σ.symm P'.aux_sym_350) := Or.inr (by rw [hw]; norm_num)
      have hA := ((h_step_26621 P₀ P₀.aux_sym_350 (P₀.aux_eq_lem_12895 h_step_36498)).2.1 (hP.2 P₀ h_step_45029) _).1 hw0
      have h := (aux_iff_lem_290 hT j P₀ 0 _).2 hA
      rw [hP₀, aux_sym_9762.aux_eq_lem_7345] at h
      exact h
  refine ⟨a', ha', fun q hq hq' => ?_⟩
  rw [hS k F X d' a' D' z' N ha' hP' _ hq', hS k F X d a D (fun P => P.aux_sym_350) N ha hP q hq, map_sum,
    h_step_17383, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [h_step_34876, aux_sym_9762.aux_eq_lem_8697, h_step_10003, aux_eq_lem_202, RingEquiv.symm_apply_apply]
  rw [h_step_10580 P.aux_sym_350, ← aux_eq_lem_13239 hT j P]
  congr 1
  rw [map_mul, map_div₀, map_pow, mul_pow, mul_comm (X.D (j.σ X.x) ^ 2) (j.σ (X.D P.aux_sym_350) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD0)]

end aux_sym_5167.AuxNs6291.AuxNs253
