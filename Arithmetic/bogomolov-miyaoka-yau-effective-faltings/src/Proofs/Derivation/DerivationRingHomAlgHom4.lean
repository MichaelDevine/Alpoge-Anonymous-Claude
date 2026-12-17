import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4821

open aux_sym_5167.AuxNs6291

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

def derivationDef_113 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) : Derivation Ω F F where
  toFun f := τ (D (τ.symm f))
  map_add' a b := by simp
  map_smul' c f := by
    have hs : τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      apply τ.injective; simp [hτ]
    simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply, Derivation.leibniz,
      Derivation.map_algebraMap]
    simp [hτ]
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

omit [AuxNs699 Ω F] in
theorem eq_of_derivation_lem_329 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (f : F) :
    derivationDef_113 D σ τ hτ f = τ (D (τ.symm f)) := rfl

theorem ne_zero_of_ring_hom_alg_hom_lem (L : AuxNs2638) (X : Frame Ω F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) :
    X.D (τ X.x) ≠ 0 ∧ ∀ q ∈ X.R 3 0, τ q * X.D (τ X.x) ^ 3 ∈ X.R 3 0 := by
  set d := X.D (τ X.x) with hd
  have hD' : derivationDef_113 X.D σ τ hτ (τ X.x) = 1 := by simp [eq_of_derivation_lem_329, X.hD]
  have aux_sym_3753 := L.fld_949 Ω F (derivationDef_113 X.D σ τ hτ) X.D (τ X.x) hD'
  have hDf : ∀ f, X.D f = d * τ (X.D (τ.symm f)) := fun f => by
    conv_lhs => rw [aux_sym_3753]
    rfl
  have aux_sym_6653 : d ≠ 0 := by
    intro h0
    have := hDf X.x
    rw [X.hD, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨aux_sym_6653, fun q hq => ?_⟩
  have hsymm : ∀ c, τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    apply τ.injective; simp [hτ]
  let φ : AuxNs1877 Ω F F := ⟨τ.symm, σ.symm, hsymm⟩
  have hE : ∀ (P : aux_sym_9762 Ω F), ((3 : ℤ) • X.K + 0 : AuxNs84 Ω F) P = 3 * X.K P := fun P => by
    simp
  have hq' := (L.aux_sym_3971 Ω F _ q).mp hq
  refine (L.aux_sym_3971 Ω F _ _).mpr fun P' => ?_
  rw [hE]
  by_cases aux_sym_2439 : q = 0
  · rw [aux_sym_2439, map_zero, zero_mul]; exact Or.inl rfl
  set P := P'.aux_sym_166 φ
  have h_step_26621 : ∀ g : F, P'.aux_sym_61 (τ g) = P.aux_sym_61 g := fun g => by
    have := (L.fld_2163 Ω F F φ P' (τ g)).1
    simpa [φ] using this.symm
  obtain ⟨z, hz⟩ := L.fld_1474 Ω F P
  have hz' : P'.aux_sym_61 (τ z) = 1 := by rw [h_step_26621, hz]
  obtain ⟨hDz, hKP⟩ := X.aux_ne_zero_lem_1183 L.fld_124 L.aux_sym_4124 L.fld_949 L.fld_1197 P hz
  obtain ⟨-, h_step_4020⟩ := X.aux_ne_zero_lem_1183 L.fld_124 L.aux_sym_4124 L.fld_949 L.fld_1197 P' hz'
  have h_step_24666 : X.D (τ z) = d * τ (X.D z) := by rw [hDf]; simp
  have h_step_2309 : τ (X.D z) ≠ 0 := by simpa using hDz
  have h_step_40079 : τ q ≠ 0 := by simpa using aux_sym_2439
  have h1 : P'.aux_sym_61 (X.D (τ z)) = P'.aux_sym_61 d + P.aux_sym_61 (X.D z) := by
    rw [h_step_24666, L.aux_sym_7194 Ω F P' _ _ aux_sym_6653 h_step_2309, h_step_26621]
  have h2 : P'.aux_sym_61 (τ q * d ^ 3) = P.aux_sym_61 q + 3 * P'.aux_sym_61 d := by
    rw [L.aux_sym_7194 Ω F P' _ _ h_step_40079 (pow_ne_zero 3 aux_sym_6653), h_step_26621, P'.aux_lem_108 L.aux_sym_7194 aux_sym_6653]
    push_cast; ring
  have h3 := ((hq' P).resolve_left aux_sym_2439)
  rw [hE, hKP] at h3
  right
  rw [h_step_4020, h1, h2]
  linarith

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4821
