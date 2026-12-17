import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291.Pair.IntermediateFieldDerivationNs39

open IntermediateField aux_sym_5167.AuxNs6291

def derivationDef_113 {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) :
    Derivation ℤ A A where
  toFun x := g.symm (d (g x))
  map_add' x y := by simp
  map_smul' n x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem eq_of_derivation_lem_329 {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) (x : A) :
    derivationDef_113 g d x = g.symm (d (g x)) := rfl

theorem mem_of_derivation_alg_hom_lem_5 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)
    (d : Derivation ℤ Ω Ω) (ht : d t ∈ L⟮t⟯) (hL : ∀ c : L, d (algebraMap L Ω c) ∈ L⟮t⟯) {y : Ω}
    (hy : y ∈ L⟮t⟯) :
    d y ∈ L⟮t⟯ := by
  refine IntermediateField.adjoin_induction L (p := fun y _ => d y ∈ L⟮t⟯) ?_ ?_ ?_ ?_ ?_ hy
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ht
  · exact hL
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x hx' hx
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  · intro x y hx' hy' hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem aux_eq_lem_16078 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : AuxNs311 L t)
    (hX : derivationAlgHomDef_3) (d : Derivation ℤ Ω Ω) (hd : ∀ y ∈ L⟮t⟯, d y ∈ L⟮t⟯) (g : Ω ≃+* Ω)
    (hg : ∀ y ∈ L⟮t⟯, g y = y) (c : Ω) : d (g c) = g (d c) := by
  have : CharZero L := hB.char
  have := hB.alg
  let aux_sym_8177 : Derivation ℤ L⟮t⟯ L⟮t⟯ :=
    { toFun := fun y => ⟨d y, hd y y.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun n x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun x y => by ext; simp [Derivation.leibniz] }
  obtain ⟨A, -, huniq⟩ := hX L⟮t⟯ Ω aux_sym_8177
  have h1 : d = A := huniq d fun y => rfl
  have h2 : derivationDef_113 g d = A := huniq (derivationDef_113 g d) fun y => by
    change g.symm (d (g y)) = d y
    rw [hg y y.2, RingEquiv.symm_apply_eq, hg _ (hd y y.2)]
  have h3 := congrArg (fun D : Derivation ℤ Ω Ω => D c) (h2.trans h1.symm)
  simp only [eq_of_derivation_lem_329, RingEquiv.symm_apply_eq] at h3
  exact h3

section Frame

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

def derivationRingHomAlgHomDef_15 (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) : Derivation Ω F F where
  toFun f := j (X.D (j.symm f))
  map_add' x y := by simp
  map_smul' c f := by
    have hc : j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := by
      rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, map_mul, hj, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem eq_of_ring_hom_alg_hom_lem_29 (hO : derivationDef_38) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hx' : j.symm X.x = X.x := by rw [RingEquiv.symm_apply_eq, hx]
  have h := hO Ω F X.D (derivationRingHomAlgHomDef_15 X j τ hj) X.x X.hD
  have h1 : derivationRingHomAlgHomDef_15 X j τ hj X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  rw [h1, one_smul] at h
  have h2 := congrArg (fun D : Derivation Ω F F => D (j f)) h
  rw [← h2]
  change j (X.D (j.symm (j f))) = j (X.D f)
  rw [RingEquiv.symm_apply_apply]

theorem mem_of_ring_hom_alg_hom_lem_4 (hw : AuxNs2638) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (n : ℤ) {q : F}
    (hq : q ∈ X.R n 0) : j q ∈ X.R n 0 := by
  have hj' : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let φ : AuxNs1877 Ω F F := ⟨j, τ, hj⟩
  let ψ : AuxNs1877 Ω F F := ⟨j.symm, τ.symm, hj'⟩
  unfold Frame.R at hq ⊢
  rw [hw.aux_sym_3971] at hq ⊢
  intro P'
  set P := P'.aux_sym_166 ψ
  have hP : P.aux_sym_166 φ = P' := by
    apply aux_sym_9762.aux_eq_lem_15170
    ext a
    simp [P, φ, ψ, aux_sym_9762.aux_sym_166, ValuationSubring.mem_comap]
  have h_step_26621 : ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f := fun f => by
    rw [← hP]
    exact (hw.fld_2163 Ω F F φ P f).1
  have hz : P'.aux_sym_61 (j P.aux_sym_350) = 1 := by rw [h_step_26621, P.aux_eq_lem_12895 hw.fld_1474]
  have hK : X.K P' = X.K P := by
    rw [hw.fld_1197 Ω F X P' _ hz, hw.fld_1197 Ω F X P _ (P.aux_eq_lem_12895 hw.fld_1474),
      eq_of_ring_hom_alg_hom_lem_29 hw.fld_949 X j τ hj hx, h_step_26621]
  have h := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at h ⊢
  rw [hK]
  rcases h with h | h
  · left
    rw [h, map_zero]
  · right
    rwa [h_step_26621]

end Frame

end aux_sym_5167.AuxNs6291.Pair.IntermediateFieldDerivationNs39
