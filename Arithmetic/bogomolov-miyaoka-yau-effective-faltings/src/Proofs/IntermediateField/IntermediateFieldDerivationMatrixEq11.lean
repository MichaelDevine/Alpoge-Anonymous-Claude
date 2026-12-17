import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs5574

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def conj {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) : Derivation ℤ R R :=
  Derivation.mk'
    { toFun := fun f => σ (a (σ.symm f))
      map_add' := fun f g => by simp
      map_smul' := fun n f => by simp }
    (fun f g => by simp [Derivation.leibniz, smul_eq_mul])

theorem aux_eq_lem_202 {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) (f : R) :
    conj σ a f = σ (a (σ.symm f)) := rfl

theorem aux_eq_zero_lem_3 [AuxNs699 Ω F] (k : AuxStruct41) {t : Ω} (hb : AuxNs311 L t) (D : Derivation ℤ Ω Ω)
    (hL : ∀ c : L, D (algebraMap L Ω c) = 0) (ht : D t = 0) : D = 0 := by
  let K : IntermediateField L Ω :=
    { carrier := {c | D c = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        simp [Derivation.leibniz, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by simp [ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := hL
      inv_mem' := fun a (ha : D a = 0) => by
        show D a⁻¹ = 0
        by_cases h0 : a = 0
        · simp [h0]
        · have h1 := D.leibniz a a⁻¹
          rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero, ha, smul_zero, add_zero, smul_eq_mul] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left h0 }
  have hle : L⟮t⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.2 ht
  have : CharZero Ω := AuxNs699.fld_2218 F
  have : Algebra.IsAlgebraic L⟮t⟯ Ω := hb.alg
  obtain ⟨A, -, hA⟩ := k.aux_sym_5632.fld_2684 L⟮t⟯ Ω 0
  have h1 := hA D fun c => by simpa using (show D c.1 = 0 from hle c.2)
  have h2 := hA 0 fun c => by simp
  exact h1.trans h2.symm

theorem eq_of_alg_hom_lem_217 {t : Ω} (N : AuxNs345 L t) (γ : Ω ≃ₐ[N.1] Ω) {c : Ω} (hc : c ∈ L⟮t⟯) : γ c = c :=
  γ.commutes ⟨c, N.1.algebraMap_mem ⟨c, hc⟩⟩

theorem eq_of_derivation_ring_hom_lem_30 [AuxNs699 Ω F] (k : AuxStruct41) {t : Ω} (hb : AuxNs311 L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c) : conj γ d = d := by
  have hs : ∀ c ∈ L⟮t⟯, γ.symm c = c := fun c hc => by
    conv_lhs => rw [← hγ c hc]
    exact γ.symm_apply_apply c
  have h0 := aux_eq_zero_lem_3 (F := F) k hb (conj γ d - d) (fun c => by
      have hc := IntermediateField.algebraMap_mem L⟮t⟯ c
      simp [aux_eq_lem_202, hs _ hc, hL])
    (by
      have hc := IntermediateField.mem_adjoin_simple_self L t
      simp [aux_eq_lem_202, hs _ hc, hd])
  exact sub_eq_zero.1 h0

theorem eq_of_derivation_ring_hom_lem_31 [AuxNs699 Ω F] (k : AuxStruct41) {t : Ω} (hb : AuxNs311 L t) (X : Frame Ω F) (a : Derivation ℤ F F)
    (d : Derivation ℤ Ω Ω) (hd : d t = 1) (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (hda : AuxNs1031 d a)
    (σ : F ≃+* F) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c)
    (hσ : ∀ c, σ (algebraMap Ω F c) = algebraMap Ω F (γ c)) (hx : σ X.x = X.x) (hax : σ (a X.x) = a X.x)
    (f : F) : a (σ f) = σ (a f) := by
  have h_step_20077 := eq_of_derivation_ring_hom_lem_30 (F := F) k hb d hd hL γ hγ
  have hsx : σ.symm X.x = X.x := by
    conv_lhs => rw [← hx]
    exact σ.symm_apply_apply _
  have aux_sym_9897 : ∀ c, σ.symm (algebraMap Ω F c) = algebraMap Ω F (γ.symm c) := fun c => by
    apply σ.injective
    rw [σ.apply_symm_apply, hσ, γ.apply_symm_apply]
  have hlift : AuxNs1031 d (conj σ a) := fun c => by
    rw [aux_eq_lem_202, aux_sym_9897, hda, hσ, ← aux_eq_lem_202, h_step_20077]
  have aux_sym_1515 : conj σ a X.x = a X.x := by rw [aux_eq_lem_202, hsx, hax]
  obtain ⟨_, -, huniq⟩ := (k.pairing Ω F X).1 d (a X.x)
  have he : conj σ a = a := (huniq _ ⟨hlift, aux_sym_1515⟩).trans (huniq _ ⟨hda, rfl⟩).symm
  calc a (σ f) = conj σ a (σ f) := by rw [he]
    _ = σ (a f) := by rw [aux_eq_lem_202, σ.symm_apply_apply]

end AuxNs5574

open AuxNs5574 in
theorem aux_sym_7204 : auxDef_6621 := by
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE N₀
  obtain ⟨C, hC⟩ := k.family L Ω F t hb E.X
  obtain ⟨d, hd, h_step_40507, hda⟩ := hE.lift
  choose Nf h_step_53245 using C.cont
  let S : Finset F := insert (E.a E.X.x) (Finset.univ.image E.h ∪ E.l)
  let A : Finset Ω := Finset.univ.image E.κ ∪ Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2
  obtain ⟨N, h0, hs, hA, -⟩ := aux_lem_8729 (k.aux_sym_5298 hb) (insert none (S.image some))
    (fun o => o.elim C.N Nf) N₀ A
  have h_step_12645 : C.N.1 ≤ N.1 := hs none (Finset.mem_insert_self _ _)
  have hfN : ∀ f ∈ S, (Nf f).1 ≤ N.1 := fun f hf =>
    hs (some f) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf))
  have hfix : ∀ (γ : Ω ≃ₐ[N.1] Ω), ∀ f ∈ S, C.ρ (aux_decl_171 h_step_12645 γ) f = f := fun γ f hf =>
    h_step_53245 f _ fun a ha => γ.commutes ⟨a, hfN f hf ha⟩
  let j : (Ω ≃ₐ[N.1] Ω) → AuxNs1877 Ω F F := fun γ =>
    ⟨C.ρ (aux_decl_171 h_step_12645 γ), γ.toRingEquiv, fun c => C.aux_sym_1933 _ c⟩
  refine ⟨N, j, h0, ⟨fun γ c => rfl, fun γ => ?_, fun f => ?_, fun f => ⟨Nf f, fun γ γ' hγ => ?_⟩⟩⟩
  · have hγ : ∀ c ∈ L⟮t⟯, γ c = c := fun c hc => eq_of_alg_hom_lem_217 N γ hc
    have hx : C.ρ (aux_decl_171 h_step_12645 γ) E.X.x = E.X.x := hC ▸ C.fix _
    have hax := hfix γ _ (Finset.mem_insert_self _ _)
    refine ⟨fun c => hγ _ (IntermediateField.algebraMap_mem _ c), hγ _ (IntermediateField.mem_adjoin_simple_self L t),
      hx, fun f => eq_of_derivation_ring_hom_lem_31 k hb E.X E.a d hd h_step_40507 hda _ γ.toRingEquiv hγ (fun c => C.aux_sym_1933 _ c) hx hax f,
      fun i => hfix γ _ ?_, fun i => γ.commutes ⟨_, hA _ ?_⟩, fun a i => γ.commutes ⟨_, hA _ ?_⟩,
      fun q hq => hfix γ q ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, i), Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)
  · have : aux_decl_171 h_step_12645 (1 : Ω ≃ₐ[N.1] Ω) = 1 := AlgEquiv.ext fun _ => rfl
    show C.ρ (aux_decl_171 h_step_12645 1) f = f
    rw [this, map_one]
    rfl
  · have hg' : C.ρ ((aux_decl_171 h_step_12645 γ')⁻¹ * aux_decl_171 h_step_12645 γ) f = f := h_step_53245 f _ fun a ha => by
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, eq_of_alg_hom_lem_133, hγ a ha]
      exact (aux_decl_171 h_step_12645 γ').symm_apply_apply a
    show C.ρ (aux_decl_171 h_step_12645 γ) f = C.ρ (aux_decl_171 h_step_12645 γ') f
    rw [← mul_inv_cancel_left (aux_decl_171 h_step_12645 γ') (aux_decl_171 h_step_12645 γ), map_mul, RingAut.mul_apply, hg']

end aux_sym_5167.AuxNs6225.AuxNs18
