import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2536

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def conj {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) : Derivation ℤ R R :=
  Derivation.mk'
    { toFun := fun f => σ (a (σ.symm f))
      map_add' := fun f g => by simp
      map_smul' := fun n f => by simp }
    (fun f g => by simp [Derivation.leibniz, smul_eq_mul])

theorem matrix_linear_eq_of_poly_lem {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) (f : R) :
    conj σ a f = σ (a (σ.symm f)) := rfl

theorem artin_galois_eq_zero_lem_2 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) {t : Ω} (hb : CoreArithmeticValuesNs L t) (D : Derivation ℤ Ω Ω)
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
  have : CharZero Ω := MatrixLinearNs232.val_fld_5046 F
  have : Algebra.IsAlgebraic L⟮t⟯ Ω := hb.alg
  obtain ⟨A, -, hA⟩ := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6060 L⟮t⟯ Ω 0
  have h1 := hA D fun c => by simpa using (show D c.1 = 0 from hle c.2)
  have h2 := hA 0 fun c => by simp
  exact h1.trans h2.symm

theorem artin_galois_eq_zero_lem_714 {t : Ω} (N : CoreArithmeticNs172 L t) (γ : Ω ≃ₐ[N.1] Ω) {c : Ω} (hc : c ∈ L⟮t⟯) : γ c = c :=
  γ.commutes ⟨c, N.1.algebraMap_mem ⟨c, hc⟩⟩

theorem artin_galois_eq_lem_9584 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) {t : Ω} (hb : CoreArithmeticValuesNs L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c) : conj γ d = d := by
  have hs : ∀ c ∈ L⟮t⟯, γ.symm c = c := fun c hc => by
    conv_lhs => rw [← hγ c hc]
    exact γ.symm_apply_apply c
  have h0 := artin_galois_eq_zero_lem_2 (F := F) k hb (conj γ d - d) (fun c => by
      have hc := IntermediateField.algebraMap_mem L⟮t⟯ c
      simp [matrix_linear_eq_of_poly_lem, hs _ hc, hL])
    (by
      have hc := IntermediateField.mem_adjoin_simple_self L t
      simp [matrix_linear_eq_of_poly_lem, hs _ hc, hd])
  exact sub_eq_zero.1 h0

theorem artin_galois_eq_lem_9706 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) {t : Ω} (hb : CoreArithmeticValuesNs L t) (X : Frame Ω F) (a : Derivation ℤ F F)
    (d : Derivation ℤ Ω Ω) (hd : d t = 1) (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (hda : ConvexMeasureNs256 d a)
    (σ : F ≃+* F) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c)
    (hσ : ∀ c, σ (algebraMap Ω F c) = algebraMap Ω F (γ c)) (hx : σ X.x = X.x) (hax : σ (a X.x) = a X.x)
    (f : F) : a (σ f) = σ (a f) := by
  have h_ne_hyp_162 := artin_galois_eq_lem_9584 (F := F) k hb d hd hL γ hγ
  have hsx : σ.symm X.x = X.x := by
    conv_lhs => rw [← hx]
    exact σ.symm_apply_apply _
  have mvpoly_poly_supp_mem_lem_114 : ∀ c, σ.symm (algebraMap Ω F c) = algebraMap Ω F (γ.symm c) := fun c => by
    apply σ.injective
    rw [σ.apply_symm_apply, hσ, γ.apply_symm_apply]
  have hlift : ConvexMeasureNs256 d (conj σ a) := fun c => by
    rw [matrix_linear_eq_of_poly_lem, mvpoly_poly_supp_mem_lem_114, hda, hσ, ← matrix_linear_eq_of_poly_lem, h_ne_hyp_162]
  have zmodDef_48 : conj σ a X.x = a X.x := by rw [matrix_linear_eq_of_poly_lem, hsx, hax]
  obtain ⟨_, -, huniq⟩ := (k.pairing Ω F X).1 d (a X.x)
  have he : conj σ a = a := (huniq _ ⟨hlift, zmodDef_48⟩).trans (huniq _ ⟨hda, rfl⟩).symm
  calc a (σ f) = conj σ a (σ f) := by rw [he]
    _ = σ (a f) := by rw [matrix_linear_eq_of_poly_lem, σ.symm_apply_apply]

end ArtinGaloisNs2536

open ArtinGaloisNs2536 in
theorem artin_galois_eq_lem_6764 : IsArtinGaloisEqPred1046 := by
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE N₀
  obtain ⟨C, hC⟩ := k.family L Ω F t hb E.X
  obtain ⟨d, hd, h_finrank_le_hyp_120, hda⟩ := hE.lift
  choose Nf h_step_hyp_60142 using C.cont
  let S : Finset F := insert (E.a E.X.x) (Finset.univ.image E.h ∪ E.l)
  let A : Finset Ω := Finset.univ.image E.κ ∪ Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2
  obtain ⟨N, h0, hs, hA, -⟩ := schemes_curves_exists_of_scheme_lem_6 (k.artin_galois_eq_lem_4804 hb) (insert none (S.image some))
    (fun o => o.elim C.N Nf) N₀ A
  have h_det_le_hyp : C.N.1 ≤ N.1 := hs none (Finset.mem_insert_self _ _)
  have hfN : ∀ f ∈ S, (Nf f).1 ≤ N.1 := fun f hf =>
    hs (some f) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf))
  have hfix : ∀ (γ : Ω ≃ₐ[N.1] Ω), ∀ f ∈ S, C.ρ (sum_le_lem_4 h_det_le_hyp γ) f = f := fun γ f hf =>
    h_step_hyp_60142 f _ fun a ha => γ.commutes ⟨a, hfN f hf ha⟩
  let j : (Ω ≃ₐ[N.1] Ω) → CoreArithmeticValuesNs2 Ω F F := fun γ =>
    ⟨C.ρ (sum_le_lem_4 h_det_le_hyp γ), γ.toRingEquiv, fun c => C.mvpoly_poly_eq_lem_416 _ c⟩
  refine ⟨N, j, h0, ⟨fun γ c => rfl, fun γ => ?_, fun f => ?_, fun f => ⟨Nf f, fun γ γ' hγ => ?_⟩⟩⟩
  · have hγ : ∀ c ∈ L⟮t⟯, γ c = c := fun c hc => artin_galois_eq_zero_lem_714 N γ hc
    have hx : C.ρ (sum_le_lem_4 h_det_le_hyp γ) E.X.x = E.X.x := hC ▸ C.fix _
    have hax := hfix γ _ (Finset.mem_insert_self _ _)
    refine ⟨fun c => hγ _ (IntermediateField.algebraMap_mem _ c), hγ _ (IntermediateField.mem_adjoin_simple_self L t),
      hx, fun f => artin_galois_eq_lem_9706 k hb E.X E.a d hd h_finrank_le_hyp_120 hda _ γ.toRingEquiv hγ (fun c => C.mvpoly_poly_eq_lem_416 _ c) hx hax f,
      fun i => hfix γ _ ?_, fun i => γ.commutes ⟨_, hA _ ?_⟩, fun a i => γ.commutes ⟨_, hA _ ?_⟩,
      fun q hq => hfix γ q ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, i), Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)
  · have : sum_le_lem_4 h_det_le_hyp (1 : Ω ≃ₐ[N.1] Ω) = 1 := AlgEquiv.ext fun _ => rfl
    show C.ρ (sum_le_lem_4 h_det_le_hyp 1) f = f
    rw [this, map_one]
    rfl
  · have hg' : C.ρ ((sum_le_lem_4 h_det_le_hyp γ')⁻¹ * sum_le_lem_4 h_det_le_hyp γ) f = f := h_step_hyp_60142 f _ fun a ha => by
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, galois_exists_lem_2, hγ a ha]
      exact (sum_le_lem_4 h_det_le_hyp γ').symm_apply_apply a
    show C.ρ (sum_le_lem_4 h_det_le_hyp γ) f = C.ρ (sum_le_lem_4 h_det_le_hyp γ') f
    rw [← mul_inv_cancel_left (sum_le_lem_4 h_det_le_hyp γ') (sum_le_lem_4 h_det_le_hyp γ), map_mul, RingAut.mul_apply, hg']

end Arithmetic2.Parshin.ArtinGaloisNs2
