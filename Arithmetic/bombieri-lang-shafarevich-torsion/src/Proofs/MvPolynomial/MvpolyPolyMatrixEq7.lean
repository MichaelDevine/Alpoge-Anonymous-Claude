module
public import Proofs.MvPolynomial.MvpolyPolyRingHom8
public import Proofs.Ideal.IdealRingHomAlgHomEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

theorem AuxNs3551.aux_lem_593 (P : AuxNs3551 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.AuxNs73 ℤ) (F : aux_sym_765 g),
      aeval P.auxDef_10981 G = algebraMap (aux_sym_765 g) (aux_sym_10545 g) F → ∀ x : aux_sym_1936 g, x.1 none = 1 →
        matrixDef_67 x.1 = τ → aeval (Sum.elim (matrixComplexDef_138 M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, h_step_39754, h_step_37370⟩ := eq_of_matrix_complex_lem_290 hτ 1
  let j := algebraMap (aux_sym_765 g) (aux_sym_10545 g)
  have hj : Function.Injective j := IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
  let ι : MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323 →+* aux_sym_10545 g :=
    Ideal.Quotient.lift P.aux_decl_323 (aeval P.auxDef_10981).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have h_step_8950 : ∀ G, ι (Ideal.Quotient.mk P.aux_decl_323 G) = aeval P.auxDef_10981 G := fun G => rfl
  let e : aux_sym_765 g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323) := j.range.comap ι
  let φ : A →+* ℂ := (aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : aux_sym_765 g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have aux_sym_9163 : ∀ a, Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl a)) ∈ A := fun a =>
    ⟨aux_sym_3115 M a, by simp [h_step_8950, AuxNs3551.auxDef_10981, algHomDef_40, j]⟩
  let h_step_50156 : MvPolynomial (aux_sym_10374 g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, aux_sym_9163 a⟩
  have h_step_11789 : ι.comp ((algebraMap A (MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323)).comp h_step_50156) =
      eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, h_step_50156, eval₂Hom_X']
      exact (h_step_8950 (X (Sum.inl a))).trans (by simp [AuxNs3551.auxDef_10981])
  have hX : ∀ i, Ideal.Quotient.mk P.aux_decl_323 (X i) ∈
      integralClosure A (MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, aux_sym_9163 a⟩
    · obtain ⟨q, hq, aux_sym_2439⟩ := P.integral y
      refine ⟨q.map h_step_50156, hq.map h_step_50156, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, h_step_11789, map_zero, h_step_8950]
      simpa [AuxNs3551.auxDef_10981] using aux_sym_2439
  have : Algebra.IsIntegral A (MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.aux_decl_323 G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.aux_decl_323 (C n) = (n : MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323) from
        eq_intCast ((Ideal.Quotient.mk P.aux_decl_323).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := aux_sym_5167.AuxStruct51.ring_hom_alg_hom_eq_lem_45
    (B := MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inr y))), ?_⟩
  intro G F h_step_52251 x hx1 h_step_54702
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans h_step_37370.symm
    · exact congrFun (aux_injective_lem_379 (h_step_54702.trans h_step_39754.symm)) p
  subst hx
  have h_step_51863 : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (matrixComplexDef_138 M τ) fun y =>
      ψ (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.aux_decl_323) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := h_step_51863 ⟨_, aux_sym_9163 a⟩
        rw [hφ _ (aux_sym_3115 M a) (by simp [h_step_8950, AuxNs3551.auxDef_10981, algHomDef_40, j]),
          aux_eq_lem_710, hx1, h_step_54702, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.aux_decl_323 G ∈ A := ⟨F, by rw [h_step_8950, h_step_52251]⟩
  exact (RingHom.congr_fun key G).trans ((h_step_51863 ⟨_, hmem⟩).trans (hφ _ F (by rw [h_step_8950, h_step_52251])))

end aux_sym_5167.aux_sym_6953
