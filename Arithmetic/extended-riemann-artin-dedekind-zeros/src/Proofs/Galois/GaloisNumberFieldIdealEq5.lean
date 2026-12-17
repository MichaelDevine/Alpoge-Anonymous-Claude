module

public import Proofs.Galois.GaloisIntermediateFieldNumberField46
public import Proofs.Ideal.IdealEq

@[expose] public section

namespace aux_sym_10207.AuxNs135.AuxNs1499

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem eq_of_galois_ideal_lem_5 [IsGalois K L] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) {y y' : Ideal (𝓞 L) × Gal(L/K)}
    (hy : y ∈ idealAlgHomCardDef_3 (L := L) v j) (hy' : y' ∈ idealAlgHomCardDef_3 (L := L) v j) (h1 : y.1 = y'.1) :
    (galoisIdealDef M v j y).ncard = (galoisIdealDef M v j y').ncard := by
  classical
  obtain ⟨hP, -, h_step_35345⟩ := hy
  obtain ⟨-, -, h_step_1744⟩ := hy'
  set i : Gal(L/K) := y.2⁻¹ * y'.2 with h_step_20225
  have hi : i ∈ y.1.inertia Gal(L/K) := by
    haveI := hP
    exact (iff_of_ideal_lem_11 h_step_35345).1 (by rw [h1]; exact h_step_1744)
  let ℓ : Ideal (𝓞 M) → Gal(M/K) := fun Q =>
    if hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 then
      haveI := hQ.1
      Classical.choose (eq_of_galois_ideal_lem_2 Q i (by rw [hQ.2]; exact hi))
    else 1
  have hℓ : ∀ Q : Ideal (𝓞 M), Q.IsPrime → Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 →
      ℓ Q ∈ Q.inertia Gal(M/K) ∧ aux_sym_81 L (ℓ Q) = i := by
    intro Q hQp aux_sym_9943
    have hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := ⟨hQp, aux_sym_9943⟩
    simp only [ℓ, dif_pos hQ]
    haveI := hQp
    exact Classical.choose_spec (eq_of_galois_ideal_lem_2 Q i (by rw [hQ.2]; exact hi))
  apply Set.ncard_congr (fun x _ => (x.1, x.2 * ℓ x.1))
  · rintro ⟨Q, g⟩ ⟨⟨hQp, h_step_40344, hg⟩, hres⟩
    have aux_sym_9943 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := congrArg Prod.fst hres
    have hgr : aux_sym_81 L g = y.2 := congrArg Prod.snd hres
    obtain ⟨aux_sym_7472, hri⟩ := hℓ Q hQp aux_sym_9943
    haveI := hQp
    refine ⟨⟨hQp, h_step_40344, ?_⟩, ?_⟩
    · exact (iff_of_ideal_lem_11 hg).2 (by rwa [inv_mul_cancel_left])
    · refine Prod.ext ?_ ?_
      · exact aux_sym_9943.trans h1
      · change aux_sym_81 L (g * ℓ Q) = y'.2
        rw [map_mul, hgr, hri, h_step_20225, mul_inv_cancel_left]
  · rintro ⟨Q, g⟩ ⟨Q', g'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [Prod.mk.injEq, true_and]
    exact mul_right_cancel h2
  · rintro ⟨Q, g'⟩ ⟨⟨hQp, h_step_40344, hg'⟩, hres⟩
    have aux_sym_9943 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := (congrArg Prod.fst hres).trans h1.symm
    have hgr : aux_sym_81 L g' = y'.2 := congrArg Prod.snd hres
    obtain ⟨aux_sym_7472, hri⟩ := hℓ Q hQp aux_sym_9943
    haveI := hQp
    refine ⟨(Q, g' * (ℓ Q)⁻¹), ⟨⟨hQp, h_step_40344, ?_⟩, ?_⟩, ?_⟩
    · exact (iff_of_ideal_lem_11 hg').2 (by rw [inv_mul_cancel_left]; exact inv_mem aux_sym_7472)
    · refine Prod.ext ?_ ?_
      · exact aux_sym_9943
      · change aux_sym_81 L (g' * (ℓ Q)⁻¹) = y.2
        rw [map_mul, map_inv, hgr, hri, h_step_20225]
        group
    · change (Q, g' * (ℓ Q)⁻¹ * ℓ Q) = (Q, g')
      rw [inv_mul_cancel_right]

end aux_sym_10207.AuxNs135.AuxNs1499
