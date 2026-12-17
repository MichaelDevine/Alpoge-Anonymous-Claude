module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.NumberField.NumberFieldPolyMatrix35
public import Proofs.Matrix.MatrixSubmoduleLog5
public import Proofs.Matrix.MatrixIdealRingHomEq2
public import Proofs.Galois.GaloisNumberFieldMatrixEq24
public import Proofs.Matrix.MatrixEnnrealEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace GaloisNumberFieldNs27

theorem eq_of_matrix_ring_hom_lem_22 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (AuxNs6798.aux_decl_172 t).map f = AuxNs6798.aux_decl_172 (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [AuxNs6798.aux_decl_172]
  · by_cases hij : i = j <;> simp [AuxNs6798.aux_decl_172, Matrix.one_apply, hij]

theorem of_matrix_lem_324 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (Λ.aux_sym_254 t) = aux_sym_3844.aux_sym_6360 ((⊤ : M.Sub ι).aux_sym_6126 Λ) -
      aux_sym_3844.aux_sym_6360 (((⊤ : M.Sub ι).aux_sym_6126 Λ).map (AuxNs6798.aux_decl_172 t)) := by
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 (AuxNs6798.aux_decl_172 t) ((⊤ : M.Sub ι).aux_sym_6126 Λ)
  have h2 := AuxNs6798.aux_eq_lem_15430 t Λ
  unfold AuxNs6798.aux_sym_38 at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_sym_2026 (p : aux_sym_360 L) {k : ℕ} (E : h.AuxNs4061 k) (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k) (hE : E.AuxNs3959 p E')
    (e : ℕ) (hfin : (h.aux_sym_7739 p).aux_sym_358 (AuxNs6798.aux_decl_172 (matrixDef_292 E.aux_sym_9587 E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R)) ≠ ∞) :
    aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) ≤
      ((h.aux_sym_7739 p).aux_sym_358 (AuxNs6798.aux_decl_172 (matrixDef_292 E.aux_sym_9587 E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.aux_decl_973 e = (AuxNs6798.lam E.z E.R).aux_sym_254 ((matrixDef_292 E.aux_sym_9587 E.R e).map (algebraMap (𝓞 L) L)) :=
    eq_of_matrix_det_lem_82 (algebraMap (𝓞 L) L) E.toAuxStruct29 E.aux_sym_9587 E.cast E.one e
  have h2 : E'.aux_decl_973 e = (AuxNs6798.lam E'.z E'.R).aux_sym_254 ((matrixDef_292 E.aux_sym_9587 E'.R e).map p.1.ι) :=
    eq_of_matrix_det_lem_82 p.1.ι E' E.aux_sym_9587 hg E.one e
  have hΛ : AuxNs6798.lam E'.z E.R = (h.res p).red (AuxNs6798.lam E.z E.R) := by
    unfold AuxNs6798.lam
    rw [aux_sym_5890.aux_eq_lem_7621]
    congr 1
    funext i
    rw [hz]
    simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := matrixDef_292 E.aux_sym_9587 E.R e
  set Λ := AuxNs6798.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).aux_sym_6126 Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).aux_sym_6126 ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).aux_sym_1430, aux_sym_5890.aux_eq_lem_6236]
  have aux_sym_5060 : ((h.res p).red S).map ((AuxNs6798.aux_decl_172 t).map p.1.ι) ≤
      (h.res p).red (S.map ((AuxNs6798.aux_decl_172 t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).aux_sym_8319 _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((AuxNs6798.aux_decl_172 t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((AuxNs6798.aux_decl_172 t).map p.1.ι)) ≤ (h.aux_sym_7739 p).aux_sym_358 (AuxNs6798.aux_decl_172 t) S :=
    (h.res p).matrix_fld_20 _ S
  have a1 := of_matrix_lem_324 (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := of_matrix_lem_324 (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← eq_of_matrix_ring_hom_lem_22] at a1
  rw [← eq_of_matrix_ring_hom_lem_22] at a2
  have a3 := (h.res p).aux_sym_9838 S
  have aux_sym_6438 := (h.res p).aux_sym_9838 (S.map ((AuxNs6798.aux_decl_172 t).map (algebraMap (𝓞 L) L)))
  have aux_sym_6135 := aux_sym_3844.aux_eq_lem_7888 aux_sym_5060
  have aux_sym_1912 := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

theorem sum_le_of_finset_lem_61 (P : Nat.Primes) {k : ℕ} (E : h.AuxNs4061 k) (h_step_20551 : h.W.AuxNs457 (AuxNs6798.lam E.z E.R))
    (s : Finset (aux_sym_360 L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : aux_sym_360 L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k, E.AuxNs3959 p E' ∧
      g p = aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) :
    ∑ p ∈ s, g p ≤
      h.A.aux_sym_9836 P (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω (matrixDef_292 E.aux_sym_9587 E.R e)))
        (AuxStruct26.Sub.aux_sym_6126 ⊤ (h.e (AuxNs6798.AuxNs5479 E.R) (AuxNs6798.lam E.z E.R))) := by
  set t := matrixDef_292 E.aux_sym_9587 E.R e
  set Λ := AuxNs6798.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).aux_sym_6126 Λ
  have hW : h.A.AuxNs457 (AuxStruct26.Sub.aux_sym_6126 (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (AuxNs6798.AuxNs5479 E.R) Λ)) :=
    aux_sym_279.aux_lem_33532 aux_sym_279.aux_sym_5968 (h.aux_sym_10175 _ h_step_20551)
  have hfin : h.A.matrixEnnrealNnrealDef_2 P (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω t))
      (AuxStruct26.Sub.aux_sym_6126 ⊤ (h.e (AuxNs6798.AuxNs5479 E.R) Λ)) ≠ ∞ :=
    aux_sym_279.aux_ne_lem_227 P (h.deg.summable _ _ hW)
  have hA : h.A.matrixEnnrealNnrealDef_2 P (aux_decl_305 h.ω (AuxNs6798.aux_decl_172 t)) (h.e _ S) =
      h.A.matrixEnnrealNnrealDef_2 P (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω t)) (AuxStruct26.Sub.aux_sym_6126 ⊤ (h.e (AuxNs6798.AuxNs5479 E.R) Λ)) := by
    rw [GaloisNumberFieldNs49.aux_lem_7822 h.toExt Λ, GaloisNumberFieldNs49.of_matrix_lem_86]
    exact aux_sym_279.eq_of_matrix_lem_39 P (Equiv.sumProdDistrib (Fin e) (AuxNs6798.AuxNs5479 E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.aux_sym_10848 P s hs (AuxNs6798.aux_decl_172 t) S
  rw [hA] at hsum
  have aux_sym_8036 : ∀ p ∈ s, (h.aux_sym_7739 p).aux_sym_358 (AuxNs6798.aux_decl_172 t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [aux_sym_279.eq_of_matrix_lem_838]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.aux_sym_7739 p).aux_sym_358 (AuxNs6798.aux_decl_172 t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', h_step_42058, hgp⟩ := hg p hp
        rw [hgp]
        exact aux_sym_2026 h p E E' h_step_42058 e (aux_sym_8036 p hp)
    _ = (∑ p ∈ s, (h.aux_sym_7739 p).aux_sym_358 (AuxNs6798.aux_decl_172 t) S).toReal := (ENNReal.toReal_sum aux_sym_8036).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end GaloisNumberFieldNs27

end aux_sym_9833.Field
