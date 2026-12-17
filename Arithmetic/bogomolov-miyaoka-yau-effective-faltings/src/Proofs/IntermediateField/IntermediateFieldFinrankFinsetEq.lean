import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Galois.GaloisIntermediateFieldAlgHom2
import Proofs.IntermediateField.IntermediateFieldValuationLogNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField Module

namespace IntermediateFieldFinrankNs6

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_eq_lem_13777 (N : AuxNs345 L t) {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    b.aux_sym_303 N = b'.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [← h w hw, he]⟩
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [h w hw, he]⟩

theorem aux_iff_lem_1968 (N : AuxNs345 L t) (c : aux_sym_3292 L t) {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    aux_sym_3292.aux_sym_7859 N c b ↔ aux_sym_3292.aux_sym_7859 N c b' := by
  constructor
  · intro hc a ha
    rw [hc a ha, h a ha]
  · intro hc a ha
    rw [hc a ha, h a ha]

theorem aux_lem_22195 {φ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) (c : ℝ) : AuxNs46 (c • φ) := by
  obtain ⟨⟨N, h⟩, a, ha, hp⟩ := hφ
  exact ⟨⟨N, fun b b' hs => by simp [h b b' hs]⟩, a, ha, fun b hb => by simp [hp b hb]⟩

open Classical in
theorem aux_lem_28440 (hO : ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), AuxNs1717 fun b' => ¬aux_sym_3292.aux_sym_7859 N b b')
    (N : AuxNs345 L t) (c : aux_sym_3292 L t) :
    AuxNs46 fun b => if aux_sym_3292.aux_sym_7859 N c b then c.aux_sym_303 N else 0 := by
  classical
  refine ⟨⟨N, fun b b' hs => ?_⟩, ?_⟩
  · simp only [propext (aux_iff_lem_1968 N c hs)]
  · obtain ⟨a, ha, hp⟩ := hO N c
    exact ⟨a, ha, fun b hb => by simp [hp b hb]⟩

theorem finrank_sum_eq_lem_2 (hA : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    (hI : AuxNs5836 (aux_sym_181 (L := L) (t := t)))
    (hO : ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), AuxNs1717 fun b' => ¬aux_sym_3292.aux_sym_7859 N b b')
    (N : AuxNs345 L t) (π : aux_sym_3292 L t → aux_sym_9762 L N.1) (hπ : auxDef_4526 N π) (ψ : aux_sym_9762 L N.1 →₀ ℝ) :
    AuxNs46 (fun b => ψ (π b) * b.aux_sym_303 N) ∧
      aux_sym_181 (fun b => ψ (π b) * b.aux_sym_303 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1 := by
  classical
  obtain ⟨hsurj, hiff, -⟩ := hπ
  choose σ hσ using hsurj
  have aux_sym_6294 : ∀ b, aux_sym_3292.aux_sym_7859 N (σ (π b)) b := fun b => (hiff _ _).mp (hσ (π b))
  let ι : aux_sym_9762 L N.1 → aux_sym_3292 L t → ℝ := fun P b => if aux_sym_3292.aux_sym_7859 N (σ P) b then (σ P).aux_sym_303 N else 0
  have hι : ∀ P, AuxNs46 (ι P) := fun P => aux_lem_28440 hO N (σ P)
  have heq : (fun b => ψ (π b) * b.aux_sym_303 N) = ∑ P ∈ ψ.support, ψ P • ι P := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : π b ∈ ψ.support
    · rw [Finset.sum_eq_single (π b)]
      · simp [ι, aux_sym_6294 b, aux_eq_lem_13777 N (aux_sym_6294 b)]
      · intro P _ hP
        have hn : ¬aux_sym_3292.aux_sym_7859 N (σ P) b := fun hs => hP (by rw [← (hiff _ _).mpr hs, hσ P])
        simp [ι, hn]
      · exact fun h => absurd hb h
    · rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
      refine (Finset.sum_eq_zero fun P hP => ?_).symm
      have hn : ¬aux_sym_3292.aux_sym_7859 N (σ P) b := fun hs => hb (by rw [← (hiff _ _).mpr hs, hσ P]; exact hP)
      simp [ι, hn]
  obtain ⟨hs, hm⟩ := hI.aux_sym_39 hA ψ.support (fun P => ψ P • ι P)
    fun P _ => aux_lem_22195 (hι P) (ψ P)
  refine ⟨heq ▸ hs, ?_⟩
  rw [heq, hm, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hI.smul (ψ P) (ι P) (hι P), hI.place N (σ P), mul_one_div]

end IntermediateFieldFinrankNs6

theorem aux_lem_2725 : AuxNs4075 := by
  intro c hR hU hO hM L Ω _ _ _ t hb N π hπ ψ
  exact IntermediateFieldFinrankNs6.finrank_sum_eq_lem_2 (aux_lem_24684 c aux_decl_928 hR hU L Ω t hb) (hM L Ω t hb) (hO L Ω t hb) N π hπ ψ

end aux_sym_5167.AuxNs6291
