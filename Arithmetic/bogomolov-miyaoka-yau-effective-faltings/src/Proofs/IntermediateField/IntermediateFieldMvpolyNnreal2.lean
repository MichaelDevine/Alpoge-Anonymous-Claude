import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem6
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem of_finset_sum_lem_11 {L Ω K F W σ : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra F K] [IsAlgClosed K] [AddCommGroup W] [Module K W] [Fintype σ] {o : aux_sym_1238 σ} {G : Finset W} {e : Basis σ K W}
    {M : σ → AuxNs190 K} {E : AuxNs190 K} {H : σ → Finset (σ →₀ F)} (h : AuxNs4599 L Ω o G e M E H) (S₀ : Finset F) {m : ℕ}
    {α : σ →₀ ℕ} (hα : ∑ i, α i = m) :
    aux_sym_7859 L Ω (mono M α + (aux_decl_224 K S₀ + (m : ℚ) • E)) (aux_sym_5807 K S₀ (fun i => (H i).image (· i)) α) := fun V hV => by
  rw [add_left_comm, ← hα, ← sum_eq_lem_754, aux_sym_5807, aux_lem_32305, aux_lem_32305, aux_lem_21235, aux_lem_21235]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [(h i).2.2 V hV]

theorem aux_decl_963 : auxDef_6473 := by
  intro _ hG h_step_19722 h_step_33728 h_step_50447 h_step_16022 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy W σ _ _ _ o G e M hc hσ E H hH S₀ hW
  have := hx.closed
  obtain ⟨C, hC⟩ := h_step_16022 L Ω K t x ht hx B hB F y hy σ S₀ _ hW
  refine ⟨C, fun m I hI => ?_⟩
  obtain ⟨-, h⟩ := h_step_19722 L Ω K t x ht hx F W σ o G e M hc m I
  obtain ⟨aux_sym_446, hgr⟩ := h (aux_decl_224 K S₀ + (m : ℚ) • E)
  choose! φ p1 p2 aux_sym_838 using h_step_33728 L Ω K t x ht hx F W σ o G e M hc E H hH S₀ (hW hσ.some).1 m I hI
  obtain ⟨g1, g2⟩ := of_finset_lem_330 hG ht aux_sym_446 (I.biUnion fun α => (aux_decl_144 S₀ (fun i => (H i).image (· i)) α).image (φ α))
    fun V hV s hs => by
      obtain ⟨α, hα, hs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact p1 α hα r hr V hV
  let _ := finsetDef_410 o I
  obtain ⟨ν', U', e1, e2, k, -⟩ := h_step_50447 L Ω K t x ht hx B hB F y hy _ I _ _ _ _ _ hgr g1
  have key := fun α : I => hC α.1 (ν' α) (U' α) ((k α).1.aux_sym_1626 (of_finset_sum_lem_11 hH S₀ (hI α α.2).1)) fun s hs => by
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := g2 (φ α s) (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, α.2, Finset.mem_image_of_mem _ hs⟩))
    obtain ⟨aux_sym_4257, aux_sym_9620⟩ := (k α).2 _ aux_sym_1323 fun β hβ => p2 α α.2 s hs β hβ
    have : (lcoeff F α.1).restrictScalars Ω (φ α s) = s := aux_sym_838 α α.2 s hs
    rw [this] at aux_sym_4257 aux_sym_9620
    exact ⟨aux_sym_4257, fun b => (aux_sym_9620 b).trans (aux_sym_1492 b)⟩
  refine ⟨_, _, g1, ?_, ?_⟩
  · rw [e1]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [(key α).1, (of_finset_sum_lem_11 hH S₀ (hI α α.2).1).aux_sym_378.aux_sym_74 hB]
  · have : C * (m + 1) * I.card = ∑ _α : I, C * (m + 1) := by simp [mul_comm]
    rw [e2, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have s := (of_finset_sum_lem_11 hH S₀ (hI α α.2).1).aux_sym_378
    have := (key α).2
    rw [s.aux_decl_262 hB s, ← (hI α α.2).1]
    push_cast
    exact this

end aux_sym_5167.AuxNs6225.AuxNs4727
