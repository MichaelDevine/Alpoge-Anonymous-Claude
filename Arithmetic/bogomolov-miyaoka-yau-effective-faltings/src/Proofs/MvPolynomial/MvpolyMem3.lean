module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq16
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs1386
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}

theorem aux_mem_lem_22 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ O) :
    a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h

theorem aux_mem_lem_2460 {T : AuxNs3260 ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {G : ω.AuxNs4382} (e : T.aux_sym_3628 L ≃+ G.AuxStruct13 L) (he : ∀ P x, (e P).AuxNs346 x ↔ T.AuxNs346 P x)
    {H : AddSubgroup (G.AuxStruct13 L)} (hH : ∀ P x, P.AuxNs346 x → (P ∈ H ↔ AuxNs5239 ω.Λ O x)) {Q : T.aux_sym_3628 L}
    {j : Fin (r + 1)} {z : Fin (r + 1) → L} (hj : T.AuxStruct170 j) (hz : T.aux_sym_6738 Q j z) (hO : ∀ l, z l ∈ O) :
    e Q ∈ H := by
  have h1 : z j = 1 := (T.aux_sym_4737 hz).1
  have h_step_23195 : (e Q).AuxNs346 z := (he Q z).2 ⟨j, by rw [h1]; exact one_ne_zero, by rwa [h1, inv_one, one_smul]⟩
  exact (hH _ _ h_step_23195).2 ⟨j, (hΛ j).2 hj, by rw [h1]; exact one_ne_zero, fun l => by rw [h1, div_one]; exact hO l⟩

theorem aux_mem_lem_1465 {T : AuxNs3260 ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) {L : Type} [Field L]
    [Algebra k L] {O : ValuationSubring L} {G : ω.AuxNs4382} (e : T.aux_sym_3628 L ≃+ G.AuxStruct13 L)
    (he : ∀ P x, (e P).AuxNs346 x ↔ T.AuxNs346 P x) {H : AddSubgroup (G.AuxStruct13 L)}
    (hH : ∀ P x, P.AuxNs346 x → (P ∈ H ↔ AuxNs5239 ω.Λ O x)) {Q : T.aux_sym_3628 L} (hQ : e Q ∈ H) :
    ∃ o y, T.aux_sym_6738 Q o y ∧ ∀ l, y l ∈ O := by
  obtain ⟨w, hw⟩ : ∃ w, (e Q).AuxNs346 w := ⟨(e Q).1.rep, (e Q).1.rep_nonzero, (e Q).1.mk_rep⟩
  obtain ⟨o, ho, hwo, h_step_18087⟩ := (hH _ _ hw).1 hQ
  obtain ⟨j, h_step_10780, hat⟩ := (he Q w).1 hw
  refine ⟨o, _, T.smul (u := w j / w o) ((hΛ o).1 ho) hat (by simp [field]), fun l => ?_⟩
  have : ((w j / w o) • (w j)⁻¹ • w) l = w l / w o := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [this]
  exact h_step_18087 l

end AuxNs1386

open AuxNs1386 in
theorem aux_lem_8757 : AuxNs1386 := by
  intro k _ r ι ρ hρ T hT t X r' ι' ρ' h_step_39170 T' φ hφ ω G hΛ he
  classical
  obtain ⟨T₁, h₁⟩ := aux_lem_1725 k r' ι' ρ' h_step_39170 ω G
  obtain ⟨T₂, h₂⟩ := alg_hom_finset_eq_of_mvpoly_lem hT X T' φ hφ
  obtain ⟨T₃, h₃⟩ := alg_hom_finset_mem_of_mvpoly_lem_3 X T' φ hφ
  obtain ⟨h_step_29162, h₄⟩ := alg_hom_finset_mem_of_mvpoly_lem_2 X T' φ hφ
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ h_step_29162, fun L _ _ O hO n P x y hn hx hy hny => ?_⟩
  obtain ⟨H, hH⟩ := h₁ L O fun c hc => hO c (by simp [hc])
  obtain ⟨e, he⟩ := he L
  obtain ⟨Q, u, hPQ, j, z, hj, hz, h_step_27609⟩ := h₂ L O (fun c hc => hO c (by simp [hc])) ((φ L).symm (e.symm P))
  have hQ : e (φ L Q) ∈ H := aux_mem_lem_2460 hΛ e he hH hj hz h_step_27609
  have hsum : P = e (φ L Q) + e (φ L (X.aux_sym_2624 (.ofMul u))) := by
    rw [← map_add, ← map_add, ← hPQ]
    simp
  have h_step_13830 : e (φ L (X.aux_sym_2624 (.ofMul (u ^ n)))) ∈ H := by
    have ht : e (φ L (X.aux_sym_2624 (.ofMul u))) = P - e (φ L Q) := by
      rw [hsum, add_sub_cancel_left]
    rw [ofMul_pow, map_nsmul, map_nsmul, map_nsmul, ht, nsmul_sub]
    exact H.sub_mem ((hH _ _ hy).2 hny) (H.nsmul_mem hQ n)
  obtain ⟨o, y', hy', h_step_25538⟩ := aux_mem_lem_1465 hΛ e he hH h_step_13830
  have hunit : ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := fun i => by
    obtain ⟨h1, h2⟩ := h₄ L O (fun c hc => hO c (by simp [hc])) (u ^ n) o y' hy' h_step_25538 i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2
    exact ⟨aux_mem_lem_22 O hn h1, aux_mem_lem_22 O hn h2⟩
  obtain ⟨j', z', hj', hz', h_step_21214⟩ := h₃ L O (fun c hc => hO c (by simp [hc])) u hunit
  have hP : P ∈ H := by
    rw [hsum]
    exact H.add_mem hQ (aux_mem_lem_2460 hΛ e he hH hj' hz' h_step_21214)
  exact (hH _ _ hx).1 hP

end AuxNs3019.AuxNs3294
