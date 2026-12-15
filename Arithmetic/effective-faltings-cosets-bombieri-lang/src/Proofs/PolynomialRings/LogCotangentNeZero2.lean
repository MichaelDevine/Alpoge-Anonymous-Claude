module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148
public import Proofs.MatrixLinear.LogCotangentMvpolyPolyStruct74
public import Proofs.PolynomialRings.LogCotangentPolynomialRings424

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs450
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

theorem val_ne_zero_lem_2 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ O) :
    a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h

theorem polynomial_rings_mem_lem_570 {T : PolynomialRingsNs1094 ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.IsChart b) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {G : ω.PolynomialRingsNs1508} (e : T.ArtinGaloisNs1088 L ≃+ G.CoreArithmeticNs62 L) (he : ∀ P x, (e P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x)
    {H : AddSubgroup (G.CoreArithmeticNs62 L)} (hH : ∀ P x, P.ConvexMeasureNs74 x → (P ∈ H ↔ IntegralAt ω.Λ O x)) {Q : T.ArtinGaloisNs1088 L}
    {j : Fin (r + 1)} {z : Fin (r + 1) → L} (hj : T.IsChart j) (hz : T.ArtinGaloisNs1958 Q j z) (hO : ∀ l, z l ∈ O) :
    e Q ∈ H := by
  have h1 : z j = 1 := (T.matrix_linear_iff_lem_538 hz).1
  have h_eq_hyp_4096 : (e Q).ConvexMeasureNs74 z := (he Q z).2 ⟨j, by rw [h1]; exact one_ne_zero, by rwa [h1, inv_one, one_smul]⟩
  exact (hH _ _ h_eq_hyp_4096).2 ⟨j, (hΛ j).2 hj, by rw [h1]; exact one_ne_zero, fun l => by rw [h1, div_one]; exact hO l⟩

theorem polynomial_rings_exists_lem_470 {T : PolynomialRingsNs1094 ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.IsChart b) {L : Type} [Field L]
    [Algebra k L] {O : ValuationSubring L} {G : ω.PolynomialRingsNs1508} (e : T.ArtinGaloisNs1088 L ≃+ G.CoreArithmeticNs62 L)
    (he : ∀ P x, (e P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x) {H : AddSubgroup (G.CoreArithmeticNs62 L)}
    (hH : ∀ P x, P.ConvexMeasureNs74 x → (P ∈ H ↔ IntegralAt ω.Λ O x)) {Q : T.ArtinGaloisNs1088 L} (hQ : e Q ∈ H) :
    ∃ o y, T.ArtinGaloisNs1958 Q o y ∧ ∀ l, y l ∈ O := by
  obtain ⟨w, hw⟩ : ∃ w, (e Q).ConvexMeasureNs74 w := ⟨(e Q).1.rep, (e Q).1.rep_nonzero, (e Q).1.mk_rep⟩
  obtain ⟨o, ho, hwo, h_ideal_mem_hyp_32⟩ := (hH _ _ hw).1 hQ
  obtain ⟨j, h_eq_hyp_1886, hat⟩ := (he Q w).1 hw
  refine ⟨o, _, T.smul (u := w j / w o) ((hΛ o).1 ho) hat (by simp [field]), fun l => ?_⟩
  have : ((w j / w o) • (w j)⁻¹ • w) l = w l / w o := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [this]
  exact h_ideal_mem_hyp_32 l

end PolynomialRingsNs450

open PolynomialRingsNs450 in
theorem polynomial_rings_eq_lem_1894 : PolynomialRingsNs450 := by
  intro k _ r ι ρ hρ T hT t X r' ι' ρ' h_le_hyp_10960 T' φ hφ ω G hΛ he
  classical
  obtain ⟨T₁, h₁⟩ := mvpoly_poly_sum_exists_lem_4 k r' ι' ρ' h_le_hyp_10960 ω G
  obtain ⟨T₂, h₂⟩ := MvpolyPolyStruct74 hT X T' φ hφ
  obtain ⟨T₃, h₃⟩ := MvpolyPolyStruct284 X T' φ hφ
  obtain ⟨h_le_hyp_8124, h₄⟩ := MvpolyPolyStruct190 X T' φ hφ
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ h_le_hyp_8124, fun L _ _ O hO n P x y hn hx hy hny => ?_⟩
  obtain ⟨H, hH⟩ := h₁ L O fun c hc => hO c (by simp [hc])
  obtain ⟨e, he⟩ := he L
  obtain ⟨Q, u, hPQ, j, z, hj, hz, h_mem_hyp_2126⟩ := h₂ L O (fun c hc => hO c (by simp [hc])) ((φ L).symm (e.symm P))
  have hQ : e (φ L Q) ∈ H := polynomial_rings_mem_lem_570 hΛ e he hH hj hz h_mem_hyp_2126
  have hsum : P = e (φ L Q) + e (φ L (X.convexMeasureDef_208 (.ofMul u))) := by
    rw [← map_add, ← map_add, ← hPQ]
    simp
  have h_eq_hyp_2426 : e (φ L (X.convexMeasureDef_208 (.ofMul (u ^ n)))) ∈ H := by
    have ht : e (φ L (X.convexMeasureDef_208 (.ofMul u))) = P - e (φ L Q) := by
      rw [hsum, add_sub_cancel_left]
    rw [ofMul_pow, map_nsmul, map_nsmul, map_nsmul, ht, nsmul_sub]
    exact H.sub_mem ((hH _ _ hy).2 hny) (H.nsmul_mem hQ n)
  obtain ⟨o, y', hy', h_mem_hyp_1988⟩ := polynomial_rings_exists_lem_470 hΛ e he hH h_eq_hyp_2426
  have hunit : ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := fun i => by
    obtain ⟨h1, h2⟩ := h₄ L O (fun c hc => hO c (by simp [hc])) (u ^ n) o y' hy' h_mem_hyp_1988 i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2
    exact ⟨val_ne_zero_lem_2 O hn h1, val_ne_zero_lem_2 O hn h2⟩
  obtain ⟨j', z', hj', hz', h_mem_hyp_1706⟩ := h₃ L O (fun c hc => hO c (by simp [hc])) u hunit
  have hP : P ∈ H := by
    rw [hsum]
    exact H.add_mem hQ (polynomial_rings_mem_lem_570 hΛ e he hH hj' hz' h_mem_hyp_1706)
  exact (hH _ _ hx).1 hP

end Corollaries.LogCotangent
