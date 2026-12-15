module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.PolynomialRings.PolynomialRingsNs1806Sized2
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806
open Fintype (card)

namespace PolynomialRingsBoundsNs8

section ConvexMeasureNs2232
variable {ν : Type}

theorem card_prod_mem_of_mvpoly_poly_lem_8 {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, Sized2 d b (f i)) : Sized2 (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : Bounded2 0 (1 : MvPolynomial ν ℤ) := by
      simpa using CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using poly_prop_of_mvpoly_lem_16 h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := polynomial_rings_prop_of_mvpoly_poly_lem_874 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact polynomial_rings_prop_lem_1226 h (by ring_nf; omega) (by ring_nf; omega)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1120 {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized2 d b F) (k : ℕ) :
    Sized2 (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := card_prod_mem_of_mvpoly_poly_lem_8 (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem mvpoly_poly_sum_mem_lem_6 {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, Sized2 d b (M i)) :
    Sized2 d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show CombinatoricsGraphNs518.mvpolyPolySuppDef_48 _ ≤ _
    refine (CombinatoricsGraphNs518.sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    calc ∑ i ∈ s, CombinatoricsGraphNs518.mvpolyPolySuppDef_48 (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (CombinatoricsGraphNs518.mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', CombinatoricsGraphNs518.mvpoly_poly_supp_eq_zero_lem_6]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem mvpoly_poly_prop_lem_160 {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized2 d b F) (f : ν → ν') :
    Sized2 d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hF.2 k) f⟩

end ConvexMeasureNs2232

section MatrixLinearNs598
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_iff_lem_222 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular2 c t ϑ ↔ mvpolyPolyDef_1352 c t ϑ 𝒮.W = 0 ∧ mvpolyPolyDef_1352 c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [MatrixLinearNs598.Regular2, MatrixLinearNs598.artinGaloisDef_50, guard, mvpolyPolyDef_1352, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_ne_zero_lem_146 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : mvpolyPolyDef_1352 c t ϑ (guard 𝒮) ≠ 0) : mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, mvpolyPolyDef_1352, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def IsMvpolyPolySuppNeZeroPred (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem mvpoly_poly_eq_lem_1044 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0) :
    mvpolyPolyDef_1352 c t ϑ (IsMvpolyPolySuppNeZeroPred 𝒮 P g) = MvPolynomial.aeval (𝒮.artinGaloisDef_50 c t ϑ) P * mvpolyPolyDef_1352 c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [IsMvpolyPolySuppNeZeroPred, mvpolyPolyDef_1352, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have IsPolyCoeffNatDegLePred6 : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at IsPolyCoeffNatDegLePred6 ⊢
  simp only [mvpolyPolyDef_1352] at hB
  simp only [MatrixLinearNs598.artinGaloisDef_50, mvpolyPolyDef_1352, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB IsPolyCoeffNatDegLePred6]
  simp [abelianHeightsDef_36]
  field_simp

def mvpolyPolyDef_172 (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_eq_lem_6750 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    mvpolyPolyDef_1352 c t ϑ (mvpolyPolyDef_172 𝒮 e j) = mvpolyPolyDef_1352 c t ϑ (𝒮.A (.inl (e j))) - t j * mvpolyPolyDef_1352 c t ϑ 𝒮.B := by
  simp [mvpolyPolyDef_172, mvpolyPolyDef_1352, abelianHeightsDef_36]

def mvpolyPolyMvpolyDef_22 (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_374 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    mvpolyPolyDef_1352 (Sum.elim c Empty.elim) t ϑ (mvpolyPolyMvpolyDef_22 F) = mvpolyPolyDef_1352 c t ϑ F := by
  unfold mvpolyPolyDef_1352 mvpolyPolyMvpolyDef_22
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [abelianHeightsDef_36]
  · rcases i with i | i <;> simp [abelianHeightsDef_36]

end MatrixLinearNs598

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_prop_lem_1662 {g : ℕ} (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) :
    Sized2 (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_874 (deriv_prop_of_mvpoly_poly_lem_20 hW)
    (card_prod_mem_of_mvpoly_poly_lem_8 Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_874 (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_602 {g : ℕ} (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : Bounded2 g P) :
    Sized2 ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (IsMvpolyPolySuppNeZeroPred 𝒮 P g) := by
  refine mvpoly_poly_sum_mem_lem_6 _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (CombinatoricsGraphNs518.tot_deg_le_of_mvpoly_poly_lem_256 P hα l).trans hP.1
  have mvpoly_poly_tot_deg_le_lem_206 := card_prod_mem_of_mvpoly_poly_lem_8 Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_1120 (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have deriv_coeff_nat_deg_le_lem_6 := polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_1120 hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_874 mvpoly_poly_tot_deg_le_lem_206 deriv_coeff_nat_deg_le_lem_6
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_prop_lem_540 {g : ℕ} (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    Sized2 g (g + 3) (mvpolyPolyDef_172 𝒮 e j) := by
  have hX : Sized2 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    poly_prop_of_mvpoly_lem_16 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_874 hX hB
  exact polynomial_rings_prop_of_mvpoly_poly_lem_156 (polynomial_rings_prop_lem_1226 (hA _) le_rfl (by omega)) (polynomial_rings_prop_lem_1226 h (by omega) (by omega))

theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have h_norm_lt_hyp_22 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ h_norm_lt_hyp_22
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ coreArithmeticDef_1626 a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end PolynomialRingsBoundsNs8

open PolynomialRingsBoundsNs8 in
theorem polynomial_rings_eq_lem_6168 : IsMvpolyPolyExistsPred178 := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : Sized2 g g 𝒮.W := hW
  have hB' : Sized2 g g 𝒮.B := hB
  have hA' : ∀ l, Sized2 g g (𝒮.A l) := hA
  set x := a + g + 2 with h_step_hyp_6264
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have h_step_hyp_36490 : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => mvpolyPolyMvpolyDef_22 (guard 𝒮),
    Sum.elim (fun i => mvpolyPolyMvpolyDef_22 (IsMvpolyPolySuppNeZeroPred 𝒮 (ρ i) g)) (fun j => mvpolyPolyMvpolyDef_22 (mvpolyPolyDef_172 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine polynomial_rings_prop_lem_1226 (mvpoly_poly_prop_lem_160 (polynomial_rings_prop_lem_1662 𝒮 hW' hB' hA') _) (polynomial_rings_le_lem_54 hG g ?_) (polynomial_rings_le_lem_54 hG g ?_)
    · rw [← h_step_hyp_6264, h_step_hyp_36490]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← h_step_hyp_6264, h_step_hyp_36490]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine polynomial_rings_prop_lem_1226 (mvpoly_poly_prop_lem_160 (polynomial_rings_prop_of_mvpoly_poly_lem_602 𝒮 hB' hA' (hρ i)) _) (polynomial_rings_le_lem_54 hG g ?_)
        (polynomial_rings_le_lem_54 hG g ?_)
      · rw [← h_step_hyp_6264, h_step_hyp_36490]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← h_step_hyp_6264, h_step_hyp_36490]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine polynomial_rings_prop_lem_1226 (mvpoly_poly_prop_lem_160 (polynomial_rings_prop_lem_540 𝒮 hB' hA' e j) _) (polynomial_rings_le_lem_54 hG g ?_)
        (polynomial_rings_le_lem_54 hG g ?_)
      · rw [← h_step_hyp_6264, h_step_hyp_36490]; nlinarith
      · rw [← h_step_hyp_6264, h_step_hyp_36490]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j h_prod_ne_zero_hyp_6 hD
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_374] at hD
      obtain ⟨h_lt_hyp_894, ht⟩ := h ((polynomial_rings_iff_lem_222 𝒮 c t ϑ).2 ⟨h_prod_ne_zero_hyp_6, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_374, mvpoly_poly_eq_lem_1044 𝒮 c t ϑ _ (hρ i).1 (polynomial_rings_ne_zero_lem_146 𝒮 (.inr i) hD), h_lt_hyp_894 i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_374, polynomial_rings_eq_lem_6750]
        have hB0 := polynomial_rings_ne_zero_lem_146 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [MatrixLinearNs598.artinGaloisDef_50] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨h_prod_ne_zero_hyp_6, hD⟩ := (polynomial_rings_iff_lem_222 𝒮 c t ϑ).1 hreg
      have hD' : mvpolyPolyDef_1352 (Sum.elim c Empty.elim) t ϑ (mvpolyPolyMvpolyDef_22 (guard 𝒮)) ≠ 0 := by rwa [polynomial_rings_eq_of_mvpoly_poly_lem_374]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := polynomial_rings_ne_zero_lem_146 𝒮 (.inr i) hD
        have h2 := h (.inl i) h_prod_ne_zero_hyp_6 hD'
        simp only [Sum.elim_inl] at h2
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_374, mvpoly_poly_eq_lem_1044 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := polynomial_rings_ne_zero_lem_146 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) h_prod_ne_zero_hyp_6 hD'
        simp only [Sum.elim_inr] at h2
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_374, polynomial_rings_eq_lem_6750, sub_eq_zero] at h2
        simp only [MatrixLinearNs598.artinGaloisDef_50]
        rw [div_eq_iff hB0, h2]
end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
