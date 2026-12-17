import Proofs.NumberField.NumberFieldMvpolyMatrix85
import Proofs.MvPolynomial.MvpolyMatrixDet146
import Proofs.Derivation.DerivationMvpolyMatrixEq46
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq19
import Proofs.MvPolynomial.MvpolyMatrixPrimeLe2
import Proofs.MvPolynomial.MvpolyRingHomOptionEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq16
import Proofs.NumberField.NumberFieldDerivationMvpolyLe4

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_4157 NumberField Height MvPolynomial Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938
open aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs6852 (sumDef_50 aux_lem_26524 mvpoly_poly_eq_of_coeff_lem aux_eq_zero_lem_1432 aux_lem_6966)
open aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs5821 (aux_sym_7553 aux_lem_3306 aux_lem_29049 aux_sym_10705)
open Fintype (card)

theorem aux_lem_22310 : auxDef_7605 := by
  classical
  intro h_step_39252 h_step_6701 h_step_9502 G G' hL sz aux_sym_2124 h_step_42701 hLE h_step_14678 h_step_7668 X g J ι F _ _ _ x α hX hι hd hx0 hα
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨hXs, -, g', hg', h_step_26619, h_step_20195⟩ := id hX
  have aux_sym_5952 : (G' g' : ℝ) ≤ J := h_step_26619.1
  have aux_sym_8036 : ¬ aux_sym_6190 (G' g) (X.z.val ∘ X.y) := fun h => h_step_20195 (Or.inl h)
  have h_step_47722 : ∀ k g₀, k ≤ 96 → g ≤ g₀ → g₀ ≤ G^[k] g → X.aux_decl_607 G g₀ J := fun k g₀ hk h1 h2 =>
    h_step_39252 G G' X g g₀ k J hG h1 h2 (fun b _ => (hG.aux_sym_3857 (by omega) le_rfl).trans (hL.2 b)) hX
  have h0 : g ≤ G^[0] g := le_rfl
  have aux_sym_2961 : G g ≤ G^[1] g := hG.aux_le_lem_6 h0
  have aux_sym_7560 : G (G g) ≤ G^[2] g := hG.aux_le_lem_6 aux_sym_2961
  have h_step_27671 : G (G (G g)) ≤ G^[3] g := hG.aux_le_lem_6 aux_sym_7560
  have h_step_2231 : G (G (G (G g))) ≤ G^[4] g := hG.aux_le_lem_6 h_step_27671
  have h_step_47354 : ∀ b, b ≤ G b := fun b => (hG.aux_sym_117 b).le
  have h2g : 2 * g + 2 ≤ G g := by
    have h := hG.2 g
    have h' : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have aux_sym_4939 := h_step_47354 (G g)
  have aux_sym_7803 := h_step_47354 (G (G g))
  obtain ⟨A, h_step_28320, h_step_39657, h_step_12015⟩ := h_step_6701 X g hXs
  set Y : AuxStruct121 := A.aux_sym_7565
  have aux_sym_2965 : ∀ e f, aux_sym_9536 e Y.y f ↔ aux_sym_9536 e X.y f := fun e f => by
    simpa using (h_step_12015 X.K id e).2 f
  have h_step_48256 : ∀ e, aux_sym_6190 e (X.z.val ∘ Y.y) ↔ aux_sym_6190 e (X.z.val ∘ X.y) := fun e => (h_step_12015 ℚ X.z.val e).1
  have hms : X.m + X.s ≤ 2 * g := by
    have h := h_step_28320.card_le
    change _ + _ + _ + (X.m + X.s) ≤ 2 * g at h
    omega
  have h_step_43639 : ∀ e, 2 * g ≤ e → Y.AuxNs32 e := fun e he => aux_sym_7553 h_step_28320 he
  let f : ι → MvPolynomial (Y.ι ⊕ Unit) ℤ := fun l => sumDef_50 (finrank ℚ F + 1) fun k => Sum.inr (α l k)
  have aux_sym_8921 : ∀ l, (minpoly ℚ (x l)).natDegree < finrank ℚ F + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx : ∀ l (t : F), aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (f l) =
        Polynomial.aeval t (minpoly ℚ (x l)) ∧
      aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (pderiv (.inr ()) (f l)) =
        Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) := fun l t =>
    mvpoly_poly_eq_of_coeff_lem (minpoly ℚ (x l)) (finrank ℚ F + 1) (aux_sym_8921 l) (fun k => Sum.inr (α l k)) _ (fun k => by
      change ((X.z.val (X.w (α l k)) : ℚ) : F) = _
      rw [hα]) t
  have hsep : ∀ l (t : F), Polynomial.aeval t (minpoly ℚ (x l)) = 0 →
      Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) ≠ 0 := fun l t h =>
    Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l)) h
  obtain ⟨K₁, _, _, _, 𝒯, x', z, aux_sym_3171, hD, hx', aux_sym_1515, hgen⟩ := h_step_42701 Y (G g) ι F x f (h_step_43639 _ (by omega))
    (fun l => aux_lem_6966 (by omega) (aux_lem_26524 _ _))
    (fun l => ⟨(hfx l (x l)).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l (x l)).2]
      exact hsep l _ (minpoly.aeval ℚ (x l))⟩) (by omega)
  have h_step_52982 : ∀ e, G g ≤ e → e ≤ G^[97] g → auxDef_12161 e (algebraMap Y.K K₁ ∘ Y.y) z := fun e h1 h2 =>
    (hgen e h1).resolve_left fun h =>
      aux_sym_8036 (AuxNs2937.aux_lem_7501 ((h_step_48256 _).1 h) (hL.le (hG.aux_le_lem_6 h2) (by norm_num)))
  have h_step_21468 : AlgebraicIndependent ℚ (algebraMap Y.K K₁ ∘ Y.y) :=
    h_step_28320.indep.map' (f := (algebraMap Y.K K₁).toRatAlgHom) (algebraMap Y.K K₁).injective
  let E₁ : AuxNs1828 := ⟨K₁, Fin 0 ⊕ Fin (X.m + X.s), algebraMap Y.K K₁ ∘ Y.y, h_step_21468⟩
  have h_step_18697 : auxDef_12161 (G^[4] g) E₁.y z :=
    h_step_52982 _ (hG.up aux_sym_2961 (by norm_num)) (hG.aux_sym_3857 (by norm_num) le_rfl)
  have h_step_28830 : ∀ p e, e ≤ G^[4] g → aux_sym_9536 e E₁.y p → p ∈ z.A := fun p e he hp =>
    h_step_18697 p (aux_sym_10705 hp he)
  have hxA : ∀ l, x' l ∈ z.A := fun l => h_step_28830 _ _ (hG.up aux_sym_7560 (by norm_num)) (hx' l).1
  have h_step_40088 : auxDef_12161 (G^[7] g) X.y X.z :=
    ((aux_sym_2124 X (G^[7] g) J).1 (h_step_47722 7 _ (by norm_num) (hG.aux_sym_582 7 g) le_rfl)).2.2.2
  have h_step_53824 : ∀ p e, e ≤ G^[7] g → aux_sym_9536 e Y.y p → p ∈ X.z.A := fun p e he hp =>
    h_step_40088 p (aux_sym_10705 ((aux_sym_2965 e p).1 hp) he)
  have h_step_16560 : ∀ j, aux_sym_9536 (G g) Y.y (Y.w j) := fun j => aux_sym_10705 (h_step_28320.size.2.1 j) (by omega)
  have h_step_54880 : ∀ b j, Y.D b (Y.w j) ∈ X.z.A := fun b j =>
    h_step_53824 _ _ (hG.up h_step_27671 (by norm_num)) (aux_lem_3306 sz hG (h_step_43639 _ (by omega)) b (h_step_16560 j))
  obtain ⟨Φ, N, aux_sym_6804, h_step_41110, h_step_34634, h_step_6692, aux_sym_4200⟩ := hLE Y (G (G g)) K₁ 𝒯 (h_step_43639 _ (by omega)) aux_sym_3171
  have h_step_51193 : N ≤ G^[3] g := h_step_41110.trans h_step_27671
  have h_step_52787 : Φ.card ≤ G^[3] g := h_step_34634.1.trans h_step_27671
  have h_step_10140 : ∀ φ : Φ, aux_sym_9536 (G^[3] g) X.y φ := fun φ =>
    aux_sym_10705 ((aux_sym_2965 _ _).1 (h_step_34634.2 φ φ.2)) h_step_27671
  have h_step_25662 : ∀ φ : Φ, (φ : X.K) ∈ X.z.A := fun φ =>
    h_step_40088 φ (aux_sym_10705 (h_step_10140 φ) (hG.aux_sym_3857 (by norm_num) le_rfl))
  have h_step_42715 : ∀ (φ : Φ) a, Y.D a φ / φ ∈ X.z.A := fun φ a =>
    h_step_53824 _ _ (hG.aux_le_lem_9759 4 h_step_27671) (aux_lem_29049 sz hG (h_step_43639 _ (by omega)) a (h_step_34634.2 φ φ.2))
  have h_step_14730 : X.AuxNs1374 (G^[3] g) (G (G^[3] g)) J :=
    AuxNs2937.AuxStruct121.aux_lem_18281 X h_step_39252 aux_sym_2124 hG (hG.aux_sym_582 3 g) le_rfl
      (fun b _ => (hG.aux_sym_3857 (by norm_num) le_rfl).trans (hL.2 b)) hX
  have hfq : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ => ((aux_sym_2124 X (G^[3] g) J).2 h_step_14730 φ (h_step_10140 φ)).1 (h_step_6692 φ φ.2)
  set E : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime
  obtain ⟨e, aux_sym_6395, h_step_52772⟩ := h_step_14678 X A E Φ (G^[3] g) J (h_step_47722 3 _ (by norm_num) (hG.aux_sym_582 3 g) le_rfl)
    ⟨h_step_52787, fun φ hφ => h_step_10140 ⟨φ, hφ⟩⟩ h_step_6692
  have hv1 : ∀ φ : Φ, z.val (algebraMap Y.K K₁ φ) = ((X.z.val φ : ℚ) : F) := fun φ => (aux_sym_1515 _ (h_step_25662 φ)).2
  have aux_sym_3543 : ∀ (φ : Φ) a, z.val (𝒯.D a (algebraMap Y.K K₁ φ) / algebraMap Y.K K₁ φ) =
      ((X.row A.aux_sym_1508 φ a : ℚ) : F) := by
    intro φ a
    rw [hD, ← map_div₀]
    exact (aux_sym_1515 _ (h_step_42715 φ a)).2
  have h_step_28748 : ∀ l, aux_sym_6479.aux_sym_340.AuxNs562 N (x l) (fun a => z.val (𝒯.D a (x' l) / x' l))
      (fun φ : Φ => ((X.z.val φ : ℚ) : F)) fun φ a => ((X.row A.aux_sym_1508 φ a : ℚ) : F) := fun l => by
    have h := aux_sym_4200 F z (h_step_52982 _ (aux_sym_4939.trans aux_sym_7803) (hG.up h_step_27671 (by norm_num))) (x' l) (hx' l).1
    rw [(hx' l).2] at h
    simpa only [hv1, aux_sym_3543] using h
  have h_step_41736 := h_step_9502 F ι Φ (Fin (X.m + X.s)) N E (aux_sym_127 E + J / (G^[3] g + 1)) x
    (fun l a => z.val (𝒯.D a (x' l) / x' l)) (fun φ : Φ => X.z.val φ) (fun φ : Φ => X.row A.aux_sym_1508 φ) e
    aux_sym_6804 hx0 hfq (fun q hq => Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd aux_sym_6804 hq))))
    h_step_52772 h_step_28748
  haveI := 𝒯.aux_sym_4310
  haveI : FaithfulSMul Y.K K₁ :=
    (faithfulSMul_iff_algebraMap_injective Y.K K₁).2 (algebraMap Y.K K₁).injective
  have h_step_19572 : IsTranscendenceBasis ℚ Y.y := by
    refine (isTranscendenceBasis_equiv' ((Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm)
      ?_).2 h_step_39657
    funext i
    rcases i with k | b
    · exact k.elim0
    · rfl
  have h_step_26278 : IsTranscendenceBasis ℚ E₁.y := h_step_19572.algebraMap_comp
  let D' : E₁.τ → Derivation ℚ E₁.K E₁.K := Sum.elim (fun k => k.elim0) 𝒯.D
  have h_step_35907 : ∀ i j, D' i (E₁.y j) = if i = j then 1 else 0 := by
    rintro (i | a) (j | b)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h := 𝒯.dual a b
      rw [aux_sym_3171.2] at h
      simpa [D', E₁, AuxStruct121.y] using h
  have h_step_19443 : card E₁.τ ≤ G (G g) := by
    change card (Fin 0 ⊕ Fin (X.m + X.s)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨aux_sym_5417, htan, h_step_26873⟩ := h_step_7668 E₁ (G (G g)) ι F x' D' z h_step_26278 h_step_35907
    ⟨h_step_19443, by omega, fun l => (hx' l).1⟩ (h_step_52982 _ (aux_sym_4939.trans aux_sym_7803) (hG.up h_step_27671 (by norm_num)))
  have hzx : z.val ∘ x' = x := funext fun l => (hx' l).2
  rw [hzx] at htan h_step_26873
  have h_step_10047 : ∀ b l, 𝒯.D b (x' l) ∈ z.A := by
    intro b l
    have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ G (G g) → aux_sym_9536 (G (G (G g))) E₁.y (m : K₁) := fun m hm =>
      (sz.1 E₁ (G (G g)) (x' l) (x' l) (hx' l).1 (hx' l).1).2.2.2.2.2 m hm
    have aux_sym_9871 : E₁.AuxStruct302 (G (G (G g))) fun i => 𝒯.D b (E₁.y i) := by
      refine ⟨h_step_19443.trans aux_sym_7803, h_step_19443.trans aux_sym_7803, fun i => ?_⟩
      show aux_sym_9536 _ E₁.y (𝒯.D b (E₁.y i))
      have h := h_step_35907 (.inr b) i
      change 𝒯.D b (E₁.y i) = _ at h
      rw [h]
      split_ifs
      · exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])
      · exact_mod_cast hint 0 (by simp)
    exact h_step_28830 _ _ h_step_2231 (sz.2.2.2.2.2.2.2.1 E₁ _ (𝒯.D b) (x' l) aux_sym_9871 (aux_sym_10705 (hx' l).1 aux_sym_7803))
  have hrel : ∀ b l l'', minpoly ℚ (x l'') = minpoly ℚ (x l) →
      ∑ j, aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inl j) (f l)) *
          ((X.z.val (Y.D b (Y.w j)) : ℚ) : F) +
        aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inr ()) (f l)) *
          z.val (𝒯.D b (x' l'')) = 0 := by
    intro b l l'' aux_sym_2099
    set aux_sym_5955 : Y.ι ⊕ Unit → F := Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l''
    let t₁ : Y.ι ⊕ Unit → K₁ := Sum.elim (fun j => algebraMap Y.K K₁ (Y.w j)) fun _ => x' l''
    have ht₁ : ∀ i, t₁ i ∈ z.A ∧ z.val (t₁ i) = aux_sym_5955 i := by
      rintro (j | u)
      · exact aux_sym_1515 _ (Y.mem.2.1 j)
      · exact ⟨hxA l'', (hx' l'').2⟩
    have aux_sym_1270 : ∀ i, aux_sym_9536 (G (G g)) E₁.y (t₁ i) := by
      rintro (j | u)
      · exact AuxNs509.aux_lem_27106 (algebraMap Y.K K₁) (aux_sym_10705 (h_step_16560 j) (h_step_47354 _))
      · exact (hx' l'').1
    have hP : aux_sym_9536 (G (G (G g))) E₁.y (aeval t₁ (f l)) :=
      (sz.2.1 E₁ (G (G g)) (Y.ι ⊕ Unit)).1 t₁ _ aux_sym_1270
        ⟨f l, 1, aux_lem_6966 (by omega) (aux_lem_26524 _ _), AuxNs509.aux_sym_413 _, by simp, by simp⟩
    have hPi := (sz.1 E₁ _ _ _ hP hP).2.2.2.1
    have aux_sym_10642 := MvpolyRingHomNs.aeval_eq_lem_158 z t₁ aux_sym_5955 ht₁ (f l)
    have aux_sym_6647 : aeval t₁ (f l) = 0 :=
      aux_eq_zero_lem_1432 z aux_sym_10642.1 (h_step_28830 _ _ h_step_2231 hPi) (by
        rw [aux_sym_10642.2, (hfx l (x l'')).1, ← aux_sym_2099]
        exact minpoly.aeval ℚ (x l''))
    have aux_sym_2511 := AuxNs509.aeval_eq_of_derivation_lem_3 (𝒯.D b) t₁ (f l)
    rw [aux_sym_6647, map_zero] at aux_sym_2511
    have h_step_8017 : ∀ i, 𝒯.D b (t₁ i) ∈ z.A ∧ z.val (𝒯.D b (t₁ i)) =
        Sum.elim (fun j => ((X.z.val (Y.D b (Y.w j)) : ℚ) : F)) (fun _ => z.val (𝒯.D b (x' l''))) i := by
      rintro (j | u)
      · change 𝒯.D b (algebraMap Y.K K₁ (Y.w j)) ∈ z.A ∧ z.val (𝒯.D b (algebraMap Y.K K₁ (Y.w j))) = _
        rw [hD]
        exact aux_sym_1515 _ (h_step_54880 b j)
      · exact ⟨h_step_10047 b l'', rfl⟩
    have h0 : z.val (∑ i, aeval t₁ (pderiv i (f l)) * 𝒯.D b (t₁ i)) =
        ∑ i, z.val (aeval t₁ (pderiv i (f l))) * z.val (𝒯.D b (t₁ i)) :=
      AuxNs509.sum_eq_lem_578 z _ _ (fun i => (MvpolyRingHomNs.aeval_eq_lem_158 z t₁ aux_sym_5955 ht₁ _).1) fun i => (h_step_8017 i).1
    rw [← aux_sym_2511, AuxNs1934.aux_sym_340.AuxNs6852.aux_sym_290] at h0
    simp only [fun i => (MvpolyRingHomNs.aeval_eq_lem_158 z t₁ aux_sym_5955 ht₁ (pderiv i (f l))).2, fun i => (h_step_8017 i).2,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, PUnit.default_eq_unit] at h0
    linear_combination -h0
  have aux_sym_6589 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (z.val (𝒯.D b (x' l))) = z.val (𝒯.D b (x' l')) := by
    intro φ l l' h b
    have aux_sym_2099 : minpoly ℚ (x l') = minpoly ℚ (x l) := by
      rw [← h]
      exact minpoly.algHom_eq φ.toRatAlgHom φ.injective (x l)
    refine AuxNs509.eq_of_mvpoly_ring_hom_lem_4 φ (f l) (fun j => X.z.val (Y.w j)) (fun j => X.z.val (Y.D b (Y.w j))) h
      (hrel b l l rfl) (hrel b l l' aux_sym_2099) ?_
    rw [(hfx l (x l')).2]
    exact hsep l _ (by rw [← aux_sym_2099]; exact minpoly.aeval ℚ (x l'))
  have hℓ : ∀ l b, x l * z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) := by
    intro l b
    have h := aux_sym_5417 (.inr b) l
    change z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) / z.val (x' l) at h
    rw [h, (hx' l).2]
    field_simp [hx0 l]
  have hu : (fun a l => (N : F) * ∑ b, (e a b : F) * (x l * z.val (𝒯.D b (x' l) / x' l))) =
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    funext a l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hℓ]
    push_cast
    ring
  have h_step_22265 : aux_sym_270 (aux_sym_127 E + J / (G^[3] g + 1) + 2 * N + card Φ) x
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    rw [← hu]
    exact h_step_41736
  have hM : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)).det ≠ 0 := by
    have h : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) = (Rat.castHom F).mapMatrix ((N : ℚ) • e) := by
      ext a b
      simp
    rw [h, ← RingHom.map_det, Matrix.det_smul]
    simp [aux_sym_6395, aux_sym_6804.ne']
  have h_step_15604 : card Φ ≤ G^[3] g := by rw [Fintype.card_coe]; exact h_step_52787
  have aux_sym_1276 := AuxNs509.aux_lem_208 hL hg' h_step_51193 h_step_15604
  have hA : ((g + 1) * (g + 2) : ℝ) * ((N + 1) * N + 2 * N + card Φ) ≤ J := by
    have h : (((g + 1) * (g + 2) * ((N + 1) * N + 2 * N + card Φ) : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast aux_sym_1276
    push_cast at h
    linarith
  have h_step_4520 := AuxNs509.aux_le_lem_2856 (J := J) (A := (N + 1) * N + 2 * N + card Φ) (g₂ := G^[3] g)
    (by have := hG.aux_le_lem_9459 3 g; omega) (by positivity) hA
  have h_step_42243 : aux_sym_127 E ≤ (N + 1) * N := AuxNs509.aux_sym_1658 N
  refine ⟨X.m + X.s, hL.le (i := 1) (by simp only [Function.iterate_one]; omega) (by norm_num),
    fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)), fun a => ?_, ?_, ?_, ?_⟩
  · exact AuxNs509.sum_lem_250 _ fun b => AuxNs509.aux_lem_31700 (htan (.inr b)) (by omega)
  · have h := AuxNs509.sum_of_matrix_det_lem_3 (g := g) (e := G' g) (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) hM h_step_26873
      (by omega) (hL.le h_step_27671 (by norm_num))
    simpa only [Matrix.of_apply, D', Sum.elim_inr] using h
  · exact AuxNs509.sum_of_ring_hom_lem_2 (fun a b => (N : ℚ) * e a b) aux_sym_6589
  · exact AuxNs509.aux_lem_30828 h_step_22265 (by linarith)

end aux_sym_5167.AuxNs436
