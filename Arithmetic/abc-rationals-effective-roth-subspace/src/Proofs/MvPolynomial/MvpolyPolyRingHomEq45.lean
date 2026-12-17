import Proofs.NumberField.NumberFieldMvpolyPoly113
import Proofs.MvPolynomial.MvpolyPolyRingHomEq48

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 aux_sym_5167.V.AuxNs5038.AuxNs609

namespace AuxNs2842

theorem mvpoly_aeval_eq_lem_47 {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem mvpoly_eq_lem_179 {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    aux_sym_6637 e v (MvPolynomial.C k * f) = (k : A) * aux_sym_6637 e v f := by
  unfold aux_sym_6637
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem mvpoly_sum_eq_lem_7 {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    aux_sym_6637 y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [aux_sym_2335.AuxNs609.AuxNs3907.sum_eq_of_mvpoly_lem_11]
  simp only [mvpoly_eq_lem_179, aux_sym_2335.AuxNs609.AuxNs3907.aux_eq_lem_2450]

theorem card_sum_eq_of_finset_lem_2 {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_eq_lem_20 {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end AuxNs2842

open AuxNs2842 in
theorem aux_lem_19020 : AuxNs2842 := by
  intro aux_sym_939 aux_sym_943 aux_sym_1280 h_step_51331 B c d n m Φ π z ξ hnB hc aux_sym_6395 hz hd v aux_sym_6589
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have h_step_35682 : 0 < B := by omega
  have h_step_30515 : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero h_step_30515.ne' (pow_ne_zero _ h_step_35682.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_step_25885 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, aux_sym_10622, hinj, hsplit⟩ := aux_sym_1280 (z 0) d h_step_25885 hd
  obtain ⟨zc, aux_sym_1439⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (aux_sym_10622 a) := ⟨_, rfl⟩
  have h_step_46895 : ∀ a, zc a = τ (aux_sym_10622 a) := fun a => by rw [aux_sym_1439]
  have h_step_26794 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_step_55097 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_step_55097, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_step_46895]
  have h_step_27487 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_26794]
    exact aux_sym_2335.AuxNs609.AuxNs3907.eval_prod_lem zc a
  have h_step_21401 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply aux_sym_2335.AuxNs609.AuxNs3907.eq_of_poly_eval_lem
    rw [← h_step_26794, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h_step_8510 using h_step_21401
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_step_27487 a)
  choose aux_sym_6384 h_step_13812 using hcz
  have h_step_38312 : Function.Injective zc := by rw [aux_sym_1439]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective aux_sym_6384 := fun a a' h => h_step_38312 (by rw [← h_step_13812, ← h_step_13812, h])
    simpa using Fintype.card_le_of_injective aux_sym_6384 this
  have h_step_33835 : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible h_step_25885).separable
  obtain ⟨R, hR⟩ := aux_sym_943 d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h_step_35660 : aux_sym_1606 zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_step_26794
  have h_step_3394 : aux_decl_325 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [aux_decl_325]
    rw [← h_step_26794, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_35704 : aux_decl_325 aux_sym_10622 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [aux_decl_325]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_23628 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h_step_8510]
  set w := NormedField.toAbsoluteValue ℂ with h_step_21501
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_step_6903 : AuxNs5212 w B (1 / B) := (aux_sym_939 B h_step_35682).1
  set Λ : ℝ := 1 / c with h_step_35466
  have hΛ : 0 ≤ Λ := by positivity
  have h_step_15914 : Λ < 1 := by rw [h_step_35466, div_lt_one (by linarith)]; exact hcR
  have h_step_2030 : ∀ i, w (aux_sym_6637 (aux_decl_325 zc) (aux_sym_1606 zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (aux_decl_325 zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := aux_sym_6589 i
    have e₁ : aux_sym_6637 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((aux_sym_6637 (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := aux_sym_2335.AuxNs609.AuxNs3907.eq_of_mvpoly_ring_hom_lem_25 (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            aux_sym_2335.AuxNs609.AuxNs3907.aeval_eq_of_mvpoly_lem_4 (Rat.castHom ℂ) _ (ξ i)
    rw [h_step_3394, h_step_35660, e₁, e₂, hw, hw, aux_sym_2335.AuxNs609.AuxNs3907.complex_norm_eq_lem,
        aux_sym_2335.AuxNs609.AuxNs3907.complex_norm_eq_lem]
    have h₂ : ((c : ℚ) : ℝ) * |((aux_sym_6637 (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_step_35466, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have h_step_23817 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with h_step_46293
    have aux_sym_6910 : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [h_step_46293, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have aux_sym_1515 : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [mvpoly_aeval_eq_lem_47, h_step_46293, ← card_sum_eq_of_finset_lem_2 S io zc]
      simp only [h_step_8510]
      exact hz.fibre a'
    have aux_sym_8854 : aux_sym_6637 zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [mvpoly_sum_eq_lem_7, h_step_46293, ← card_sum_eq_of_finset_lem_2 S io β]
    by_contra aux_sym_8036
    rw [← aux_sym_8854] at aux_sym_8036
    have h₁ := aux_sym_6395.2 lam aux_sym_6910 ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / aux_sym_6637 zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) h_step_6903 h_step_38312 hΛ h_step_2030
      (by rw [aux_sym_1515, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ aux_sym_8036, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h_step_35682.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have aux_sym_2720 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have aux_sym_6910 : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [mvpoly_aeval_eq_lem_47, sum_eq_lem_20, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← h_step_13812 a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (aux_sym_6384 a)
    have h₁ := aux_sym_6395.2 (fun b => if b = a then (1 : ℤ) else 0) aux_sym_6910 ℂ w
        (1 / B) Λ zc β _ h_step_6903 h_step_38312 hΛ h_step_2030 hle
    rw [mvpoly_sum_eq_lem_7, sum_eq_lem_20, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h_step_8510 0⟩
  have h_step_20846 : ∀ b, IsIntegral ℤ (aux_sym_10622 b) := by
    intro b
    have aux_sym_5944 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (aux_sym_10622 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact aux_sym_2335.AuxNs609.AuxNs3907.eval_prod_lem aux_sym_10622 b
    rw [hP, aux_sym_5944, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have h_step_3470 : AuxNs2405.polyPrimeComplexDef m (τ (aux_sym_10622 a₀)) := by rw [← h_step_46895, ha₀]; exact hz.radical
  have h_step_45134 : mvpolySumDef_33 B 1 ξ := ⟨aux_sym_6395.1, fun lam hl => aux_sym_6395.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := h_step_51331 B d m F Φ τ aux_sym_10622 R
      (fun i : Fin d => P.coeff i) v a₀ ξ h_step_33835 h_step_45134 hinj h_step_20846 h_step_3470 h_step_35704
    (hR F aux_sym_10622 hsplit) fun i => (aux_sym_6589 i).2
  have aux_sym_8794 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h_step_7875 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [aux_sym_8794, ← ha₀, h_step_46895]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, aux_sym_2335.AuxNs609.AuxNs3907.aeval_of_ring_hom_lem]
  have h_step_36744 : AuxNs2405.finsetSumDef_27 π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [aux_sym_8794, ← Finset.mul_sum, ← h_step_23628, h_step_23817 a', mul_zero]
  have h_step_54935 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have h_step_48542 : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [aux_sym_8794, norm_mul, Complex.norm_natCast, h_step_23628]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (aux_sym_2720 _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [h_step_35466]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr h_step_48542) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ h_step_7875 h_step_36744 h_step_54935
  rw [aux_sym_8794, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (h_step_27487 a)
  funext i
  have := congrFun h_step_35660 i
  rw [hβ₀, aux_sym_2335.AuxNs609.AuxNs3907.aux_eq_zero_lem_679, Pi.zero_apply] at this
  exact_mod_cast this.symm

end aux_sym_4781.aux_sym_2335.AuxStruct14
