import Proofs.NumberField.NumberFieldMvpolyPoly119
import Proofs.Computability.ComputableLe8

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs3907

theorem aeval_eq_of_mvpoly_lem_4 {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eq_of_mvpoly_ring_hom_lem_25 {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : aux_sym_6637 (φ ∘ e) (φ ∘ v) f = φ (aux_sym_6637 e v f) := by
  simp only [aux_sym_6637, map_sum, map_mul, aeval_eq_of_mvpoly_lem_4, Function.comp_apply]

theorem aux_eq_lem_2450 {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    aux_sym_6637 e v (MvPolynomial.X j) = v j := by
  unfold aux_sym_6637
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem sum_eq_of_mvpoly_lem_11 {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : aux_sym_6637 e v (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_6637 e v (f i) := by
  simp only [aux_sym_6637, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem of_mvpoly_lem_156 {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : mvpolyPrimeAevalDef_13 M e v f) (hM : M' ∣ M) : mvpolyPrimeAevalDef_13 M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem aux_lem_14249 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.aux_le_lem_6 (i := 1) (show g + 2 ≤ G^[1] g from h.aux_le_lem_2123 g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.aux_sym_351 (h.aux_le_lem_55 h₁) (h.aux_sym_32 h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.aux_sym_117 (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem eq_of_poly_eval_lem {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem eval_prod_lem {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem aeval_of_ring_hom_lem {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem complex_norm_eq_lem (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem aux_eq_zero_lem_679 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : AuxNs609.aux_sym_1606 z 0 = 0 := by
  funext i
  simp [AuxNs609.aux_sym_1606]

end AuxNs3907

open AuxNs3907 in
theorem aux_lem_14611 : AuxNs609.AuxNs3907 := by
  intro aux_sym_8186 aux_sym_939 aux_sym_943 aux_sym_1280 G G' hG h_step_15020 h_step_51331 g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v aux_sym_6589
  set B := G (g + 2) with hB
  obtain ⟨h_step_50523, h_step_2064⟩ := aux_lem_14249 hG g
  have h_step_35682 : 0 < B := lt_of_lt_of_le (by omega) (hG.1.aux_le_lem_2123 (g + 2))
  have h_step_4990 : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.aux_le_lem_2123 (g + 2); omega) h_step_50523
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_step_25885 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, aux_sym_10622, hinj, hsplit⟩ := aux_sym_1280 (z 0) d h_step_25885 rfl
  obtain ⟨zc, aux_sym_1439⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (aux_sym_10622 a) := ⟨_, rfl⟩
  have h_step_46895 : ∀ a, zc a = τ (aux_sym_10622 a) := fun a => by rw [aux_sym_1439]
  have h_step_26794 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_step_55097 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_step_55097, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_step_46895]
  have h_step_27487 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_26794]
    exact eval_prod_lem zc a
  have h_step_21401 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply eq_of_poly_eval_lem
    rw [← h_step_26794, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h_step_8510 using h_step_21401
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_step_27487 a)
  choose aux_sym_6384 h_step_13812 using hcz
  have h_step_38312 : Function.Injective zc := by rw [aux_sym_1439]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective aux_sym_6384 := fun a a' h => h_step_38312 (by rw [← h_step_13812, ← h_step_13812, h])
    simpa using Fintype.card_le_of_injective aux_sym_6384 this
  have aux_sym_4448 : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible h_step_25885).separable
  obtain ⟨R, hR⟩ := aux_sym_943 d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h_step_35660 : AuxNs609.aux_sym_1606 zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_step_26794
  have h_step_3394 : AuxNs609.aux_decl_325 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [AuxNs609.aux_decl_325]
    rw [← h_step_26794, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_35704 : AuxNs609.aux_decl_325 aux_sym_10622 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [AuxNs609.aux_decl_325]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_step_23628 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h_step_8510]
  set w := NormedField.toAbsoluteValue ℂ with h_step_21501
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_step_6903 : AuxNs609.AuxNs5212 w B (1 / B) := (aux_sym_939 B h_step_35682).1
  set Λ : ℝ := 1 / G' g with h_step_35466
  have hΛ : 0 ≤ Λ := by positivity
  have h_step_15914 : Λ < 1 := by rw [h_step_35466, div_lt_one (by linarith)]; exact h_step_4990
  have h_step_2030 : ∀ f, aux_sym_388 B f →
      w (aux_sym_6637 (AuxNs609.aux_decl_325 zc) (AuxNs609.aux_sym_1606 zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (AuxNs609.aux_decl_325 zc) f) := by
    intro f hf
    have hf' : aux_sym_388 (G' g) f := (aux_sym_8186 (Fin d) (Fin d) B (G' g) f 0).1 h_step_50523 hf
    obtain ⟨h₁, -⟩ := aux_sym_6589 f hf'
    have e₁ : aux_sym_6637 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((aux_sym_6637 (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := eq_of_mvpoly_ring_hom_lem_25 (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            aeval_eq_of_mvpoly_lem_4 (Rat.castHom ℂ) _ f
    rw [h_step_3394, h_step_35660, e₁, e₂, hw, hw, complex_norm_eq_lem, complex_norm_eq_lem]
    have h₂ : ((G' g : ℚ) : ℝ) * |((aux_sym_6637 (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_step_35466, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have h_step_23817 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((aux_sym_8186 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (aux_sym_8186 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : aux_sym_388 (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (aux_sym_8186 (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have aux_sym_1515 : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, h_step_8510]
      exact hz.fibre a'
    have aux_sym_8854 : aux_sym_6637 zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [sum_eq_of_mvpoly_lem_11, aux_eq_lem_2450]
    by_contra aux_sym_8036
    rw [← aux_sym_8854] at aux_sym_8036
    have h₁ := h_step_15020 (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / aux_sym_6637 zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) aux_sym_4448 hx
          h_step_6903 h_step_38312 hΛ h_step_2030
      (by rw [aux_sym_1515, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ aux_sym_8036, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h_step_35682.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have aux_sym_2720 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : aux_sym_388 (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (aux_sym_8186 (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((aux_sym_8186 (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← h_step_13812 a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (aux_sym_6384 a)
    have h₁ := h_step_15020 (g + 2) d ℂ w (1 / B) Λ zc β _ _ aux_sym_4448 hX h_step_6903 h_step_38312 hΛ h_step_2030 hle
    rw [aux_eq_lem_2450, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h_step_8510 0⟩
  have h_step_20846 : ∀ b, IsIntegral ℤ (aux_sym_10622 b) := by
    intro b
    have aux_sym_5944 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (aux_sym_10622 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact eval_prod_lem aux_sym_10622 b
    rw [hP, aux_sym_5944, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have h_step_3470 : AuxNs2405.polyPrimeComplexDef m (τ (aux_sym_10622 a₀)) := by rw [← h_step_46895, ha₀]; exact hz.radical
  have h_step_9325 : ∀ f, aux_sym_388 B f → mvpolyPrimeAevalDef_13 (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    of_mvpoly_lem_156 (aux_sym_6589 f ((aux_sym_8186 (Fin d) (Fin d) _ _ f 0).1 h_step_50523 hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial h_step_50523))
  have hI := h_step_51331 (g + 2) d m F τ aux_sym_10622 R
      (fun i : Fin d => P.coeff i) v a₀ aux_sym_4448 hinj h_step_20846 h_step_3470 h_step_35704
    (hR F aux_sym_10622 hsplit) h_step_9325
  have aux_sym_8794 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h_step_7875 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [aux_sym_8794, ← ha₀, h_step_46895]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, aeval_of_ring_hom_lem]
  have h_step_36744 : AuxNs2405.finsetSumDef_27 π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [aux_sym_8794, ← Finset.mul_sum, ← h_step_23628, h_step_23817 a', mul_zero]
  have h_step_54935 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have h_step_48542 : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast h_step_2064
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [aux_sym_8794, norm_mul, Complex.norm_natCast, h_step_23628]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (aux_sym_2720 _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [h_step_35466]; ring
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
  rw [hβ₀, aux_eq_zero_lem_679, Pi.zero_apply] at this
  exact_mod_cast this.symm

end aux_sym_4781.aux_sym_2335.AuxNs609
