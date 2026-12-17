import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.MvPolynomial.MvpolyExpLogEq
import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_4157 (ht)
open Fintype (card)

namespace AuxNs2623

theorem aux_eq_lem_4364 (L : ℕ) : size (L + 2) = size L ^ 4 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem aux_le_lem_9932 {N : ℕ} (hN : 2 ≤ N) : N + N * (N + N * N) ≤ N ^ 4 := by
  have h1 : N * N ≥ 2 * N := by nlinarith
  have h2 : N * N * N ≥ 2 * (N * N) := by nlinarith
  have h3 : N * N * N * N ≥ 2 * (N * N * N) := by nlinarith
  have h4 : N ^ 4 = N * N * N * N := by ring
  nlinarith

theorem aux_eq_lem_13323 {x : ℚ} {n : ℕ} (h : x.den ∣ n) : ∃ m : ℤ, x * n = m := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩

theorem aux_le_lem_4416 {x : ℚ} {n : ℕ} {m : ℤ} (h : x * n = m) : m.natAbs ≤ x.num.natAbs * n := by
  have hden : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have hnum : |x| * x.den = |(x.num : ℚ)| := by
    rw [← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have hx : |x| ≤ |(x.num : ℚ)| := by
    rw [← hnum]; exact le_mul_of_one_le_right (abs_nonneg x) hden
  have hq : (m.natAbs : ℚ) ≤ (x.num.natAbs : ℚ) * n := by
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← h, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n)
  exact_mod_cast hq

theorem mvpoly_lem_117 {σ : Type} {X b : ℕ} (hb : 1 ≤ b) (m : ℤ) (hm : m.natAbs ≤ X ^ b) (i : σ) :
    aux_sym_270 X b (C m * MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    omega
  · refine (aux_sym_5167.aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_131 _ _).trans ?_
    rw [show (C m : MvPolynomial σ ℤ) = monomial 0 m from rfl,
      show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_10125, aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_10125]
    simpa using hm

theorem aux_lem_3544 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {X L D : ℕ} (hD : 0 < D)
    (hDX : D + 1 ≤ X ^ size L) : 𝒢.aux_sym_8954 X L (D : 𝒢.K)⁻¹ := by
  have h_step_41128 : (D : 𝒢.K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨𝒢.isLocal _ (natCast_mem _ D) ?_, ?_⟩
  · rw [aux_eq_lem_4]; exact Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨C (D : ℤ) * MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg (aeval fun _ : Option (Fin 𝒢.s) => (0 : ℚ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_C, totalDegree_X]; have := aux_le_lem_3984 L; omega
    · rw [totalDegree_one]; exact Nat.zero_le _
  · rw [sub_eq_add_neg]
    refine (aux_sym_5167.aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_32 _ _).trans ?_
    rw [aux_sym_5167.aux_sym_10678.AuxNs6472.eq_of_mvpoly_lem_133, aux_sym_5167.aux_sym_10678.AuxNs6472.mvpoly_eq_lem_190]
    refine le_trans (Nat.add_le_add_right ((mvpoly_lem_117 (X := D) le_rfl (D : ℤ) (by simp)
      (none : Option (Fin 𝒢.s))).2) 1) ?_
    simpa using hDX
  · simp [mul_inv_cancel₀ h_step_41128]

theorem aeval_eq_of_mvpoly_lem_60 {K γ ι : Type} [Field K] [CharZero K] (c : γ → ℚ) (y : ι → K) {D : ℕ} (hD : D ≠ 0)
    (m : γ → ℤ) (hm : ∀ k, c k * D = m k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 (algebraMap ℚ K ∘ c) y P = aeval (fun o : Option ι => o.elim (D : K)⁻¹ y)
      (aeval (Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)) P) := by
  have h_step_41128 : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have e : aux_sym_636 (algebraMap ℚ K ∘ c) y P = aeval (Sum.elim (algebraMap ℚ K ∘ c) y) P := by
    simp only [aux_sym_636, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  rw [e]
  change _ = aeval _ (bind₁ _ P)
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun v => ?_)
  rcases v with k | i
  · have h1 : algebraMap ℚ K (c k) = (m k : K) * (D : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h_step_41128]
      have h2 := congrArg (algebraMap ℚ K) (hm k)
      rwa [map_mul, map_natCast, map_intCast] at h2
    simp only [Sum.elim_inl, Function.comp_apply]
    rw [h1, map_mul, aeval_C, aeval_X]
    rfl
  · simp only [Sum.elim_inr]
    rw [aeval_X]
    rfl

theorem le_of_log_lem_69 {x : ℚ} {X N : ℕ} (hX : 1 ≤ X) (h : ht x ≤ N * Real.log X) :
    x.num.natAbs ≤ X ^ N ∧ x.den ≤ X ^ N := by
  have he : Real.exp (N * Real.log X) = (X : ℝ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < X by omega))]
  have hb := MvpolyExpNs.exp_le_lem_310 x h
  rw [he] at hb
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

theorem aux_le_lem_5045 {L t v : ℕ} (ht : 1000 ≤ t) (aux_sym_6589 : 1000 * t ≤ v) : L + 2 + (t + 1000) ≤ L + v := by
  have h1 : t + 1002 ≤ 1000 * t := by
    have : 2 * t ≤ 1000 * t := Nat.mul_le_mul_right t (by norm_num)
    linarith
  linarith

theorem aux_le_lem_8763 (L a : ℕ) : L + 2 + aux_sym_4185 (a + 1) 1 ≤ L + aux_sym_4185 a 2 := by
  have h1 : aux_sym_4185 (a + 1) 1 = 1000 * (a + 2) := by simp [aux_sym_4185]
  have h2 : aux_sym_4185 a 2 = 1000 * (a + 1) * (1000 * (a + 1)) := by simp [aux_sym_4185, sq]
  rw [h1, h2, show 1000 * (a + 2) = 1000 * (a + 1) + 1000 by ring]
  have aux_sym_799 : 1000 ≤ 1000 * (a + 1) := Nat.le_mul_of_pos_right 1000 (Nat.succ_pos a)
  exact aux_le_lem_5045 aux_sym_799 (Nat.mul_le_mul_right _ aux_sym_799)

end AuxNs2623

open AuxNs2623 in
theorem aux_lem_4743 : AuxNs2623 := by
  intro h_step_53332 F γ ι _ _ _ _ 𝒢 a X L c y P hs h_step_4123 hX hι hγ hc hy hP
  classical
  have hX1 : 1 ≤ X := by omega
  have hN2 : 2 ≤ size L := aux_le_lem_3984 L
  set N := size L with hN
  set D : ℕ := ∏ k, (c k).den
  have h_step_19598 : 0 < D := Finset.prod_pos fun k _ => (c k).den_pos
  have hnd : ∀ k, (c k).num.natAbs ≤ X ^ N ∧ (c k).den ≤ X ^ N := fun k => le_of_log_lem_69 hX1 (hc k)
  have h_step_19628 : D ≤ X ^ (N * N) := by
    calc D ≤ ∏ _k : γ, X ^ N := Finset.prod_le_prod fun k _ => (hnd k).2
      _ = (X ^ N) ^ card γ := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (X ^ N) ^ N := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hγ
      _ = X ^ (N * N) := by rw [← pow_mul]
  choose m hm using fun k => aux_eq_lem_13323
    (Finset.dvd_prod_of_mem (fun k => (c k).den) (Finset.mem_univ k) : (c k).den ∣ D)
  have h_step_30578 : ∀ k, (m k).natAbs ≤ X ^ (N + N * N) := fun k => by
    calc (m k).natAbs ≤ (c k).num.natAbs * D := aux_le_lem_4416 (hm k)
      _ ≤ X ^ N * X ^ (N * N) := Nat.mul_le_mul (hnd k).1 h_step_19628
      _ = X ^ (N + N * N) := by rw [pow_add]
  set Q : γ ⊕ ι → MvPolynomial (Option ι) ℤ :=
    Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)
  have hb : 1 ≤ N + N * N := by omega
  have hQs : ∀ v, aux_sym_270 X (N + N * N) (Q v) := by
    rintro (k | i)
    · exact mvpoly_lem_117 hb (m k) (h_step_30578 k) none
    · exact aux_lem_30828 hX1 le_rfl hb (mvpoly_lem_35 hX1 (some i))
  have hPs : aux_sym_270 X N P := ⟨hP.1, hP.2.trans (Nat.pow_le_pow_left hX N)⟩
  have hR : aux_sym_270 X (N + N * (N + N * N)) (aeval Q P) :=
    (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 (γ ⊕ ι) X N (N + N * N) P 0 hX).2.2.2.2.2 (Option ι) Q hPs hQs
  have hR' : aux_sym_270 X (size (L + 2)) (aeval Q P) :=
    aux_lem_30828 hX1 le_rfl (by rw [aux_eq_lem_4364, ← hN]; exact aux_le_lem_9932 hN2) hR
  have hDX : D + 1 ≤ X ^ size (L + 2) := by
    have h1 : X ^ (N * N) + 1 ≤ X ^ (N * N + 1) := by
      rw [pow_succ]
      have : 1 ≤ X ^ (N * N) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : N * N + 1 ≤ size (L + 2) := by
      rw [aux_eq_lem_4364, ← hN]
      have := aux_le_lem_9932 hN2
      nlinarith
    calc D + 1 ≤ X ^ (N * N) + 1 := Nat.add_le_add_right h_step_19628 1
      _ ≤ X ^ (N * N + 1) := h1
      _ ≤ X ^ size (L + 2) := Nat.pow_le_pow_right (by omega) h2
  have hw : ∀ o : Option ι, 𝒢.aux_sym_8954 X (L + 2) (o.elim (D : 𝒢.K)⁻¹ y) := by
    rintro (_ | i)
    · exact aux_lem_3544 𝒢 h_step_19598 hDX
    · exact 𝒢.aux_sym_8761 hX1 le_rfl (by omega) (hy i)
  have hcard : card (Option ι) ≤ 2 ^ (a + 1) := by
    rw [Fintype.card_option]
    have := @Nat.lt_two_pow_self (a + 1)
    omega
  have aux_sym_8159 := (h_step_53332 F 𝒢 (a + 1) X (L + 2)).2.2.2.1 (Option ι) (fun o => o.elim (D : 𝒢.K)⁻¹ y) (aeval Q P)
    (by omega) (by omega) hX hcard hw hR'
  rw [aeval_eq_of_mvpoly_lem_60 c y h_step_19598.ne' m hm P]
  refine 𝒢.aux_sym_8761 hX1 le_rfl ?_ aux_sym_8159
  exact aux_le_lem_8763 L a

end aux_sym_5167.V.AuxNs1303
