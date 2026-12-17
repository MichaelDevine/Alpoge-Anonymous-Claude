import Proofs.NumberField.NumberFieldMvpolyPoly112
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq21

section

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open MvPolynomial

namespace AuxNs2744

theorem coeff_lem_2 (f g : PowerSeries ℚ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f *
          PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeff_eq_lem_3 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff 1 (f ^ n) = n * PowerSeries.constantCoeff f ^ (n - 1) * PowerSeries.coeff
        1 f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_lem_2, ih, map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem aeval_lem_18 {σ : Type} (z : σ → PowerSeries ℚ) (Q : MvPolynomial σ ℤ) :
    PowerSeries.constantCoeff (aeval z Q) = aeval (fun l => PowerSeries.constantCoeff (z l)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem mvpoly_power_series_lem {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (Q : MvPolynomial σ ℤ) :
    PowerSeries.coeff 1 (aeval z Q) =
      ∑ l, aeval (fun l => PowerSeries.constantCoeff (z l)) (pderiv l Q) * PowerSeries.coeff 1
          (z l) := by
  induction Q using MvPolynomial.induction_on with
  | C k =>
    have hk : (algebraMap ℤ (PowerSeries ℚ)) k = PowerSeries.C (k : ℚ) := by simp
    rw [aeval_C, hk, PowerSeries.coeff_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, coeff_lem_2, hp, aeval_lem_18]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, apply_ite (aeval _), ite_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem power_series_coeff_of_mvpoly_lem {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (p : Polynomial (MvPolynomial σ ℤ)) (η : PowerSeries ℚ) :
    PowerSeries.coeff 1 (p.eval₂ (aeval z).toRingHom η) =
      p.sum (fun k e => PowerSeries.coeff 1 (aeval z e) * PowerSeries.constantCoeff η ^ k) +
        p.derivative.eval₂ (aeval fun l => PowerSeries.constantCoeff (z l)).toRingHom
          (PowerSeries.constantCoeff η) * PowerSeries.coeff 1 η := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (by simp)
      (by intros; simp [add_mul]), Polynomial.derivative_add, Polynomial.eval₂_add]
    ring
  | monomial n e =>
    rw [Polynomial.eval₂_monomial, Polynomial.sum_monomial_index _ _ (by simp),
        Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial, coeff_lem_2, coeff_eq_lem_3]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, map_pow,
        aeval_lem_18]
    ring

theorem power_series_coeff_ne_zero_of_poly_lem (Q : Polynomial (PowerSeries ℚ)) (hQ : Q ≠ 0)
    (π : PowerSeries ℚ)
    (hπ : π ≠ 0) (aux_sym_5293 : PowerSeries.constantCoeff π = 0) (h : Q.eval π = 0) :
    ∃ k, Q.coeff k ≠ 0 ∧ PowerSeries.constantCoeff (Q.coeff k) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · exact hk ▸ mt Polynomial.trailingCoeff_eq_zero.mp hQ
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : Q.coeff k = Q'.coeff 0 := by
    rw [hQ', Polynomial.coeff_X_pow_mul']
    simp
  have aux_sym_5102 : Q'.eval π = 0 := by
    rw [hQ', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hπ)
  have hcc : PowerSeries.constantCoeff (Q'.eval π) = 0 := by rw [aux_sym_5102, map_zero]
  rw [← Polynomial.eval₂_hom, aux_sym_5293, Polynomial.eval₂_at_zero] at hcc
  rw [hcoeff]
  exact hcc

variable {X b s r d : ℕ} {a : Fin d → ℚ}

theorem alg_hom_coeff_eq_lem_8 (n : ℕ) (k : ℤ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (algebraMap ℤ (PowerSeries ℚ) k * f) = k * PowerSeries.coeff n f := by
  rw [show algebraMap ℤ (PowerSeries ℚ) k = PowerSeries.C (k : ℚ) by simp, PowerSeries.coeff_C_mul]

def aux_sym_215 (S : aux_sym_8528.AuxNs343 X b s r a) (e : Fin s → ℚ) (j : Fin s) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then S.aux_sym_313 j else if n = 1 then e j else 0

theorem power_series_eq_lem_34 (S : aux_sym_8528.AuxNs343 X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.constantCoeff (aux_sym_215 S e j) = S.aux_sym_313 j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, aux_sym_215, PowerSeries.coeff_mk]
  simp

theorem power_series_coeff_eq_lem_9 (S : aux_sym_8528.AuxNs343 X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.coeff 1 (aux_sym_215 S e j) = e j := by
  simp [aux_sym_215, PowerSeries.coeff_mk]

def aux_sym_198 (S : aux_sym_8528.AuxNs343 X b s r a) (l : Fin d) : MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ j, C (S.right l (.inl j) * S.scale) * MvPolynomial.X (.inl j) + ∑ i,
      C (S.right l (.inr i)) * MvPolynomial.X (.inr i)

theorem power_series_coeff_lem_6 (S : aux_sym_8528.AuxNs343 X b s r a) (z : Fin s ⊕ Fin r → PowerSeries ℚ) (l :
    Fin d)
    (n : ℕ) :
    PowerSeries.coeff n (aeval z (aux_sym_198 S l)) =
      ∑ j, (S.right l (.inl j) * S.scale : ℚ) * PowerSeries.coeff n (z (.inl j)) +
        ∑ i, (S.right l (.inr i) : ℚ) * PowerSeries.coeff n (z (.inr i)) := by
  simp only [aux_sym_198, map_add, map_sum, map_mul, aeval_X, aeval_C]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [← map_mul, alg_hom_coeff_eq_lem_8]
    push_cast
    ring
  · rw [alg_hom_coeff_eq_lem_8]

theorem sum_eq_lem_18 (S : aux_sym_8528.AuxNs343 X b s r a) (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ k, (S.left m k : ℚ) * a k = a l := by
  have h := congrFun (congrFun S.inv.2.1 l)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ m, (S.right l m : ℚ) * ((S.left m k : ℚ) * a k) =
      (if l = k then 1 else 0) * a k := by
    intro k
    have hk := h k
    rw [Matrix.mul_apply, Matrix.one_apply] at hk
    have hq := congrArg (fun x : ℤ => (x : ℚ)) hk
    push_cast at hq
    rw [← hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp [hk]

theorem mvpoly_le_lem_211 (S : aux_sym_8528.AuxNs343 X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) (l :
    Fin d) :
    (aux_sym_198 S l).totalDegree ≤ 1 ∧ aux_sym_4781.mvpolyCoeffSumDef_18 (aux_sym_198 S l) ≤ X ^ (3 * b) := by
  have hX1 : 1 ≤ X := by omega
  have h_step_17414 : d ≤ X ^ b := hdb.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))
  have h_step_12338 : ∀ (k : ℤ) (v : Fin s ⊕ Fin r),
      (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ).totalDegree ≤ 1 ∧
          aux_sym_4781.mvpolyCoeffSumDef_18 (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ) = k.natAbs := by
    intro k v
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [totalDegree_C, totalDegree_X]
    · rw [C_mul_X_eq_monomial, AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.aux_lem_10125]
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => (h_step_12338 _ _).1)
  · have hpos : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    unfold aux_sym_198
    refine (AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.le_of_mvpoly_lem_32 _ _).trans
      ((add_le_add (AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.sum_le_of_mvpoly_finset_lem_16 _ _)
          (AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.sum_le_of_mvpoly_finset_lem_16 _ _)).trans ?_)
    refine (add_le_add (Finset.sum_le_sum fun j _ => (?_ : _ ≤ X ^ b * X ^ b))
      (Finset.sum_le_sum fun i _ => (?_ : _ ≤ X ^ b * X ^ b))).trans ?_
    · rw [(h_step_12338 _ _).2, Int.natAbs_mul]
      exact Nat.mul_le_mul (S.inv.2.2.2 l _) S.fld_286.2
    · rw [(h_step_12338 _ _).2]
      exact (S.inv.2.2.2 l _).trans (Nat.le_mul_of_pos_right _ hpos)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc s * (X ^ b * X ^ b) + r * (X ^ b * X ^ b) = d * (X ^ b * X ^ b) := by rw [← hsr, add_mul]
        _ ≤ X ^ b * (X ^ b * X ^ b) := Nat.mul_le_mul_right _ h_step_17414
        _ = X ^ (3 * b) := by ring

def lift (S : aux_sym_8528.AuxNs343 X b s r a) (c : ℕ) (ξ : MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ ξ.support, C (ξ.coeff m * S.scale ^ (c - m.sum fun _ e => e)) * ∏ l ∈ m.support,
      aux_sym_198 S l ^ m l

theorem aeval_eq_of_mvpoly_lem_207 (S : aux_sym_8528.AuxNs343 X b s r a) {c : ℕ} {ξ : MvPolynomial (Fin d) ℤ}
    (hξ : ξ.totalDegree ≤ c)
    (z : Fin s ⊕ Fin r → PowerSeries ℚ) (γ : Fin d → PowerSeries ℚ)
    (hγ : ∀ l, aeval z (aux_sym_198 S l) = S.scale * γ l) :
    aeval z (lift S c ξ) = (S.scale : PowerSeries ℚ) ^ c * aeval γ ξ := by
  rw [lift, aeval_def γ, eval₂_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : (m.sum fun _ e => e) ≤ c := (le_totalDegree hm).trans hξ
  have aux_sym_5406 : (S.scale : PowerSeries ℚ) ^ (c - m.sum fun _ e => e) *
      (S.scale : PowerSeries ℚ) ^ (∑ l ∈ m.support, m l) = (S.scale : PowerSeries ℚ) ^ c := by
    rw [← pow_add]
    exact congrArg _ (Nat.sub_add_cancel aux_sym_8921)
  simp only [map_mul, map_prod, map_pow, map_intCast, hγ, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [← aux_sym_5406]
  ring

theorem aux_lem_303 (S : aux_sym_8528.AuxNs343 X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) {c :
    ℕ}
    {ξ : MvPolynomial (Fin d) ℤ} (hξ : aux_sym_8528.aux_sym_270 2 c ξ) : aux_sym_8528.aux_sym_270 X (c + 4 * b * c +
        b) (lift S c ξ) := by
  have hX1 : 1 ≤ X := by omega
  have aux_sym_8921 : ∀ m ∈ ξ.support, ∑ l ∈ m.support, m l ≤ c :=
      fun m hm => (le_totalDegree hm).trans hξ.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun m hm => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
        (le_trans ?_ (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
    refine (Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (mvpoly_le_lem_211 S hX hsr hdb l).1)).trans ?_
    simpa using aux_sym_8921 m hm
  · calc aux_sym_4781.mvpolyCoeffSumDef_18 (lift S c ξ)
        ≤ ∑ m ∈ ξ.support, (ξ.coeff m).natAbs * (X ^ (b * c) * X ^ (3 * b * c)) := by
          refine (AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.sum_le_of_mvpoly_finset_lem_16 _ _).trans
              (Finset.sum_le_sum fun m hm => ?_)
          refine (AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.le_of_mvpoly_lem_131 _ _).trans ?_
          rw [C_apply, AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.aux_lem_10125, Int.natAbs_mul,
              Int.natAbs_pow, mul_assoc]
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
          · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (X ^ b) ^ c :=
                  (Nat.pow_le_pow_left S.fld_286.2 _).trans
                    (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (Nat.sub_le _ _))
              _ = X ^ (b * c) := (pow_mul _ _ _).symm
          · refine (AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_
            calc ∏ l ∈ m.support, aux_sym_4781.mvpolyCoeffSumDef_18 (aux_sym_198 S l ^ m l) ≤ ∏ l ∈ m.support, X ^ (3 * b * m
                  l) :=
                  Finset.prod_le_prod
                      fun l _ => (AuxNs3157.MvpolyFinsetNs6.MvpolyFinsetNs11.le_of_mvpoly_lem_84 _
                          _).trans
                    ((Nat.pow_le_pow_left (mvpoly_le_lem_211 S hX hsr hdb l).2 _).trans
                        (pow_mul _ _ _).symm.le)
              _ = X ^ (3 * b * ∑ l ∈ m.support, m l) := by
                  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
              _ ≤ X ^ (3 * b * c) := Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left _ (aux_sym_8921 m hm))
      _ = aux_sym_4781.mvpolyCoeffSumDef_18 ξ * (X ^ (b * c) * X ^ (3 * b * c)) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ c * (X ^ (b * c) * X ^ (3 * b * c)) :=
          Nat.mul_le_mul_right _ (hξ.2.trans (Nat.pow_le_pow_left hX c))
      _ ≤ X ^ (c + 4 * b * c + b) := by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right hX1 (by nlinarith)

theorem aux_lem_30828 {σ : Type} {Y b b' : ℕ} (hY : 1 ≤ Y) (h : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : aux_sym_8528.aux_sym_270 Y b P) :
    aux_sym_8528.aux_sym_270 Y b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hY h)⟩

theorem power_series_coeff_eq_of_aeval_lem (S : aux_sym_8528.AuxNs343 X b s r a) (w : Fin s → Fin r → ℚ) (aux_sym_8119 : AuxNs3913 S w)
    (e : Fin s → ℚ)
    (i : Fin r) {η : PowerSeries ℚ} (hη : (S.eqn i).eval₂ (aeval (aux_sym_215 S e)).toRingHom η = 0)
    (h_step_29796 : PowerSeries.constantCoeff η = aux_sym_530 S i) :
    PowerSeries.coeff 1 η = ∑ j, e j * w j i := by
  have h1 := congrArg (PowerSeries.coeff 1) hη
  rw [power_series_coeff_of_mvpoly_lem, map_zero, h_step_29796] at h1
  simp only [power_series_eq_lem_34, mvpoly_power_series_lem, power_series_coeff_eq_lem_9] at h1
  obtain ⟨hD, hw⟩ := aux_sym_8119 i
  set D := (S.eqn i).derivative.eval₂ (aeval S.aux_sym_313).toRingHom (aux_sym_530 S i) with h_step_7547
  have hsum : (S.eqn i).sum (fun k P => (∑ j, aeval S.aux_sym_313 (pderiv j P) * e j) * aux_sym_530 S
      i ^ k) = -(D * ∑ j, e j * w j i) := by
    have hswap : (S.eqn i).sum (fun k P =>
        (∑ j, aeval S.aux_sym_313 (pderiv j P) * e j) * aux_sym_530 S i ^ k) = ∑ j,
            e j * (S.eqn i).sum (fun k P => aeval S.aux_sym_313 (pderiv j P) * aux_sym_530 S i ^ k) := by
      simp only [Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination e j * hw j
  rw [hsum] at h1
  have aux_sym_6647 : D * (PowerSeries.coeff 1 η - ∑ j, e j * w j i) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp aux_sym_6647).resolve_left hD)

end AuxNs2744

open AuxNs2744 in
theorem aux_lem_28302 : AuxNs2744 := by
  intro aux_sym_5102 aux_sym_1515 X b c s r d N a S w ξ hX hsr hdb aux_sym_8119 hξ
  by_cases hrel : aux_sym_8528.mvpolyDef_257 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.aux_sym_313
  · exact Or.inl hrel
  refine Or.inr fun e => ?_
  have hX1 : 1 ≤ X := by omega
  have hlift : ∀ i, ∃ η : PowerSeries ℚ, (S.eqn i).eval₂ (aeval (aux_sym_215 S e)).toRingHom η = 0 ∧
      PowerSeries.constantCoeff η = aux_sym_530 S i := by
    intro i
    have aux_sym_5060 : ((S.eqn i).map (aeval (aux_sym_215 S e)).toRingHom).map PowerSeries.constantCoeff =
        (S.eqn i).map (aeval S.aux_sym_313).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact MvPolynomial.ringHom_ext (fun k => by simp) (fun j => by simp [power_series_eq_lem_34])
    obtain ⟨η, h0, hc⟩ := aux_sym_5102 ℚ ((S.eqn i).map (aeval (aux_sym_215 S e)).toRingHom) (aux_sym_530 S i)
      (by rw [aux_sym_5060, Polynomial.eval_map]; exact (S.poly_fld_5 i).2.2)
      (by rw [aux_sym_5060, Polynomial.derivative_map, Polynomial.eval_map]; exact (aux_sym_8119 i).1)
    exact ⟨η, by rwa [Polynomial.eval_map] at h0, hc⟩
  choose η hη h_step_29796 using hlift
  have h_step_21851 : ∀ i, PowerSeries.coeff 1 (η i) = ∑ j, e j * w j i :=
      fun i => power_series_coeff_eq_of_aeval_lem S w aux_sym_8119 e i (hη i) (h_step_29796 i)
  set z : Fin s ⊕ Fin r → PowerSeries ℚ := Sum.elim (aux_sym_215 S e) η with hz
  set γ : Fin d → PowerSeries ℚ := fun l =>
      PowerSeries.C ((S.scale : ℚ)⁻¹) * aeval z (aux_sym_198 S l) with hγ
  have aux_sym_3318 : (S.scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr S.fld_286.1
  have h_step_22971 : (S.scale : PowerSeries ℚ) = PowerSeries.C (S.scale : ℚ) := by simp
  have aux_sym_4336 : ∀ l, aeval z (aux_sym_198 S l) = (S.scale : PowerSeries ℚ) * γ l := by
    intro l
    simp only [hγ, ← mul_assoc]
    rw [h_step_22971, ← map_mul, mul_inv_cancel₀ aux_sym_3318, map_one, one_mul]
  have hcoeff : ∀ n l, PowerSeries.coeff n (γ l) =
      (S.scale : ℚ)⁻¹ * PowerSeries.coeff n (aeval z (aux_sym_198 S l)) :=
    fun n l => PowerSeries.coeff_C_mul _ _ _
  have h_step_29846 : ∀ l, PowerSeries.coeff 0 (γ l) = a l := by
    intro l
    rw [hcoeff, power_series_coeff_lem_6]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      power_series_eq_lem_34, h_step_29796, aux_sym_530, aux_sym_8528.AuxNs343.aux_sym_313]
    rw [← sum_eq_lem_18 S l, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> field_simp
  have h_step_33313 : ∀ l, PowerSeries.coeff 1 (γ l) = ∑ j, e j * Matrix.of (sumDef_202 S w) j l := by
    intro l
    rw [hcoeff, power_series_coeff_lem_6]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, power_series_coeff_eq_lem_9, h_step_21851, Matrix.of_apply, sumDef_202]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by field_simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  refine ⟨γ, fun l => ⟨h_step_29846 l, h_step_33313 l⟩, fun j hj => ?_⟩
  by_contra aux_sym_8036
  have hG : ∀ i, (S.eqn i).Monic ∧ aux_sym_8528.AuxNs6277 X (c + 4 * b * c + b) (S.eqn i) := fun i =>
    ⟨(S.poly_fld_5 i).1, (S.poly_fld_5 i).2.1.1.trans (by omega),
      fun k => aux_lem_30828 hX1 (by omega) ((S.poly_fld_5 i).2.1.2 k)⟩
  obtain ⟨R, h_step_51115, hRs, hR⟩ := aux_sym_1515 X (c + 4 * b * c + b) s r S.eqn (lift S c (ξ j)) hX hG
    (AuxNs2744.aux_lem_303 S hX hsr hdb (hξ j))
  have hπ : aeval z (lift S c (ξ j)) = (S.scale : PowerSeries ℚ) ^ c * aeval γ (ξ j) :=
    aeval_eq_of_mvpoly_lem_207 S (hξ j).1 z γ aux_sym_4336
  have h_step_51478 : (S.scale : PowerSeries ℚ) ≠ 0 := by
    rw [h_step_22971]
    exact fun h => aux_sym_3318 (by simpa using congrArg PowerSeries.constantCoeff h)
  have h_step_23098 : aeval z (lift S c (ξ j)) ≠ 0 := by
    rw [hπ]
    exact mul_ne_zero (pow_ne_zero _ h_step_51478) aux_sym_8036
  have aux_sym_5293 : PowerSeries.constantCoeff (aeval z (lift S c (ξ j))) = 0 := by
    have ha : (fun l => PowerSeries.constantCoeff (γ l)) = a :=
      funext fun l => by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_29846]
    rw [hπ, map_mul, aeval_lem_18, ha, hj, mul_zero]
  obtain ⟨k, hk, aux_sym_6142⟩ := power_series_coeff_ne_zero_of_poly_lem (R.map (aeval (aux_sym_215 S e)).toRingHom)
    (h_step_51115.map _).ne_zero _ h_step_23098 aux_sym_5293 (by
      rw [Polynomial.eval_map]
      convert hR (PowerSeries ℚ) (aux_sym_215 S e) η (by convert hη; exact Subsingleton.elim _ _) <;>
        exact Subsingleton.elim _ _)
  rw [Polynomial.coeff_map] at hk aux_sym_6142
  refine hrel ⟨R.coeff k, fun h0 => hk (by rw [h0, map_zero]), aux_lem_30828 hX1 ?_ (hRs.2 k), ?_⟩
  · have hrd : r + 1 ≤ d + 1 := by omega
    have hbase : c + 4 * b * c + b + 2 ≤ 4 * (c + 1) * (b + 1) := by nlinarith
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by norm_num) hrd))
  · have hcc := aeval_lem_18 (aux_sym_215 S e) (R.coeff k)
    simp only [power_series_eq_lem_34] at hcc
    rw [← hcc]
    exact aux_sym_6142

end aux_sym_4781.aux_sym_9190.AuxNs4048
