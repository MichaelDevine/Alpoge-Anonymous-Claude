import Proofs.WittSubspace.WittSubspaceNs940CoreArithmeticNs1198
import Foundations.WittJets.WittJetPolynomialsCoeffEqWitt
import Proofs.WittSubspace.WittSubspaceDegreeNs4WittEq98

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940

open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem witt_eq_lem_50 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (IsWittAbsLtPred p x₀ y) = IsWittAbsLtPred p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [IsWittAbsLtPred]
  · simp only [WittVector.map_coeff, IsWittAbsLtPred, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem coeff_eq_of_witt_lem_102 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem witt_eq_of_coeff_lem_20 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (IsWittAbsLtPred p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [IsWittAbsLtPred, h0]
  · simp [IsWittAbsLtPred, show k < m by omega, hy]

variable (p)

private theorem witt_subspace_eq_lem_2436 (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have matrix_linear_eq_lem_7668 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ matrix_linear_eq_lem_7668.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def wittMvpolyPolyDef_34 (i : Fin s) : WittVector p (MvPolynomial (primeDef_282 s m) L) :=
  IsWittAbsLtPred p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def wittMvpolyPolyDef_80 : WittVector p (MvPolynomial (primeDef_282 s m) L) :=
  IsWittAbsLtPred p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def mvpolyPolyDef_402 (i₀ : Fin s) (e' : ℕ) (measurableDef_2 : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (primeDef_282 s m) L :=
  if v.1 = i₀ then (wittMvpolyPolyDef_80 p L * wittMvpolyPolyDef_34 p L i₀ ^ e').coeff (v.2 + 1)
  else
    (wittMvpolyPolyDef_34 p L v.1 * (wittMvpolyPolyDef_34 p L i₀ ^ e') ^ (p ^ m - measurableDef_2 v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def mvpolyPolyDef_776 (w : σ → ℕ) : FilteredRingGrading (MvPolynomial σ R) where
  F r := mvpolyPolyDef_922 w (2 * r)
  one := by
    rw [mul_zero]
    exact (mvpolyPolyDef_166 (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ mvpolyPolyDef_922 w (2 * (x + y))
    rw [mul_add]
    exact (mvpolyPolyDef_166 (R := R) w).mul ha hb

private theorem mono_prop_lem_2 (w : σ → ℕ) :
    Monotone (mvpolyPolyDef_776 (R := R) w).F := fun _ _ h =>
  mvpoly_poly_mono_iff_lem (R := R) w (by omega)

private theorem witt_subspace_mem_of_mvpoly_poly_lem_112 {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ mvpolyPolyDef_922 w x) : map g P ∈ mvpolyPolyDef_922 w x :=
  (supp_iff_of_mvpoly_poly_lem w).2 fun b hb => (supp_iff_of_mvpoly_poly_lem w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_848 (i : Fin s) :
    WittSubspaceNs982 (mvpolyPolyDef_776 (R := L) (logDef_18 p (s := s) (m := m))) 0 m
      (wittMvpolyPolyDef_34 p L i) := by
  rintro (_ | j) hj
  · simp only [wittMvpolyPolyDef_34, IsWittAbsLtPred, WittVector.coeff_mk]
    exact (mvpolyPolyDef_166 (R := L) _).one
  · simp only [wittMvpolyPolyDef_34, IsWittAbsLtPred, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine mvpoly_poly_mono_iff_lem _ ?_ ((mvpolyPolyDef_166 _).mul
      (ExplicitBounds.witt_subspace_mem_lem_530 (mvpolyPolyDef_166 _) (mvpoly_poly_supp_mem_lem_4 _ (Sum.inr i)) _) (mvpoly_poly_supp_mem_lem_4 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [logDef_18, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_908 :
    LinearRecurrenceNs54 (mvpolyPolyDef_166 (R := L) (logDef_18 p (s := s) (m := m))) 1 m (wittMvpolyPolyDef_80 p L) := by
  rintro (_ | j) hj <;>
  · simp only [wittMvpolyPolyDef_80, IsWittAbsLtPred, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact mvpoly_poly_mono_iff_lem _ (le_of_eq (by simp [logDef_18])) (mvpoly_poly_supp_mem_lem_4 _ _)

private theorem witt_subspace_mem_of_mvpoly_poly_lem_100 [CharP (MvPolynomial (primeDef_282 s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (measurableDef_2 : Fin s → ℕ) (v : Fin s × Fin m) :
    mvpolyPolyDef_402 p L i₀ e' measurableDef_2 v ∈
      mvpolyPolyDef_922 (logDef_18 p (s := s) (m := m)) (3 * wittSubspaceDef_150 p v : ℕ) := by
  have hmono := mono_prop_lem_2 (R := L) (logDef_18 p (s := s) (m := m))
  have hε := WittSubspaceNs982.pow hmono (witt_subspace_prop_lem_848 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have core_arithmetic_eq_lem_15176 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold mvpolyPolyDef_402
  split_ifs
  · have h_mem_hyp_1632 : LinearRecurrenceNs54 (mvpolyPolyDef_166 (R := L) (logDef_18 p (s := s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (wittMvpolyPolyDef_34 p L i₀ ^ e') := fun j hj => by
      have h1 := WittSubspaceNs982.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        WittSubspaceNs982 (mvpolyPolyDef_776 (R := L) (logDef_18 p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact mvpoly_poly_mono_iff_lem _ (le_of_eq (by push_cast; ring)) h1
    refine mvpoly_poly_mono_iff_lem _ ?_ (LinearRecurrenceNs54.mul
        (fun j hj => witt_subspace_prop_lem_908 p L j (hj.trans hk)) h_mem_hyp_1632
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [wittSubspaceDef_150]
    push_cast
    nlinarith [mul_nonneg core_arithmetic_eq_lem_15176 hq]
  · have h1 := WittSubspaceNs982.mul hmono (witt_subspace_prop_lem_848 p L v.1)
      (WittSubspaceNs982.pow hmono hε (p ^ m - measurableDef_2 v.1)) ((v.2 : ℕ) + 1) hk
    refine mvpoly_poly_mono_iff_lem _ ?_ h1
    simp only [wittSubspaceDef_150]
    push_cast
    nlinarith [mul_nonneg core_arithmetic_eq_lem_15176 hq]

end Weights

theorem prime_prop_lem_38 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    IsWittSubspaceEqPred1196 p K := by
  intro p _ K _ _ h_eq_zero_hyp_4 h_step_hyp_46282 R _ _ s m W V q hqV hqW e i₀ N he h_dvd_hyp_110
  have h_step_hyp_260 := WittSubspaceDegreeNs4.submodule_coeff_mem_of_prime_lem p K s m R e i₀ q
  have h_step_hyp_5242 : PolynomialRingsNs1934 (wittSubspaceDef_150 p) W (prime_prop_lem_6 p R m e i₀ q) := h_step_hyp_260.1 W hqW
  have h_step_hyp_10174 : ∀ b, (prime_prop_lem_6 p R m e i₀ q).coeff b ∈ V := h_step_hyp_260.2.1 V hqV
  have h_step_hyp_49476 : PolynomialRingsNs1934 (IsWittPrimeMonoLePred p i₀) (min N W) (prime_prop_lem_6 p R m e i₀ q) := fun b hb => by
    refine le_min (h_dvd_hyp_110 b hb) (le_trans ?_ (h_step_hyp_5242 b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold IsWittPrimeMonoLePred wittSubspaceDef_150
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set measurableDef_2 : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := witt_subspace_eq_lem_2436 p m he
  have : CharP (MvPolynomial (primeDef_282 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (primeDef_282 s m) R :=
    fun v => map (algebraMap K R) (mvpolyPolyDef_402 p K i₀ e' measurableDef_2 v) with hG
  refine ⟨∑ b ∈ (prime_prop_lem_6 p R m e i₀ q).support, C ((prime_prop_lem_6 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : primeDef_282 s m) ^ (min N W - Finsupp.weight (IsWittPrimeMonoLePred p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have h_abs_hyp_36 : C ((prime_prop_lem_6 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : primeDef_282 s m) ^ (min N W - Finsupp.weight (IsWittPrimeMonoLePred p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((prime_prop_lem_6 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (IsWittPrimeMonoLePred p i₀) b) *
            ∏ v ∈ b.support, mvpolyPolyDef_402 p K i₀ e' measurableDef_2 v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [h_abs_hyp_36, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (h_step_hyp_10174 b)
  ·
    rw [← polynomial_rings_iff_of_mvpoly_poly_lem_32]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have mvpoly_poly_tot_deg_le_lem_206 := polynomial_rings_mem_of_mvpoly_poly_lem_104 (fun v => 3 * wittSubspaceDef_150 p v) (logDef_18 p) G
      (fun v => witt_subspace_mem_of_mvpoly_poly_lem_112 _ _ (witt_subspace_mem_of_mvpoly_poly_lem_100 p K i₀ e' measurableDef_2 v)) b
    have hX := ExplicitBounds.witt_subspace_mem_lem_530 (mvpolyPolyDef_166 (R := R) (logDef_18 p))
      (mvpoly_poly_supp_mem_lem_4 (R := R) (logDef_18 p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (IsWittPrimeMonoLePred p i₀) b)
    refine mvpoly_poly_mono_iff_lem _ ?_ ((mvpolyPolyDef_166 _).mul ((mvpolyPolyDef_166 _).mul
      (mvpoly_poly_supp_mem_lem_76 _ ((prime_prop_lem_6 p R m e i₀ q).coeff b)) hX) mvpoly_poly_tot_deg_le_lem_206)
    have h2 := h_step_hyp_5242 b hb
    have h3 : min N W - Finsupp.weight (IsWittPrimeMonoLePred p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * wittSubspaceDef_150 p v) b =
        3 * Finsupp.weight (wittSubspaceDef_150 p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show logDef_18 p (Sum.inl (none, 0) : primeDef_282 s m) = 1 by simp [logDef_18]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have core_arithmetic_eq_lem_1284 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have matrix_linear_eq_lem_7668 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, measurableDef_2 i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) matrix_linear_eq_lem_7668
      have h2 := Int.emod_nonneg (e i) matrix_linear_eq_lem_7668.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (primeDef_282 s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (logValue p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have core_arithmetic_le_lem_1142 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, witt_teichmuller_coeff_eq_lem_30, pow_zero, pow_one, core_arithmetic_eq_lem_1284]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [WittSubspaceNs1080.coeff_eq_of_witt_lem_10, core_arithmetic_le_lem_1142, one_pow]
    have h_le_hyp_6554 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [witt_teichmuller_coeff_eq_lem_30, pow_zero, pow_one, mul_comm, ha]
    have h_step_hyp_21172 : logValue p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [logValue]
    have h_step_hyp_98 : WittVector.truncate (m + 1) (WittVector.map φ (wittMvpolyPolyDef_80 p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [wittMvpolyPolyDef_80, witt_eq_lem_50]
      exact witt_eq_of_coeff_lem_20 _ _ u (by simp [hφ, logValue]) fun j => by
        simp [hφ, logValue]
    have h_eq_hyp_5220 : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (wittMvpolyPolyDef_34 p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [wittMvpolyPolyDef_34, witt_eq_lem_50]
      refine witt_eq_of_coeff_lem_20 _ _ (n i) (by rw [core_arithmetic_le_lem_1142, map_one]) fun j => ?_
      rw [hn, witt_teichmuller_coeff_eq_lem_30]
      simp [hφ, logValue]
    have h_step_hyp_30442 : ∀ v : Fin s × Fin m, φ (mvpolyPolyDef_402 p K i₀ e' measurableDef_2 v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - measurableDef_2 v.1)).coeff (v.2 + 1) := fun v => by
      unfold mvpolyPolyDef_402
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_witt_lem_102 ?_ v.2.isLt
        simp only [map_mul, map_pow, h_step_hyp_98, h_eq_hyp_5220]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (mvpolyPolyDef_402 p K i₀ e' measurableDef_2 v)
      else φ (mvpolyPolyDef_402 p K i₀ e' measurableDef_2 v) with hy
    have h_tendsto_hyp_40 : ∀ v, logValue p (m := m) u u' t (Sum.inl (none, 0)) ^ IsWittPrimeMonoLePred p i₀ v * y v =
        eval₂ f.toRingHom (logValue p u u' t) (G v) := fun v => by
      simp only [hG, hy, h_step_hyp_21172, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, IsWittPrimeMonoLePred, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, IsWittPrimeMonoLePred, pow_zero, one_mul]
        rfl
    have hH := h_step_hyp_46282 R A (Fin s × Fin m) (primeDef_282 s m) f.toRingHom (IsWittPrimeMonoLePred p i₀) (min N W)
      (prime_prop_lem_6 p R m e i₀ q) y G (logValue p u u' t) (Sum.inl (none, 0)) h_step_hyp_49476 h_tendsto_hyp_40
    rw [h_step_hyp_21172] at hH
    have h_step_hyp_31754 : eval₂ f.toRingHom y (prime_prop_lem_6 p R m e i₀ q) = _ :=
      h_step_hyp_260.2.2 A f.toRingHom y
    rw [← hH, h_step_hyp_31754]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (IsWittAbsLtPred p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine witt_eq_of_coeff_lem_20 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_le_hyp_6554, hε0, one_mul]
      · simp only [hy, h_step_hyp_30442, ↓reduceIte, mul_assoc, witt_teichmuller_coeff_eq_lem_30]
    have h_witt_ne_hyp : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (IsWittAbsLtPred p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - measurableDef_2 i')) := fun i' hi' => by
      refine witt_eq_of_coeff_lem_20 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, core_arithmetic_le_lem_1142, WittSubspaceNs1080.coeff_eq_of_witt_lem_10, hε0, one_pow, one_mul]
      · simp only [hy, h_step_hyp_30442, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((IsWittAbsLtPred p 1 fun j' => y (i₀, j')) ^ measurableDef_2 i *
          (if i = i₀ then 1 else IsWittAbsLtPred p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ measurableDef_2 i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, WittSubspaceNs1080.witt_eq_of_coeff_lem_10 (core_arithmetic_le_lem_1142 i) (e' * measurableDef_2 i), matrix_linear_eq_zero_lem_1192,
          ← WittSubspaceNs1080.witt_eq_of_coeff_lem_10 (core_arithmetic_le_lem_1142 i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, h_witt_ne_hyp i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ measurableDef_2 i *
              (n i * (n i₀ ^ e') ^ (p ^ m - measurableDef_2 i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ measurableDef_2 i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), witt_eq_of_coeff_lem_6 hε0, mul_one]
    have hN := h_eq_zero_hyp_4 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [witt_teichmuller_coeff_eq_lem_30, WittVector.mul_coeff_zero, witt_teichmuller_coeff_eq_lem_30, WittSubspaceNs1080.coeff_eq_of_witt_lem_10, h_le_hyp_6554]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * core_arithmetic_eq_lem_1284 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [witt_teichmuller_coeff_eq_lem_30, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ measurableDef_2 i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (coeff_eq_of_witt_lem_102 hT hk).symm

end ExplicitBounds.WittSubspaceNs940
