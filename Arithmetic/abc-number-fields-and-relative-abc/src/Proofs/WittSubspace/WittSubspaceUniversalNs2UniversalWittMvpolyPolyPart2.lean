import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs1086Part2
import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWeightCoreArithmeticEq
import Foundations.WittJets.WittJetPolynomialsCoeffEqWitt

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceUniversalNs2
open MvPolynomial WittJetPolynomials Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def wittMvpolyPolyDef_90 (i : Fin s) : WittVector p (MvPolynomial (primeDef_180 s m) L) :=
  suppCoeffDef p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def wittMvpolyPolyDef_74 : WittVector p (MvPolynomial (primeDef_180 s m) L) :=
  suppCoeffDef p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def mvpolyPolyCoeffDef_46 (i₀ : Fin s) (e' : ℕ) (measurableDef_2 : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (primeDef_180 s m) L :=
  if v.1 = i₀ then (wittMvpolyPolyDef_74 p L * wittMvpolyPolyDef_90 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (wittMvpolyPolyDef_90 p L v.1 * (wittMvpolyPolyDef_90 p L i₀ ^ e') ^ (p ^ m - measurableDef_2 v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def mvpolyPolyDef_394 (w : σ → ℕ) : FilteredRingGrading (MvPolynomial σ R) where
  F r := mvpolyPolyDef_600 w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ mvpolyPolyDef_600 w (2 * 0)
    rw [mul_zero]
    exact (mvpolyPolyDef_1304 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ mvpolyPolyDef_600 w (2 * (x + y))
    rw [mul_add]
    exact (mvpolyPolyDef_1304 (R := R) w).mul ha hb

theorem witt_subspace_mem_of_mvpoly_poly_lem_70 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyPolyDef_394 (R := R) w).F r ↔ P ∈ mvpolyPolyDef_600 w (2 * r) := Iff.rfl

theorem mono_eq_lem_68 (w : σ → ℕ) : Monotone (mvpolyPolyDef_394 (R := R) w).F := fun _ _ h =>
  mvpoly_poly_mono_iff_lem_2 (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem witt_subspace_prop_lem_872 (i : Fin s) :
    WittSubspaceNs982 (mvpolyPolyDef_394 (R := L) (logDef_18 p (s := s) (m := m))) 0 m (wittMvpolyPolyDef_90 p L i) := by
  intro j hj
  rw [witt_subspace_mem_of_mvpoly_poly_lem_70]
  rcases j with _ | j
  · simp only [wittMvpolyPolyDef_90, suppCoeffDef, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one,
        mul_zero]
    exact (mvpolyPolyDef_1304 (R := L) _).one
  · simp only [wittMvpolyPolyDef_90, suppCoeffDef, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine mvpoly_poly_mono_iff_lem_2 _ ?_ ((mvpolyPolyDef_1304 _).mul
      (witt_subspace_mem_lem_530 (mvpolyPolyDef_1304 _) (mvpoly_poly_supp_mem_lem_96 _ (Sum.inr i)) _) (mvpoly_poly_supp_mem_lem_96 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [logDef_18, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem witt_mvpoly_poly_lt_lem_4 : LinearRecurrenceNs54 (mvpolyPolyDef_1304 (R := L) (logDef_18 p (s := s) (m := m))) 1 m (wittMvpolyPolyDef_74 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [wittMvpolyPolyDef_74, suppCoeffDef, WittVector.coeff_mk]
    refine mvpoly_poly_mono_iff_lem_2 _ (le_of_eq ?_) (mvpoly_poly_supp_mem_lem_96 _ _)
    simp [logDef_18]
  · simp only [wittMvpolyPolyDef_74, suppCoeffDef, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine mvpoly_poly_mono_iff_lem_2 _ (le_of_eq ?_) (mvpoly_poly_supp_mem_lem_96 _ _)
    simp [logDef_18]

theorem witt_subspace_mem_of_mvpoly_poly_lem_108 [CharP (MvPolynomial (primeDef_180 s m) L) p] (i₀ : Fin s) (e' : ℕ) (measurableDef_2 : Fin s → ℕ)
    (v : Fin s × Fin m) :
    mvpolyPolyCoeffDef_46 p L i₀ e' measurableDef_2 v ∈ mvpolyPolyDef_600 (logDef_18 p (s := s) (m := m)) ((3 * wittMvpolyPolyDef_78 p v : ℕ) : ℤ) := by
  have matrix_linear_eq_zero_lem_508 := mono_eq_lem_68 (R := L) (logDef_18 p (s := s) (m := m))
  have hε : WittSubspaceNs982 (mvpolyPolyDef_394 (R := L) (logDef_18 p (s := s) (m := m))) 0 m (wittMvpolyPolyDef_90 p L i₀ ^ e') :=
    WittSubspaceNs982.pow matrix_linear_eq_zero_lem_508 (witt_subspace_prop_lem_872 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have core_arithmetic_eq_lem_15176 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold mvpolyPolyCoeffDef_46
  split_ifs with h
  · have h_mem_hyp_1632 : LinearRecurrenceNs54 (mvpolyPolyDef_1304 (R := L) (logDef_18 p (s := s) (m := m)))
        ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (wittMvpolyPolyDef_90 p L i₀ ^ e') := by
      intro j hj
      have h1 := WittSubspaceNs982.toI matrix_linear_eq_zero_lem_508 (fun j' hj' => hε j' (hj'.trans hk) :
        WittSubspaceNs982 (mvpolyPolyDef_394 (R := L) (logDef_18 p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [witt_subspace_mem_of_mvpoly_poly_lem_70] at h1
      refine mvpoly_poly_mono_iff_lem_2 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : LinearRecurrenceNs54 (mvpolyPolyDef_1304 (R := L) (logDef_18 p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1)
        (wittMvpolyPolyDef_74 p L) :=
      fun j hj => witt_mvpoly_poly_lt_lem_4 p L j (hj.trans hk)
    refine mvpoly_poly_mono_iff_lem_2 _ ?_ (LinearRecurrenceNs54.mul hu h_mem_hyp_1632 ((v.2 : ℕ) + 1) le_rfl)
    simp only [wittMvpolyPolyDef_78]
    push_cast
    nlinarith [mul_nonneg core_arithmetic_eq_lem_15176 hq]
  · have h1 := WittSubspaceNs982.mul matrix_linear_eq_zero_lem_508 (witt_subspace_prop_lem_872 p L v.1) (WittSubspaceNs982.pow matrix_linear_eq_zero_lem_508 hε (p ^ m - measurableDef_2 v.1))
        ((v.2 : ℕ) + 1) hk
    rw [witt_subspace_mem_of_mvpoly_poly_lem_70] at h1
    refine mvpoly_poly_mono_iff_lem_2 _ ?_ h1
    simp only [wittMvpolyPolyDef_78]
    push_cast
    nlinarith [mul_nonneg core_arithmetic_eq_lem_15176 hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem witt_subspace_eq_lem_3462 (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have matrix_linear_eq_lem_7668 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ matrix_linear_eq_lem_7668.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem witt_subspace_le_lem_612 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (wittSubspaceDef_192 p i₀) b ≤ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold wittSubspaceDef_192 wittMvpolyPolyDef_78
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem witt_subspace_eq_lem_874 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * wittMvpolyPolyDef_78 p v) b = 3 * Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem witt_subspace_mem_of_mvpoly_poly_lem_112 {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ mvpolyPolyDef_600 w x) : map g P ∈ mvpolyPolyDef_600 w x :=
  (supp_iff_of_mvpoly_poly_lem_4 w).2 fun b hb => (supp_iff_of_mvpoly_poly_lem_4 w).1 h b (support_map_subset g P hb)

theorem coeff_eq_of_witt_lem_70 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem witt_eq_of_coeff_lem_12 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (suppCoeffDef p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [suppCoeffDef, h0]
  · simp only [suppCoeffDef, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceUniversalNs2

open MvPolynomial WittJetPolynomials Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceUniversalNs2 in
theorem Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_prop_lem_38 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittSubspaceEqPred1196 p K := by
  intro p _ K _ _
  unfold Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittSubspaceEqPred1196 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceUniversalNs2 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsSubmodulePropPred8
  intro h_eq_zero_hyp_4 h_step_hyp_46282 R _ _ s m W V q hqV hqW e i₀ N he h_dvd_hyp_110
  obtain ⟨hc1, norm_le_lem_26, hc3⟩ := Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_prop_lem_6 p K s m R e i₀ q
  have h_step_hyp_5242 : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) W (wittSubspaceDef_594 p R m e i₀ q) := hc1 W hqW
  have h_step_hyp_49476 : PolynomialRingsNs1934 (wittSubspaceDef_192 p i₀) (min N W) (wittSubspaceDef_594 p R m e i₀ q) := fun b hb =>
    le_min (h_dvd_hyp_110 b hb) ((witt_subspace_le_lem_612 p i₀ b).trans (h_step_hyp_5242 b hb))
  obtain ⟨measurableDef_2, het⟩ : ∃ measurableDef_2 : Fin s → ℕ, ∀ i, measurableDef_2 i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := witt_subspace_eq_lem_3462 p m (e i₀) he
  rw [← het] at matrix_linear_eq_zero_lem_1192
  haveI : CharP (MvPolynomial (primeDef_180 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (primeDef_180 s m) R,
      ∀ v, G v = map (algebraMap K R) (mvpolyPolyCoeffDef_46 p K i₀ e' measurableDef_2 v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (wittSubspaceDef_594 p R m e i₀ q).support, C ((wittSubspaceDef_594 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : primeDef_180 s m) ^ (min N W - Finsupp.weight (wittSubspaceDef_192 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have h_abs_hyp_36 : C ((wittSubspaceDef_594 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : primeDef_180 s m) ^ (min N W - Finsupp.weight (wittSubspaceDef_192 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((wittSubspaceDef_594 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : primeDef_180 s m) ^ (min N W - Finsupp.weight (wittSubspaceDef_192 p i₀) b) *
            ∏ v ∈ b.support, mvpolyPolyCoeffDef_46 p K i₀ e' measurableDef_2 v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [h_abs_hyp_36, coeff_C_mul, coeff_map, mul_comm ((wittSubspaceDef_594 p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (norm_le_lem_26 V hqV b)
  · rw [← witt_subspace_iff_of_mvpoly_poly_lem]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have h_measurable_hyp_90 : ∀ v, G v ∈ mvpolyPolyDef_600 (logDef_18 p (s := s) (m := m)) ((3 * wittMvpolyPolyDef_78 p v : ℕ) : ℤ) :=
        fun v => by
      rw [hG]
      exact witt_subspace_mem_of_mvpoly_poly_lem_112 (algebraMap K R) _ (witt_subspace_mem_of_mvpoly_poly_lem_108 p K i₀ e' measurableDef_2 v)
    have mvpoly_poly_tot_deg_le_lem_206 := witt_subspace_mem_of_mvpoly_poly_lem_110 (fun v => 3 * wittMvpolyPolyDef_78 p v) (logDef_18 p (s := s) (m := m)) G h_measurable_hyp_90 b
    have hX := witt_subspace_mem_lem_530 (mvpolyPolyDef_1304 (R := R) (logDef_18 p (s := s) (m := m)))
      (mvpoly_poly_supp_mem_lem_96 (R := R) (logDef_18 p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (wittSubspaceDef_192 p i₀) b)
    have h := (mvpolyPolyDef_1304 (R := R) _).mul ((mvpolyPolyDef_1304 (R := R) _).mul
      (mvpoly_poly_supp_mem_lem_88 (logDef_18 p (s := s) (m := m)) ((wittSubspaceDef_594 p R m e i₀ q).coeff b)) hX) mvpoly_poly_tot_deg_le_lem_206
    refine mvpoly_poly_mono_iff_lem_2 _ ?_ h
    have h2 := h_step_hyp_5242 b hb
    have h3 : min N W - Finsupp.weight (wittSubspaceDef_192 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : logDef_18 p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [logDef_18]
    rw [witt_subspace_eq_lem_874 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have core_arithmetic_eq_lem_1284 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have matrix_linear_eq_lem_7668 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, measurableDef_2 i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) matrix_linear_eq_lem_7668
      have h2 := Int.emod_nonneg (e i) matrix_linear_eq_lem_7668.ne'
      have h3 : ((measurableDef_2 i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (primeDef_180 s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (wittDef_70 p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have core_arithmetic_le_lem_1142 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, witt_teichmuller_coeff_eq_lem_30, pow_zero, pow_one, core_arithmetic_eq_lem_1284]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [WittSubspaceNs1080.coeff_eq_of_witt_lem_10, core_arithmetic_le_lem_1142, one_pow]
    have h_le_hyp_6554 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [witt_teichmuller_coeff_eq_lem_30, pow_zero, pow_one, mul_comm, ha]
    have h_step_hyp_21172 : wittDef_70 p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [wittDef_70]
    have h_step_hyp_98 : WittVector.truncate (m + 1) (WittVector.map φ (wittMvpolyPolyDef_74 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [wittMvpolyPolyDef_74, witt_eq_lem_98]
      refine witt_eq_of_coeff_lem_12 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [wittDef_70]
      · rw [hφ]; simp [wittDef_70]
    have h_eq_hyp_5220 : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (wittMvpolyPolyDef_90 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [wittMvpolyPolyDef_90, witt_eq_lem_98]
      refine witt_eq_of_coeff_lem_12 p _ _ (n i) ?_ fun j => ?_
      · rw [core_arithmetic_le_lem_1142, map_one]
      · rw [hn, witt_teichmuller_coeff_eq_lem_30, hφ]; simp [wittDef_70]
    have h_step_hyp_30442 : ∀ v : Fin s × Fin m, φ (mvpolyPolyCoeffDef_46 p K i₀ e' measurableDef_2 v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - measurableDef_2 v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold mvpolyPolyCoeffDef_46
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_witt_lem_70 p ?_ hk
        simp only [map_mul, map_pow, h_step_hyp_98, h_eq_hyp_5220]
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_witt_lem_70 p ?_ hk
        simp only [map_mul, map_pow, h_eq_hyp_5220]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (mvpolyPolyCoeffDef_46 p K i₀ e' measurableDef_2 v)
        else φ (mvpolyPolyCoeffDef_46 p K i₀ e' measurableDef_2 v) := ⟨_, fun _ => rfl⟩
    have h_step_hyp_25874 : ∀ v, eval₂ f.toRingHom (wittDef_70 p u u' t) (G v) = φ (mvpolyPolyCoeffDef_46 p K i₀ e' measurableDef_2 v) :=
        fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have h_tendsto_hyp_40 : ∀ v, wittDef_70 p (m := m) u u' t (Sum.inl (none, 0)) ^ wittSubspaceDef_192 p i₀ v * y v =
        eval₂ f.toRingHom (wittDef_70 p u u' t) (G v) := fun v => by
      rw [h_step_hyp_25874, h_step_hyp_21172, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, wittSubspaceDef_192, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, wittSubspaceDef_192, if_neg h, pow_zero, one_mul]
    have hH := h_step_hyp_46282 R A (Fin s × Fin m) (primeDef_180 s m) f.toRingHom (wittSubspaceDef_192 p i₀) (min N W)
      (wittSubspaceDef_594 p R m e i₀ q) y G (wittDef_70 p u u' t) (Sum.inl (none, 0)) h_step_hyp_49476 h_tendsto_hyp_40
    rw [h_step_hyp_21172] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c)
        (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (suppCoeffDef p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine witt_eq_of_coeff_lem_12 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_le_hyp_6554, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, h_step_hyp_30442, if_pos rfl, mul_assoc, witt_teichmuller_coeff_eq_lem_30]
    have h_witt_ne_hyp : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (suppCoeffDef p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - measurableDef_2 i')) := fun i' hi' => by
      refine witt_eq_of_coeff_lem_12 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, core_arithmetic_le_lem_1142, WittSubspaceNs1080.coeff_eq_of_witt_lem_10, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', h_step_hyp_30442, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((suppCoeffDef p 1 fun j' => y (i₀, j')) ^ measurableDef_2 i *
          (if i = i₀ then 1 else suppCoeffDef p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ measurableDef_2 i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((suppCoeffDef p 1 fun j' => y (i₀, j')) ^ measurableDef_2 i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ measurableDef_2 i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * measurableDef_2 i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul,
                  map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ measurableDef_2 i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [WittSubspaceNs1080.witt_eq_of_coeff_lem_10 (core_arithmetic_le_lem_1142 i₀) (e' * measurableDef_2 i₀), matrix_linear_eq_zero_lem_1192,
                  ← WittSubspaceNs1080.witt_eq_of_coeff_lem_10 (core_arithmetic_le_lem_1142 i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = measurableDef_2 i + (p ^ m - measurableDef_2 i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1)
              ((suppCoeffDef p 1 fun j' => y (i₀, j')) ^ measurableDef_2 i * suppCoeffDef p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ measurableDef_2 i *
                (n i * (n i₀ ^ e') ^ (p ^ m - measurableDef_2 i))) := by
              simp only [map_mul, map_pow, hV0, h_witt_ne_hyp i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ measurableDef_2 i * n i *
                (n i₀ ^ e') ^ (measurableDef_2 i + (p ^ m - measurableDef_2 i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1))
                  ((WittVector.teichmuller p a * u) ^ measurableDef_2 i * n i),
                witt_eq_of_coeff_lem_6 hε0, mul_one]
    have hN := h_eq_zero_hyp_4 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [witt_teichmuller_coeff_eq_lem_30, WittVector.mul_coeff_zero, witt_teichmuller_coeff_eq_lem_30, WittSubspaceNs1080.coeff_eq_of_witt_lem_10,
          h_le_hyp_6554] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * core_arithmetic_eq_lem_1284 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [witt_teichmuller_coeff_eq_lem_30, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ measurableDef_2 i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeff_eq_of_witt_lem_70 p hT hk).symm
