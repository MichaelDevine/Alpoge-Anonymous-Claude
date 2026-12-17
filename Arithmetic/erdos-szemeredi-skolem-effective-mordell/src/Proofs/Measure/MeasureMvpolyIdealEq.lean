module
public import Proofs.Derivation.DerivationMatrixDet
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype Complex
open scoped Nat

variable {g M : ℕ}

private theorem exp_eq_lem_35 {M : ℕ} (hM : 0 < M) : auxDef_11426 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem exp_eq_lem_42 {M : ℕ} (hM : 0 < M) (n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n = exp (2 * Real.pi * I / M) ^ (n % M) := by
  refine pow_eq_pow_mod n ?_
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem alg_hom_complex_lem_7 (T : AuxNs4691 g M) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 T.root) =
      algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M) := by
  rw [AuxNs4691.alg_hom_eq_of_mvpoly_lem_21, T.alg_hom_complex_fld_2,
    show algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M) =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) from rfl,
    alg_hom_eq_lem_377, AlgHom.commutes]

theorem AuxNs4691.alg_hom_complex_lem_13 (T : AuxNs4691 g M) (hM : 0 < M) (n : ℕ) :
    algebraMap ℂ (auxDef_9557 g) (exp (2 * Real.pi * I / M) ^ n) =
      algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.root ^ (8 * M * (n % M)))) := by
  rw [exp_eq_lem_42 hM, ← exp_eq_lem_35 hM, ← pow_mul]
  simp only [map_pow, alg_hom_complex_lem_7]

theorem AuxNs4691.alg_hom_eq_lem_77 (T : AuxNs4691 g M) (E : Fin g → aux_sym_10374 g M) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.D E)) = T.c * algHomComplexDef_19 g (matrixDetDef_33 M E) := by
  rw [AuxNs4691.alg_hom_eq_of_mvpoly_lem_21, T.alg_hom_fld_6, alg_hom_eq_lem_175]

theorem alg_hom_sum_of_measure_lem (T : AuxNs4691 g M) {N : ℕ} {k : Fin T.r}
    (P : AuxNs1344 (T.auxDef_8912 N k) (aux_sym_10374 g M) g (algHomDef_256 (g := g) M))
    (hPc : P.fld_1612 = auxDef_640 M) (h_step_22719 : P.volume = auxDef_5615 g T.c) (E : Fin g → aux_sym_10374 g M)
    (j : Fin g) (e : aux_sym_10374 g M) :
    ∑ l, P.aux_sym_9082 E j l * auxDef_640 M e l =
      algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.D (Function.update E j e))) := by
  have h := P.alg_hom_sum_eq_lem_12 E j e
  rw [hPc] at h
  rw [h, P.alg_hom_fld_9, h_step_22719, hPc, matrix_det_eq_lem_34, AuxNs4691.alg_hom_eq_lem_77]

theorem sum_of_deriv_lem (T : AuxNs4691 g M) {N : ℕ} {k : Fin T.r}
    (P : AuxNs1344 (T.auxDef_8912 N k) (aux_sym_10374 g M) g (algHomDef_256 (g := g) M))
    (h_step_28935 : ∀ j f, P.deriv j f = derivationComplexDef_9 j f) (E : Fin g → aux_sym_10374 g M) (j : Fin g)
    (a b : aux_sym_10374 g M) :
    algHomDef_256 M b * P.field E j (algHomDef_256 M a) - algHomDef_256 M a * P.field E j (algHomDef_256 M b) =
      ∑ l, P.aux_sym_9082 E j l * (algHomDef_256 M b * derivationComplexDef_9 l (algHomDef_256 M a) -
        algHomDef_256 M a * derivationComplexDef_9 l (algHomDef_256 M b)) := by
  simp [AuxNs1344.field, Finset.mul_sum, ← Finset.sum_sub_distrib, h_step_28935]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem alg_hom_sum_exists_of_measure_lem (T : AuxNs4691 g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} {k : Fin T.r}
    (P : AuxNs1344 (T.auxDef_8912 N k) (aux_sym_10374 g M) g (algHomDef_256 (g := g) M))
    (h_step_28935 : ∀ j f, P.deriv j f = derivationComplexDef_9 j f) (hPc : P.fld_1612 = auxDef_640 M)
    (h_step_22719 : P.volume = auxDef_5615 g T.c) (E : Fin g → aux_sym_10374 g M) (j : Fin g) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ (q : auxDef_3868 g → auxDef_9467 g M) (n : auxDef_3868 g → ℕ),
      (2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
          (algHomDef_256 M b * P.field E j (algHomDef_256 M a) -
            algHomDef_256 M a * P.field E j (algHomDef_256 M b)) =
        ∑ p, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.aux_sym_7857.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            algHomDef_256 M (q p).1 * algHomDef_256 M (q p).2.1 := by
  obtain ⟨q, n, hw⟩ := alg_hom_complex_exists_lem_2 hM h2 h
  refine ⟨q, n, ?_⟩
  rw [sum_of_deriv_lem T P h_step_28935, Finset.mul_sum]
  simp_rw [show ∀ l, (2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
      (P.aux_sym_9082 E j l * (algHomDef_256 M b * derivationComplexDef_9 l (algHomDef_256 M a) -
        algHomDef_256 M a * derivationComplexDef_9 l (algHomDef_256 M b))) =
      P.aux_sym_9082 E j l * ((2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
        (algHomDef_256 M b * derivationComplexDef_9 l (algHomDef_256 M a) -
          algHomDef_256 M a * derivationComplexDef_9 l (algHomDef_256 M b))) from fun l => by ring, hw,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := alg_hom_sum_of_measure_lem T P hPc h_step_22719 E j (q p).2.2.2
  simp only [map_mul, AuxNs4691.alg_hom_lem_73, ← AuxNs4691.alg_hom_complex_lem_13 T hM, ← hs,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

section Bounds

variable {σ : Type}

private theorem of_mvpoly_lem_82 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : aux_sym_388 a P) : aux_sym_388 b P :=
  (aux_lem_31905 σ σ a b P P).1 hab h

private theorem of_mvpoly_lem_243 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  (aux_lem_31905 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem of_mvpoly_lem_17 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (e : ℕ) : aux_sym_388 (e * a) (P ^ e) :=
  (aux_lem_31905 σ σ a a P P).2.2.2.2.2.2.2.1 hP e

private theorem mvpoly_lem_222 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem mvpoly_lem_314 (m : ℕ) : aux_sym_388 m (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)

private theorem card_sum_of_mvpoly_lem_5 {ι : Type} [Fintype ι] {a : ℕ} (f : ι → MvPolynomial σ ℤ) (h : ∀ i, aux_sym_388 a (f i)) :
    aux_sym_388 (a + Fintype.card ι) (∑ i, f i) :=
  ((aux_lem_31905 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => h i).1

private theorem of_mvpoly_lem_57 {a : ℕ} (p : Prop) [Decidable p] {P : MvPolynomial σ ℤ} (h : aux_sym_388 a P) :
    aux_sym_388 a (if p then P else 0) := by
  split_ifs
  · exact h
  · exact (aux_lem_31905 σ σ a a P P).2.1

end Bounds

theorem AuxNs2363.card_le_lem_301 {T : AuxNs4691 g M} {s : ℕ} (hs : AuxNs2363 T s) :
    card (aux_sym_10374 g M) ≤ s := by
  obtain ⟨τ, _, y, hy, aux_sym_9871⟩ := hs.sized
  have h := aux_sym_9871.2.1
  have hc : card (aux_sym_10374 g M) = card T.cone.θ := (Fintype.card_congr T.aux_sym_7857).symm
  simp only [Fintype.card_sum] at h
  omega

private theorem sum_eq_of_ring_hom_lem {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_step_44703 : A →+* B) (h_step_48971 : B →+* R) (c : X → Prop) [DecidablePred c] (pr : X → L)
    (f : X → A) (w : L → R) :
    ∑ p, h_step_48971 (h_step_44703 (∑ x, if c x ∧ pr x = p then f x else 0)) * w p =
      ∑ x, if c x then h_step_48971 (h_step_44703 (f x)) * w (pr x) else 0 := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : c x
  · simp only [hc, true_and, apply_ite h_step_44703, apply_ite h_step_48971, map_zero, ite_mul, zero_mul, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hc]

open scoped Classical in
theorem mvpoly_alg_hom_exists_of_measure_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : auxDef_3832 G) {s : ℕ} {T : AuxNs4691 g M}
    (hL : auxDef_2144 g M) (hs : AuxNs2363 T s) {N : ℕ} (k : Fin T.r)
    (P : AuxNs1344 (T.auxDef_8912 N k) (aux_sym_10374 g M) g (algHomDef_256 (g := g) M))
    (h_step_28935 : ∀ j f, P.deriv j f = derivationComplexDef_9 j f) (hPc : P.fld_1612 = auxDef_640 M)
    (h_step_22719 : P.volume = auxDef_5615 g T.c) (E : Fin g → aux_sym_10374 g M) (j : Fin g) (a b : aux_sym_10374 g M) :
    ∃ Q : aux_sym_10374 g M × aux_sym_10374 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      (∀ p, aux_sym_388 (G^[7] s) (Q p)) ∧
      ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : auxDef_9557 g) *
          algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) ^ 2 *
          (algHomDef_256 M b * P.field E j (algHomDef_256 M a) -
            algHomDef_256 M a * P.field E j (algHomDef_256 M b)) =
        ∑ p, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (Q p)) * algHomDef_256 M p.1 *
          algHomDef_256 M p.2 := by
  classical
  have hM : 0 < M := hL.2.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hL.2.2.1
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨r₂, hr₂⟩ : ∃ r : aux_sym_10374 g M, ∀ i, (r.1 i : ℕ) = ((a.1 i : ℕ) + b.1 i + a.1 i) % 2 ∧
      (r.2 i : ℕ) = ((a.2 i : ℕ) + b.2 i + a.2 i) % 2 :=
    ⟨(fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩,
      fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩), fun i => ⟨rfl, rfl⟩⟩
  have hEven : ∀ c d, auxDef_4810 c a → auxDef_4810 d r₂ → auxDef_13923 a b c d := by
    intro c d hc hd i
    obtain ⟨h1, h_step_48525⟩ := hc i
    obtain ⟨h3, h_step_54981⟩ := hd i
    obtain ⟨h4, h_step_6129⟩ := hr₂ i
    constructor <;> rw [Nat.even_iff] <;> omega
  have h_step_2030 : ∀ c d, ∃ (q : auxDef_3868 g → auxDef_9467 g M) (n : auxDef_3868 g → ℕ),
      auxDef_4810 c a → auxDef_4810 d r₂ →
      (2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
          (algHomDef_256 M b * P.field E j (algHomDef_256 M a) -
            algHomDef_256 M a * P.field E j (algHomDef_256 M b)) =
        ∑ p, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.aux_sym_7857.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            algHomDef_256 M (q p).1 * algHomDef_256 M (q p).2.1 := by
    intro c d
    by_cases hcd : auxDef_4810 c a ∧ auxDef_4810 d r₂
    · obtain ⟨q, n, h⟩ := alg_hom_sum_exists_of_measure_lem T hM h2 P h_step_28935 hPc h_step_22719 E j (hEven c d hcd.1 hcd.2)
      exact ⟨q, n, fun _ _ => h⟩
    · exact ⟨fun _ => (a, a, a, a), fun _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hcd⟩
  choose q n hq using h_step_2030
  obtain ⟨N₁, U₁, hN₁, h_step_23234, hU₁, hch₁⟩ := mvpoly_alg_hom_le_lem_8 hG hA hs k a
  obtain ⟨N₂, U₂, hN₂, h_step_55229, hU₂, hch₂⟩ := mvpoly_alg_hom_le_lem_8 hG hA hs k r₂
  obtain ⟨K₁, hK₁⟩ : N₁ ∣ (G^[2] s)! := Nat.dvd_factorial hN₁ h_step_23234
  obtain ⟨K₂, hK₂⟩ : N₂ ∣ (G^[2] s)! := Nat.dvd_factorial hN₂ h_step_55229
  set term : aux_sym_10374 g M × aux_sym_10374 g M × auxDef_3868 g → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ :=
    fun x => C ((K₁ * K₂ : ℕ) : ℤ) * U₁ x.1 * U₂ x.2.1 * (T.root ^ (8 * M * (n x.1 x.2.1 x.2.2 % M)) *
      X (Sum.inl (T.aux_sym_7857.symm (q x.1 x.2.1 x.2.2).2.2.1)) * T.D (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2))
    with h_step_12338
  refine ⟨fun p => ∑ x, if (auxDef_4810 x.1 a ∧ auxDef_4810 x.2.1 r₂) ∧
    ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1) = p then term x else 0, fun p => ?_, ?_⟩
  · have hMs : M ≤ s := by have := hs.level; omega
    have hgs : g ≤ s := by have := hs.level; omega
    have hcc := hs.card_le_lem_301
    have h5 : ∀ i, i ≤ 5 → G^[i] s ≤ G^[5] s := fun i hi => aux_sym_8606.aux_sym_3857 hG hi le_rfl
    have h_step_47979 : 1000 ≤ G^[2] s := aux_sym_8606.aux_le_lem_4309 hG s
    have aux_sym_9959 : (G^[2] s)! ≤ G^[3] s := aux_sym_8606.aux_le_lem_55 hG le_rfl
    have hK : K₁ * K₂ ≤ G^[5] s := by
      have aux_sym_6640 : K₁ ≤ (G^[2] s)! := hK₁ ▸ Nat.le_mul_of_pos_left K₁ hN₁
      have aux_sym_969 : K₂ ≤ (G^[2] s)! := hK₂ ▸ Nat.le_mul_of_pos_left K₂ hN₂
      exact (Nat.mul_le_mul aux_sym_6640 aux_sym_969).trans ((aux_sym_8606.aux_sym_351 hG aux_sym_9959 aux_sym_9959).trans (h5 4 (by norm_num)))
    have h_step_21241 : 8 * s * s * s ≤ G^[5] s := by
      have a1 : 8 * s ≤ G^[3] s := aux_sym_8606.aux_sym_351 hG (by omega) (aux_sym_8606.aux_sym_582 hG 2 s)
      have a2 : 8 * s * s ≤ G^[4] s := aux_sym_8606.aux_sym_351 hG a1 (aux_sym_8606.aux_sym_582 hG 3 s)
      exact aux_sym_8606.aux_sym_351 hG a2 (aux_sym_8606.aux_sym_582 hG 4 s)
    have h_step_39230 : s ≤ G^[5] s := aux_sym_8606.aux_sym_582 hG 5 s
    have hV : 6 * G^[5] s ≤ G^[6] s := by
      have aux_sym_10106 : 6 ≤ G^[5] s := by have := h5 2 (by norm_num); omega
      exact (Nat.mul_le_mul_right _ aux_sym_10106).trans (aux_sym_8606.aux_sym_351 hG le_rfl le_rfl)
    have h_step_33456 : ∀ x, aux_sym_388 (G^[6] s) (term x) := by
      intro x
      have he : 8 * M * (n x.1 x.2.1 x.2.2 % M) * s ≤ G^[5] s := by
        have h_step_40366 : n x.1 x.2.1 x.2.2 % M ≤ s := (Nat.mod_lt _ hM).le.trans hMs
        refine le_trans ?_ h_step_21241
        gcongr
      have hb := of_mvpoly_lem_243 (of_mvpoly_lem_243 (of_mvpoly_lem_243 (mvpoly_lem_314 (σ := T.cone.θ ⊕ T.cone.η) (K₁ * K₂))
        (hU₁ x.1)) (hU₂ x.2.1)) (of_mvpoly_lem_243 (of_mvpoly_lem_243 (of_mvpoly_lem_17 hs.aux_sym_4531.2.2.2
          (8 * M * (n x.1 x.2.1 x.2.2 % M))) (mvpoly_lem_222 (Sum.inl (T.aux_sym_7857.symm (q x.1 x.2.1 x.2.2).2.2.1))))
          (hs.aux_sym_4531.2.1 (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2)))
      refine of_mvpoly_lem_82 ?_ hb
      have := h5 2 (by norm_num)
      omega
    have hcard : Fintype.card (aux_sym_10374 g M × aux_sym_10374 g M × auxDef_3868 g) ≤ G^[6] s := by
      have h_step_19795 : card (auxDef_3868 g) = 2 * (2 ^ g * 2 ^ g) := by simp [auxDef_3868]
      rw [Fintype.card_prod (aux_sym_10374 g M), Fintype.card_prod (aux_sym_10374 g M) (auxDef_3868 g), h_step_19795]
      have aux_sym_8407 : 2 ^ g ≤ G^[1] s := (pow_le_pow_right₀ (by norm_num) hgs).trans (aux_sym_8606.aux_sym_1341 hG le_rfl)
      have aux_sym_6691 : 2 ^ g * 2 ^ g ≤ G^[2] s := aux_sym_8606.aux_sym_351 hG aux_sym_8407 aux_sym_8407
      have aux_sym_5404 : 2 * (2 ^ g * 2 ^ g) ≤ G^[3] s := aux_sym_8606.aux_sym_351 hG (by omega) aux_sym_6691
      have aux_sym_9087 : card (aux_sym_10374 g M) * (2 * (2 ^ g * 2 ^ g)) ≤ G^[4] s :=
        aux_sym_8606.aux_sym_351 hG (hcc.trans (aux_sym_8606.aux_sym_582 hG 3 s)) aux_sym_5404
      have aux_sym_7089 : card (aux_sym_10374 g M) * (card (aux_sym_10374 g M) * (2 * (2 ^ g * 2 ^ g))) ≤ G^[5] s :=
        aux_sym_8606.aux_sym_351 hG (hcc.trans (aux_sym_8606.aux_sym_582 hG 4 s)) aux_sym_9087
      exact aux_sym_7089.trans (aux_sym_8606.aux_sym_3857 hG (show 5 ≤ 6 by norm_num) le_rfl)
    exact of_mvpoly_lem_82 (aux_sym_8606.aux_sym_266 hG le_rfl hcard) (card_sum_of_mvpoly_lem_5 _ fun x => of_mvpoly_lem_57 _ (h_step_33456 x))
  · have hF : ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : auxDef_9557 g) = ((K₁ * K₂ : ℕ) : auxDef_9557 g) * N₁ * N₂ * 2 ^ g := by
      have h : ((G^[2] s)!) ^ 2 = N₁ * K₁ * (N₂ * K₂) := by rw [sq, ← hK₁, ← hK₂]
      rw [h]
      push_cast
      ring
    have hcd : ∀ c d, ((K₁ * K₂ : ℕ) : auxDef_9557 g) *
        (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (U₁ c)) *
          (if auxDef_4810 c a then algHomComplexDef_19 g (aux_sym_3115 M c) else 0)) *
        (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (U₂ d)) *
          (if auxDef_4810 d r₂ then algHomComplexDef_19 g (aux_sym_3115 M d) else 0)) *
        ((2 : auxDef_9557 g) ^ g * (algHomDef_256 M b * P.field E j (algHomDef_256 M a) -
            algHomDef_256 M a * P.field E j (algHomDef_256 M b))) =
        ∑ i, if auxDef_4810 c a ∧ auxDef_4810 d r₂ then
          algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (term (c, d, i))) *
            algHomDef_256 M (q c d i).1 * algHomDef_256 M (q c d i).2.1 else 0 := by
      intro c d
      by_cases hc : auxDef_4810 c a
      · by_cases hd : auxDef_4810 d r₂
        · simp only [hc, hd, and_self, ↓reduceIte]
          have h := hq c d hc hd
          calc _ = ((K₁ * K₂ : ℕ) : auxDef_9557 g) *
                algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (U₁ c)) *
                algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (U₂ d)) *
                ((2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
                  (algHomDef_256 M b * P.field E j (algHomDef_256 M a) -
                    algHomDef_256 M a * P.field E j (algHomDef_256 M b))) := by ring
            _ = _ := by
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [h_step_12338, map_mul, map_natCast]
              ring
        · simp [hd]
      · simp [hc]
    calc _ = ((K₁ * K₂ : ℕ) : auxDef_9557 g) *
          ((N₁ : auxDef_9557 g) * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k))) *
          ((N₂ : auxDef_9557 g) * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k))) *
          ((2 : auxDef_9557 g) ^ g * (algHomDef_256 M b * P.field E j (algHomDef_256 M a) -
            algHomDef_256 M a * P.field E j (algHomDef_256 M b))) := by
          rw [hF]
          ring
      _ = ∑ c, ∑ d, ∑ i, if auxDef_4810 c a ∧ auxDef_4810 d r₂ then
          algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (term (c, d, i))) *
            algHomDef_256 M (q c d i).1 * algHomDef_256 M (q c d i).2.1 else 0 := by
          rw [hch₁, hch₂, mul_assoc ((K₁ * K₂ : ℕ) : auxDef_9557 g), Finset.sum_mul_sum, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hcd c d]
          ring
      _ = _ := by
          have hl := sum_eq_of_ring_hom_lem (Ideal.Quotient.mk T.cone.I) (algebraMap T.cone.auxDef_10237 (auxDef_9557 g))
            (fun x : aux_sym_10374 g M × aux_sym_10374 g M × auxDef_3868 g =>
              auxDef_4810 x.1 a ∧ auxDef_4810 x.2.1 r₂)
            (fun x => ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1)) term
            (fun p => algHomDef_256 M p.1 * algHomDef_256 M p.2)
          beta_reduce at hl
          simp only [mul_assoc] at hl ⊢
          rw [hl, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]

end aux_sym_5167.aux_sym_6953.AuxNs5683
