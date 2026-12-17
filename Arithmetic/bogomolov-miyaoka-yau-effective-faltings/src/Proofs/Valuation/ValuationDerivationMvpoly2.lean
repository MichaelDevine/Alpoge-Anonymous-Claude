module
public import Proofs.Derivation.DerivationMvpolyMatrix24
public import Proofs.Derivation.DerivationMvpolyMatrixLe3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix aux_sym_5167.V.aux_sym_7037
open Fintype (card)

private theorem aux_lem_11120 {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.AuxNs1374 a X L k)
    (hL : L ≤ L₁) (hc : L₁ + aux_sym_4185 a k₁ ≤ L + aux_sym_4185 a k) : 𝒢.AuxNs1374 a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (aux_lem_30828 (by have := h.2.2.1; omega) le_rfl (aux_sym_7553 hc) hs)⟩

private theorem aux_le_lem_6474 (r a : ℕ) : a ≤ auxDef_4738 r a := by
  unfold auxDef_4738
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem aux_le_lem_1571 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

section h_step_45262
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}

private theorem aux_le_lem_2637 (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp) 

private theorem eq_of_prime_lem_141 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact aux_le_lem_2637 w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact aux_le_lem_2637 w hw y
      _ = w m := one_mul _
  exact le_antisymm (aux_le_lem_2637 w hw m) (h4.trans h5)

private theorem eq_of_prime_lem_131 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := eq_of_prime_lem_141 w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]

private theorem eq_of_prime_lem_103 [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := eq_of_prime_lem_131 w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := eq_of_prime_lem_131 w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have aux_sym_2439 : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ aux_sym_2439]
  simp

end h_step_45262

private theorem aux_eq_lem_8357 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)
    (hz : aux_sym_5167.V.AuxNs1934.AuxNs245 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (aux_sym_290 z)
  refine ⟨hi, ?_⟩
  have := aux_lem_585 z hx hi
  rw [mul_inv_cancel₀ hx0, aux_lem_319] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

private theorem aux_eq_lem_4002 {K F : Type} [Field K] [Field F] [CharZero F] (z : aux_sym_5167.V.AuxStruct13 K F)
    (hz : aux_sym_5167.V.AuxNs1934.AuxNs245 z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have h_step_37899 : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [aux_eq_lem_60]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := aux_eq_lem_8357 z hz hd h_step_37899
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [aux_lem_585 z hn hi, hiv, aux_eq_lem_60, aux_eq_lem_60]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]

private theorem aux_eq_lem_4258 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)
    (hz : aux_sym_5167.V.AuxNs1934.AuxNs245 z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (aux_sym_6395 : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set aux_sym_10643 : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with h_step_5088
  have hsub : aux_sym_10643.map z.A.subtype = M := by ext i j; rfl
  have h_step_22666 : aux_sym_10643.map z.φ = M.map z.val := by
    ext i j; exact (aux_sym_12 z ⟨M i j, hM i j⟩).symm
  have h_step_8530 : z.φ aux_sym_10643.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (aux_sym_10643.map z.φ).det ≠ 0 by rw [h_step_22666]; exact aux_sym_6395)
  have h_step_2288 : (aux_sym_10643.det : K) ∈ z.A := aux_sym_10643.det.2
  have h_step_37899 : z.val (aux_sym_10643.det : K) ≠ 0 := by rw [aux_sym_12]; exact h_step_8530
  obtain ⟨hi, -⟩ := aux_eq_lem_8357 z hz h_step_2288 h_step_37899
  have aux_sym_6653 : (aux_sym_10643.det : K) ≠ 0 := by intro h; apply h_step_37899; rw [h]; exact aux_sym_290 z
  have hunit : IsUnit aux_sym_10643.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(aux_sym_10643.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ aux_sym_6653]
  have hmul : aux_sym_10643 * aux_sym_10643⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (aux_sym_10643⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (aux_sym_10643⁻¹).map z.φ = 1 := by
    rw [← h_step_22666, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (aux_sym_10643⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (aux_sym_10643⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (aux_sym_10643⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [aux_sym_12]

theorem aux_lem_28010 : auxDef_11233 := by
  intro aux_sym_7773 aux_sym_9408 h_step_3579 _ h_step_13557 h_step_42658 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_step_10179 f _ hfU _ h_step_32556
  obtain ⟨hb2, -, h_step_14730, h_step_15269, hbasis, hγ, hy, h_step_16436, -, h_step_4656, -, -⟩ := h_step_10179
  unfold Germ.derivationPrimeDef_4
  intro w C aux_sym_7481 aux_sym_2567 q hq hqa hw hwq ρ hρ hfe
  have h_step_48612 : 𝒢.s ≤ a' := h_step_14730.1
  have h_step_24691 : a' ≤ L := h_step_14730.2.1
  have hX : 2 ≤ X := h_step_14730.2.2.1
  set aux_sym_6682 := auxDef_4738 r a with aux_sym_8090
  have h_step_43774 : aux_sym_6682 ≤ aux_sym_6682 ^ 2 := Nat.le_self_pow (by norm_num) aux_sym_6682
  have h_step_55599 : a ≤ a' := (aux_le_lem_6474 r a).trans (h_step_43774.trans hb2)
  have hbq : aux_sym_6682 < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have h_step_37996 : ∀ i j, 𝒢.aux_sym_8954 X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have h_step_3958 : ∀ i j, 𝒢.aux_sym_8954 X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have h_step_50904 : aux_sym_4185 a' 1 ≤ aux_sym_4185 a' 2 := aux_le_lem_2441 a' (by norm_num)
  have h_step_27012 : 2 * aux_sym_4185 a' 2 ≤ aux_sym_4185 a' 3 := aux_le_lem_4508 a' 2
  have h_step_52654 : aux_sym_4185 a' 3 ≤ aux_sym_4185 a' 6 := aux_le_lem_2441 a' (by norm_num)
  have c0 : aux_sym_4185 a' 0 = 1 := by simp [aux_sym_4185]
  have h_step_35093 : 0 < aux_sym_4185 a' 1 := aux_lt_lem_312 a' 1
  have h_step_44752 : 𝒢.AuxNs1374 a' X L 2 := aux_lem_11120 𝒢 h_step_14730 le_rfl (by omega)
  have h_step_40202 : 𝒢.AuxNs1374 a' X (L + aux_sym_4185 a' 1) 2 := aux_lem_11120 𝒢 h_step_14730 (by omega) (by omega)
  have h_step_14329 : 𝒢.AuxNs1374 a' X (L + aux_sym_4185 a' 1) 0 := aux_lem_11120 𝒢 h_step_14730 (by omega) (by rw [c0]; omega)
  have h_step_1590 : 𝒢.AuxNs1374 a' X L 3 := aux_lem_11120 𝒢 h_step_14730 le_rfl (by omega)
  have h_step_50307 : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (h_step_15269.2 l).1.1
  have h_step_2303 : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (h_step_15269.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have h_step_17868 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_3579 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) h_step_44752 (h_step_15269.2 l).1 (h_step_37996 i)).1
  have h_step_10242 : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_3579 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) h_step_44752 (h_step_15269.2 l).1 (h_step_3958 i)).1
  have h_step_50315 : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_3579 F 𝒢 a' X (L + aux_sym_4185 a' 1)).2.2.2.2.2.1 (f l) (u i) h_step_40202 (hfU.2 l).1
      (fun j => 𝒢.aux_sym_8761 (by omega) le_rfl (by omega) (h_step_3958 i j))).1
  have h_step_48915 : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (aux_eq_lem_4002 𝒢.z hz c).1
  have h_step_50318 : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (aux_eq_lem_4002 𝒢.z hz c).2
  have h_step_46981 : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    aux_eq_lem_8357 𝒢.z hz (h_step_50307 l) (h_step_2303 l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    aux_eq_lem_8357 𝒢.z hz (hfA l) (hfv l)
  have h_step_290 : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have aux_sym_2439 : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h_step_39170 : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, h_step_38714, hO⟩ := h_step_42658 𝒢.K F 𝒢.z aux_sym_6682 q (q * ρ) w hz hq hbq hw hwq h_step_39170
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have h_step_8014 : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, h_step_19176⟩ := aux_sym_7773 𝒢.K d
  choose v' hv' using fun i => aux_sym_7773 𝒢.K (v i)
  have h_step_52911 : ∀ k, 𝒢.aux_sym_8954 X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (h_step_15269.2 (I k)).1
  have h_step_43800 : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact h_step_16436 k
  choose aux_sym_2906 h_step_44954 using h_step_43800
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := aux_le_lem_1571 a'
    omega
  have h_step_41736 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, aux_sym_388 aux_sym_6682 P →
      aux_sym_5167.aux_sym_10678.AuxNs6472.aux_sym_270 X (size L) P := by
    intro P hP
    have h_step_21092 : aux_sym_6682 ≤ size L := (h_step_43774.trans hb2).trans (h_step_24691.trans (aux_le_lem_131 L))
    refine ⟨hP.1.trans h_step_21092, ?_⟩
    calc aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 P ≤ 2 ^ aux_sym_6682 := hP.2
      _ ≤ X ^ aux_sym_6682 := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) h_step_21092
  have h_step_31056 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, aux_sym_388 aux_sym_6682 P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (h_step_3579 F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P h_step_48612 h_step_24691 hX hcard
      h_step_52911 (h_step_41736 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have aux_sym_10642 := ((h_step_3579 F 𝒢 a' X (L + aux_sym_4185 a' 1)).2.2.2.2.1 _ h_step_14329 hreg).1 h0
    have aux_sym_1515 : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval aux_sym_2906 P : ℚ) : F) := by
      rw [(aux_sym_10227 𝒢.z _ (fun k => (h_step_52911 k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ aux_sym_2906 := by
        ext k; simp [h_step_44954 k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply aux_sym_2906 (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval aux_sym_2906 P ≠ 0 := by
      intro h; apply aux_sym_10642; rw [aux_sym_1515, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := eq_of_prime_lem_103 w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [aux_sym_1515]; exact he)).1
  have h_step_11596 : 0 ≤ w q := by positivity
  have h_step_53245 : ∀ l, 𝒲.aux_sym_7087 ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have h_step_15760 : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [h_step_8014]
      have := sum_lem_4 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (h_step_48915 _) (h_step_50315 b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [aux_lem_585 𝒢.z (h_step_48915 _) (h_step_50315 b l), h_step_50318]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem h_step_15760.1 (hfi l).1
    have aux_sym_3668 : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (h_step_48915 _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem h_step_290 aux_sym_3668
    have h_step_13826 : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (aux_sym_7481 l - ρ * e) := by
      rw [aux_lem_585 𝒢.z h_step_290 aux_sym_3668, aux_eq_lem_4, aux_lem_432 𝒢.z hm1 (h_step_48915 _), aux_lem_585 𝒢.z h_step_15760.1 (hfi l).1,
        h_step_15760.2, (hfi l).2, h_step_50318]
      simp only [aux_sym_7481, Matrix.vecMul, dotProduct, Germ.aux_sym_6674, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, h_step_13826, map_mul]
      calc w q * w (aux_sym_7481 l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have aux_sym_706 : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, aux_sym_290]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, h_step_19176]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := h_step_32556 v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) h_step_31056 h_step_53245
  have h_step_28763 : 𝒢.aux_sym_311 X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => h_step_37996 i j⟩
  have h_step_1872 : r ≤ a' := by omega
  have hUt : 𝒢.AuxNs220 a' X L (ξ ∘ I) := ⟨by simpa using h_step_1872, fun k => h_step_15269.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := h_step_13557 F 𝒢 a' X L (Fin r) (ξ ∘ I) v h_step_1590 hUt h_step_28763 h_step_4656
  have h_step_3785 := hP₀.2.2.1
  have h_step_23055 : LinearIndependent F (𝒢.aux_sym_6674 v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* matrixDef_211 (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.aux_sym_6674 v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.aux_sym_6674, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, matrixDef_211, Matrix.of_apply, Germ.aux_sym_6674,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h_step_3785 h0) i
  obtain ⟨J, h_step_35153, h_step_51755⟩ := aux_sym_9408 F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.aux_sym_6674 v ξ) h_step_2303 h_step_23055
  set aux_sym_3730 : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with h_step_52881
  have h_step_10851 : ∀ i l, aux_sym_3730 i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (h_step_17868 i l) (h_step_46981 l).1
  have h_step_10198 : ∀ i l, 𝒢.z.val (aux_sym_3730 i l) = 𝒢.aux_sym_6674 v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [h_step_52881, Matrix.of_apply]
    rw [aux_lem_585 𝒢.z (h_step_17868 i l) (h_step_46981 l).1, (h_step_46981 l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := aux_sym_3730.submatrix id J with hM
  have h_step_5088 : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => h_step_10851 i (J k)
  have h_step_13287 : M.map 𝒢.z.val = matrixDef_211 (fun l => 𝒢.z.val (ξ l)) (𝒢.aux_sym_6674 v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, matrixDef_211, Matrix.of_apply]
    exact h_step_10198 i (J k)
  have h_step_20066 : (M.map 𝒢.z.val).det ≠ 0 := h_step_13287 ▸ h_step_35153
  obtain ⟨h_step_51328, h_step_9970⟩ := aux_eq_lem_4258 𝒢.z hz M h_step_5088 h_step_20066
  have h_step_24445 : M.det ≠ 0 := by
    intro h
    have := (det_eq_of_matrix_lem_29 𝒢.z M h_step_5088).2
    rw [h, aux_sym_290] at this
    exact h_step_20066 this.symm
  have h_step_19339 : IsUnit M.det := isUnit_iff_ne_zero.mpr h_step_24445
  have h_step_37755 : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [h_step_8014]
    have := sum_lem_4 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (h_step_48915 _) (h_step_10242 b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aux_lem_585 𝒢.z (h_step_48915 _) (h_step_10242 b l), h_step_50318]
  have h_step_51075 : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (h_step_37755 l).1 (h_step_46981 l).1
  choose aux_sym_3953 h_step_43182 using fun l => h_step_38714 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((aux_sym_3953 (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * aux_sym_3730 i l with hG
  set AuxStruct196 : Matrix (Fin r) ι 𝒢.K := M⁻¹ * aux_sym_3730 with h_step_10881
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (h_step_48915 _) (𝒢.z.A.mul_mem h_step_290 (h_step_51075 _))
  have h_step_6799 : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (h_step_51328 k i)
  have h_step_5078 : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem h_step_290 (h_step_51075 l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_step_6799 i) (h_step_10851 i l))
  have h_step_35558 : ∀ k l, AuxStruct196 k l ∈ 𝒢.z.A := fun k l => by
    rw [h_step_10881, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_step_51328 k i) (h_step_10851 i l)
  have h_step_34140 : ∀ k l, 𝒢.z.val (AuxStruct196 k l) =
      ((matrixDef_211 (fun l => 𝒢.z.val (ξ l)) (𝒢.aux_sym_6674 v ξ) J)⁻¹ * 𝒢.aux_sym_6674 v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := sum_lem_4 𝒢.z Finset.univ (fun i => M⁻¹ k i * aux_sym_3730 i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_step_51328 k i) (h_step_10851 i l))
    rw [h_step_10881, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← h_step_13287, ← h_step_9970]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_lem_585 𝒢.z (h_step_51328 k i) (h_step_10851 i l), h_step_10198, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (AuxStruct196 k l) ∈ O := fun k l =>
    ((hO _ (h_step_35558 k l)).1).mp (by rw [h_step_34140]; exact h_step_51755 k l)
  have aux_sym_6324 : aux_sym_3730 = M * AuxStruct196 := by
    rw [h_step_10881, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_step_19339, Matrix.one_mul]
  have h_step_276 : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h_step_19339, Matrix.vecMul_one]
  have h_step_48072 : ∀ k, G (J k) = ((aux_sym_3953 (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * aux_sym_3730 i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, h_step_276, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have h_step_22868 : ∀ l, 𝒢.z.val (G l) = q * aux_sym_2567 C' l := by
    intro l
    have hs := sum_lem_4 𝒢.z Finset.univ (fun i => c₀ i * aux_sym_3730 i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_step_6799 i) (h_step_10851 i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.aux_sym_6674 v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [aux_lem_530 𝒢.z (𝒢.z.A.mul_mem h_step_290 (h_step_51075 l)) hs.1, aux_lem_585 𝒢.z h_step_290 (h_step_51075 l), aux_eq_lem_4,
        aux_lem_585 𝒢.z (h_step_37755 l).1 (h_step_46981 l).1, (h_step_46981 l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [aux_lem_585 𝒢.z (h_step_6799 i) (h_step_10851 i l), h_step_10198]
    rw [e1, (h_step_37755 l).2]
    simp only [aux_sym_2567, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.aux_sym_6674, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have h_step_25251 : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply h_step_2303 l; rw [h, aux_sym_290]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have aux_sym_446 : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (h_step_25251 l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have h_step_13516 : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (aux_sym_3730 i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', h_step_19176, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [h_step_52881, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have h_step_13708 : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (aux_sym_3730 i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (aux_sym_3730 i l) := by
    intro l
    rw [h_step_13516, h_step_13708]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have h_step_43959 : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = aux_sym_3730 i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), h_step_48072 k, map_ratCast, ← h_step_43182 (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (aux_sym_3730 i l) = ∑ k, η (J k) * ι' (AuxStruct196 k l) := by
    intro l
    have h1 : ∀ i, aux_sym_3730 i l = ∑ k, M i k * AuxStruct196 k l := fun i => by
      rw [aux_sym_6324, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← h_step_43959, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_step_7688 : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (AuxStruct196 k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have aux_sym_4595 : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (AuxStruct196 k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (AuxStruct196 k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (AuxStruct196 k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (aux_sym_446 (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (AuxStruct196 k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (AuxStruct196 k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (aux_sym_446 l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← h_step_22868 l, (hO _ (h_step_5078 l)).1, h_step_7688 l]
    exact O.add_mem _ _ (𝒲.integral _ (aux_sym_446 l).1) (O.mem_of_valuation_le_one _ (aux_sym_4595 l).le)
  · intro e he
    have hch := ((hO (ξ l) (h_step_50307 l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (h_step_5078 l) (h_step_48915 _)
    have aux_sym_3543 : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (aux_sym_2567 C' l - ρ * e) := by
      rw [aux_lem_432 𝒢.z (h_step_5078 l) (h_step_48915 _), h_step_22868, h_step_50318]
      push_cast
      ring
    rw [← aux_sym_3543, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, h_step_7688 l]
    simpa using aux_sym_4595 l

end aux_sym_5167.V.AuxNs1303
