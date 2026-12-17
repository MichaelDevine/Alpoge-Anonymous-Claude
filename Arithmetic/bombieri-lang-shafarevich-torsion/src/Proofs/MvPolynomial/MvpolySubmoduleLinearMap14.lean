import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28
import Proofs.Derivation.DerivationMvpolyMatrixEq29

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I

open scoped MatrixGroups

namespace AuxNs4069

theorem aux_lem_14621 (P : (Fin 3 → ℚ) → Prop) (aux_sym_1264 : ∀ p q, P p → P q → P (p + q))
    (aux_sym_2955 : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact aux_sym_1264 _ _ (aux_sym_1264 _ _ (aux_sym_2955 _ _ h0) (aux_sym_2955 _ _ h1)) (aux_sym_2955 _ _ h2)

theorem aux_eq_zero_lem_1445 (p : Fin 3 → ℚ) : aux_sym_1028 p 0 = 0 := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_zero_lem_1668 (p : Fin 3 → ℚ) : aux_sym_1028 0 p = 0 := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_913 : aux_sym_1028 ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_4207 : (1 / 2 : ℚ) • aux_sym_1028 ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_11331 : (-1 : ℚ) • aux_sym_1028 ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_6692 : (-1 / 2 : ℚ) • aux_sym_1028 ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_lem_29204 (P : (Fin 3 → ℚ) → Prop) (aux_sym_1264 : ∀ p q, P p → P q → P (p + q))
    (aux_sym_2955 : ∀ (t : ℚ) p, P p → P (t • p)) (h_step_42392 : ∀ r p, P p → P (aux_sym_1028 r p)) (p : Fin 3 → ℚ)
    (hp : P p) (aux_sym_8036 : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply aux_sym_8036; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact aux_sym_2955 _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • aux_sym_1028 ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [aux_sym_1028, h1, h2]
        rw [← e]; exact aux_sym_2955 _ _ (h_step_42392 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • aux_sym_1028 ![1, 0, 0] (aux_sym_1028 ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [aux_sym_1028]; field_simp
      rw [← e]; exact aux_sym_2955 _ _ (h_step_42392 _ _ (h_step_42392 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← aux_eq_lem_6692]; exact aux_sym_2955 _ _ (h_step_42392 _ _ he0)
  have aux_sym_5187 : P ![0, 0, 1] := by
    rw [← aux_eq_lem_11331]; exact aux_sym_2955 _ _ (h_step_42392 _ _ he1)
  exact aux_lem_14621 P aux_sym_1264 aux_sym_2955 he0 he1 aux_sym_5187

theorem aux_lem_19821 : submoduleDef_48 := by
  intro J aux_sym_5952 aux_sym_8036
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  rw [eq_top_iff]
  intro q _
  exact aux_lem_29204 (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) aux_sym_5952 p hp hp0 q

end AuxNs4069

theorem aux_lem_3081 : submoduleDef_48 := AuxNs4069.aux_lem_19821

end aux_sym_1422.I

namespace aux_sym_1422.I

open scoped MatrixGroups

namespace AuxNs4069

theorem mvpoly_lt_of_complex_lem_3 {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem coeff_eq_of_mvpoly_lem_5 {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem aux_sym_3230 {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction aux_sym_8921 : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra aux_sym_8036
      exact aux_sym_8036 (ih _ (aux_sym_8921 ▸ mvpoly_lt_of_complex_lem_3 b Q aux_sym_8036) _ rfl (hd Q hQ b))
    have e := coeff_eq_of_mvpoly_lem_5 Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem aux_lem_19723 (h_step_13057 : finsetDef_161) : auxDef_7900 := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, aux_sym_1264, aux_sym_2955, h_step_55300⟩ := h_step_13057 n X.α0 X.S0
  have aux_sym_2577 : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ finsetDef_25 X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨h_step_55555, h_step_12211, h_step_16238, h_step_19208⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have h_step_47589 : h_step_55555 a = 0 := h_step_16238
    have h_step_30775 : h_step_55555 b ≠ 0 := h_step_19208
    refine aux_lem_29204 (fun q => ∃ ξ ∈ finsetDef_25 X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (h_step_55555 b)
      ⟨h_step_55555, h_step_12211, h_step_47589, rfl⟩ h_step_30775
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨aux_sym_444, h_step_26704, ha', hb'⟩
      exact ⟨ξ + aux_sym_444, aux_sym_1264 _ hξ _ h_step_26704, by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, aux_sym_2955 t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, h_step_20871⟩ := hsurj b.1 b.2 r
      have h_step_11336 : η b = r := h_step_20871
      refine ⟨auxDef_6151 η ξ, h_step_55300 _ hη _ hξ, ?_, ?_⟩
      · simp only [auxDef_6151, ha, aux_eq_zero_lem_1445]
      · simp only [auxDef_6151, hb, h_step_11336]
  have aux_sym_8847 : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ finsetDef_25 X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A h_step_43564 ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have h_step_11398 : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ finsetDef_25 X.α0 X.S0, ξ b = aux_sym_1028 r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, h_step_20871, h_step_19991⟩ := ih b h_step_11398 r
        obtain ⟨ζ, hζ, h_step_29215, h_step_30632⟩ := aux_sym_2577 a b (Ne.symm hba) s
        refine ⟨auxDef_6151 η ζ, h_step_55300 _ hη _ hζ, by simp only [auxDef_6151, h_step_20871, h_step_30632], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [auxDef_6151, h_step_29215, aux_eq_zero_lem_1445]
        · simp only [auxDef_6151, h_step_19991 x hx, aux_eq_zero_lem_1668]
      refine aux_lem_14621 (fun q => ∃ ξ ∈ finsetDef_25 X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨aux_sym_444, h_step_26704, h_step_27555, hb2'⟩
        exact ⟨ξ + aux_sym_444, aux_sym_1264 _ hξ _ h_step_26704, by simp [hb1, h_step_27555],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, aux_sym_2955 t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans aux_eq_lem_913, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, aux_sym_2955 _ _ hξ, by rw [Pi.smul_apply, hb1, aux_eq_lem_4207],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, aux_sym_2955 _ _ hξ, by rw [Pi.smul_apply, hb1, aux_eq_lem_11331],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have aux_sym_2511 : ∀ b : X.S0, ∃ ξ ∈ finsetDef_25 X.α0 X.S0, aux_sym_1508 ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := aux_sym_8847 (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [aux_sym_1508, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [complexDef_439]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [complexDef_439]
  have hd : ∀ Q ∈ mvpolyComplexFinsetDef_8 X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ mvpolyComplexFinsetDef_8 X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := aux_sym_2511 b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ mvpolyComplexFinsetDef_8 X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact aux_sym_3230 _ hd hc Q hQ

theorem aux_lem_21530 (h_step_13057 : finsetDef_161) : linearMapDef_95 := by
  intro n X hsurj i hi k hk _ aux_sym_5181
  classical
  obtain ⟨_, aux_sym_1264, aux_sym_2955, h_step_55300⟩ := h_step_13057 n X.α0 X.S0
  have hsub : ∀ ξ ∈ finsetDef_25 X.α0 X.S0, ∀ aux_sym_444 ∈ finsetDef_25 X.α0 X.S0, ξ - aux_sym_444 ∈ finsetDef_25 X.α0 X.S0 := by
    intro ξ hξ aux_sym_444 h_step_26704
    have := aux_sym_1264 ξ hξ _ (aux_sym_2955 (-1) aux_sym_444 h_step_26704)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ finsetDef_25 X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := aux_sym_5181 _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (aux_sym_1264 _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (aux_sym_2955 t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have h_step_51683 : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, h_step_47841⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, h_step_47841]⟩
  have h_step_15524 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_step_51683
  have hbij : Function.Bijective L := ⟨h_step_15524, h_step_51683⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (h_step_55300 _ (hFg p) _ (hFg r))
    simp only [auxDef_6151, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end AuxNs4069

theorem aux_lem_32225 : auxDef_7900 := AuxNs4069.aux_lem_19723 aux_lem_5618

theorem aux_lem_5064 : linearMapDef_95 := AuxNs4069.aux_lem_21530 aux_lem_5618

end aux_sym_1422.I
