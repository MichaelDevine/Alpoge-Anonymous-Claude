import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace MatrixLinearNs1400

variable {K : Type} [Field K]

theorem val_lt_lem_36 {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem val_eq_lem {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem val_lt_lem_264 {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end MatrixLinearNs1400

theorem MatrixLinearNs1400 : IsCoreArithmeticEqPred84 := by
  intro hb hcg core_arithmetic_eq_lem_3266 M Γ P₀ T B hB P hP W h_step_hyp_20602 hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have h_mem_hyp_1878 : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have h_step_hyp_12104 : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have h_step_hyp_4824 : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨h_step_hyp_12104 _, h_step_hyp_12104 _⟩
  have h_step_hyp_36612 : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    MatrixLinearNs1400.val_eq_lem (hinj a ha) (h_step_hyp_4824 a ha).1 (h_step_hyp_4824 a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π nat_deg_lt_fld_2
  have hpP : p ∈ P := (h_step_hyp_4824 π nat_deg_lt_fld_2).1
  have h_step_hyp_23130 : p⁻¹ ∈ P := (h_step_hyp_4824 π nat_deg_lt_fld_2).2
  have hpW : W.valuation p < 1 := hW.2 π h_mem_hyp_1878
  have log_height_le_lem_26 : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have h_step_hyp_48220 : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (MatrixLinearNs1400.val_lt_lem_36 h_step_hyp_20602 hx).le
  have germ : ∀ Q A, MatrixLinearStruct96 Γ Q A → Dominates W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have h_le_hyp_7178 : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have h_eq_hyp_2550 : (A : Set M.K) ⊆ P := fun x hx => h_step_hyp_20602 (hdom.1 hx)
    obtain ⟨huniq, h_step_hyp_26672⟩ := core_arithmetic_eq_lem_3266 M Γ Q A (insert P₀ T) hA hB.core_arithmetic_prop_of_prime_lem_8 hB.place P
      (Set.mem_insert_of_mem _ hP) h_eq_hyp_2550
    have h_mem_hyp_1032 : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
      intro f hf
      have : Γ.ρ f ∈ (Q : Set Γ.L) := hA.image ▸ ⟨f, hf, rfl⟩
      exact (Q.valuation_le_one_iff _).2 this
    have hunit : ∀ r (hr : r ∈ A), Q.valuation (Γ.ρ ⟨r, hA.le hr⟩) = 1 → r ≠ 0 ∧ r⁻¹ ∈ A := by
      intro r hr h1
      refine ⟨?_, hA.unit ⟨r, hA.le hr⟩ hr h1⟩
      rintro rfl
      have h0 : (⟨0, hA.le hr⟩ : Γ.V) = 0 := rfl
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have h_step_hyp_8128 : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b h_mvpoly_poly_mem_hyp_4 hQ
      obtain ⟨c, hc, a, h_le_hyp_12114, ha⟩ := h_step_hyp_26672 ⟨b, hA.le h_mvpoly_poly_mem_hyp_4⟩ h_mvpoly_poly_mem_hyp_4 hQ
      obtain ⟨c', rfl⟩ := log_height_le_lem_26 c hc
      refine ⟨c' • a, A.smul_mem h_le_hyp_12114 c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have h_le_hyp_7042 : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b h_mvpoly_poly_mem_hyp_4 h_step_hyp_44912
      refine lt_of_le_of_ne (h_mem_hyp_1032 _ h_mvpoly_poly_mem_hyp_4) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b h_mvpoly_poly_mem_hyp_4 h1
      exact h_step_hyp_44912.ne (MatrixLinearNs1400.val_eq_lem h0 (h_le_hyp_7178 b h_mvpoly_poly_mem_hyp_4) (h_le_hyp_7178 _ hinv))
    have h_val_exists_hyp : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => h_step_hyp_8128 b hb (h_le_hyp_7042 b hb h)
    have h_mem_hyp_3944 : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b h_mvpoly_poly_mem_hyp_4 h; exact ⟨b, h_mvpoly_poly_mem_hyp_4, by simpa using h⟩
      | succ k ih =>
        intro y hy b h_mvpoly_poly_mem_hyp_4 h
        have h_step_hyp_44912 : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact MatrixLinearNs1400.val_lt_lem_264 (mul_mem (W.pow_mem h_mem_hyp_3944 k) hy) hpW
          have h2 := MatrixLinearNs1400.val_lt_lem_36 h_step_hyp_20602 h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', h_step_hyp_49518, hb'⟩ := h_val_exists_hyp b h_mvpoly_poly_mem_hyp_4 h_step_hyp_44912
        refine ih y hy b' h_step_hyp_49518 ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact MatrixLinearNs1400.val_lt_lem_264 h_step_hyp_23130 (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, h_val_exists_hyp, ?_⟩
    intro y hy
    obtain ⟨c, hc, h_step_hyp_61688, -⟩ := hA.artin_galois_eq_lem_7100
    obtain ⟨hD, -, h_submodule_mem_hyp_80⟩ := hb.val_fld_4250 M c hc
    have h_eq_hyp_7458 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (h_submodule_mem_hyp_80 x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (h_step_hyp_4824 a ha).2 (h_eq_hyp_2550 (h_step_hyp_61688 hax))
    obtain ⟨s, h_eq_hyp_5872, hs1, hsy⟩ :=
      ((hb.val_fld_2674 M.K _ hD.val_fld_3698 hD.fraction).2.2 P h_eq_hyp_7458).1 y (h_step_hyp_20602 hy)
    obtain ⟨a1, polynomial_rings_lt_lem_106, h_step_hyp_13294⟩ := (h_submodule_mem_hyp_80 s).1 h_eq_hyp_5872
    obtain ⟨a2, matrix_linear_eq_lem_2406, h_step_hyp_24938⟩ := (h_submodule_mem_hyp_80 (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible matrix_linear_eq_lem_2406 hπ
    obtain ⟨s2, det_eq_lem_132⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have h_mem_hyp_3042 : s2 ∈ A := by rw [det_eq_lem_132, mul_smul]; exact A.smul_mem (h_step_hyp_61688 h_step_hyp_13294) _
    obtain ⟨t1, core_arithmetic_eq_lem_1284⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have h_mem_hyp_2782 : t1 ∈ A := by rw [core_arithmetic_eq_lem_1284]; exact A.smul_mem (h_step_hyp_61688 h_step_hyp_24938) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [det_eq_lem_132, core_arithmetic_eq_lem_1284, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have h_val_hyp_310 : P.valuation s2 = 1 := by
      rw [det_eq_lem_132, Algebra.smul_def, map_mul, h_step_hyp_36612 _ (mul_ne_zero u.ne_zero polynomial_rings_lt_lem_106), one_mul]
      exact hs1
    have h_step_hyp_40576 : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have core_arithmetic_eq_lem_7230 : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, h_mem_hyp_3042, by simp⟩
        | succ n ih =>
          obtain ⟨r, h_le_hyp_3174, hr⟩ := ih
          rcases lt_or_eq_of_le (h_mem_hyp_1032 ⟨r, hA.le h_le_hyp_3174⟩ h_le_hyp_3174) with hlt | heq
          · obtain ⟨b', h_step_hyp_49518, hb'⟩ := h_step_hyp_8128 r h_le_hyp_3174 hlt
            refine ⟨b', h_step_hyp_49518, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (MatrixLinearNs1400.val_lt_lem_264 (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r h_le_hyp_3174 heq
            exact absurd ⟨n, r, h_le_hyp_3174, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, h_eq_hyp_2550 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have matrix_eq_zero_lem_168 : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let polynomial_rings_eq_lem_1446 : A := algebraMap M.O A π
      have h_step_hyp_53576 : (polynomial_rings_eq_lem_1446 : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J polynomial_rings_eq_lem_1446}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, matrix_eq_zero_lem_168] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply MatrixLinearNs1400.val_lt_lem_36 h_step_hyp_20602
          have e : ((z * polynomial_rings_eq_lem_1446 - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [h_step_hyp_53576]
          rw [← e]
          exact hz
        have h_norm_lt_hyp_2 : W.valuation ((z : M.K) * p) < 1 := MatrixLinearNs1400.val_lt_lem_264 (h_le_hyp_7178 _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation h_norm_lt_hyp_2 hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, h_mem_hyp_3042⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, h_le_hyp_3174, hr⟩ := core_arithmetic_eq_lem_7230 n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, h_le_hyp_3174⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, matrix_eq_zero_lem_168]
        have e : ((⟨r, h_le_hyp_3174⟩ * polynomial_rings_eq_lem_1446 ^ n - ⟨s2, h_mem_hyp_3042⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [h_step_hyp_53576]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, matrix_eq_zero_lem_168] at hmem
      exact absurd h_val_hyp_310 (ne_of_lt hmem)
    obtain ⟨e, r, h_le_hyp_3174, hr0, h_step_hyp_56624, hr⟩ := h_step_hyp_40576
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem h_mem_hyp_2782 h_step_hyp_56624) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine MatrixLinearNs1400.val_lt_lem_264 ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (h_step_hyp_20602 hy)) (h_eq_hyp_2550 h_step_hyp_56624)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, h_val_exists_hyp, hsurj⟩ := germ Q A hA hdom
    have h_step_hyp_4652 : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, h_le_hyp_12114, ha⟩ := hsurj y h_step_hyp_4652
    have h_step_hyp_27878 : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (MatrixLinearNs1400.val_lt_lem_36 h_step_hyp_20602 ha)
    obtain ⟨b', h_step_hyp_49518, hb'⟩ := h_val_exists_hyp a h_le_hyp_12114 h_step_hyp_27878
    refine ⟨π, h_mem_hyp_1878, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (h_step_hyp_48220 _ (MatrixLinearNs1400.val_lt_lem_264 h_step_hyp_23130 ha))
        (h_step_hyp_48220 _ (MatrixLinearNs1400.val_lt_lem_264 h_step_hyp_23130 hb'))) (hdom.1 h_step_hyp_49518)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨h_cont_hyp_40, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' h_step_hyp_48898 h_step_hyp_3020 => by
        by_cases h : P' = P₀
        · rw [h] at h_step_hyp_3020
          have h' := huniq P₀ (Set.mem_insert _ _) h_step_hyp_3020
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h h_step_hyp_48898
      exact hA.tensor_liouville_exists_lem_34 f h_cont_hyp_40 a ha haf
    · rintro ⟨a, h_le_hyp_12114, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 h_le_hyp_12114) (h_step_hyp_48220 _ ha)

end Arithmetic2.SmoothCurve
