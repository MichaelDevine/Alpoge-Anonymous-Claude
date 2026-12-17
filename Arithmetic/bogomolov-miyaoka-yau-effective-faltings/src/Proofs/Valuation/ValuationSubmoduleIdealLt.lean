import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3477

variable {K : Type} [Field K]

theorem aux_lt_lem_185 {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem aux_lem_65 {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem aux_lt_lem_1134 {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end AuxNs3477

theorem AuxNs3477 : auxDef_542 := by
  intro hb hcg aux_sym_1552 M Γ P₀ T B hB P hP W h_step_18222 hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have h_step_23770 : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have h_step_10666 : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have h_step_4233 : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨h_step_10666 _, h_step_10666 _⟩
  have h_step_32310 : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    AuxNs3477.aux_lem_65 (hinj a ha) (h_step_4233 a ha).1 (h_step_4233 a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have aux_sym_5293 : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π aux_sym_5293
  have hpP : p ∈ P := (h_step_4233 π aux_sym_5293).1
  have h_step_20477 : p⁻¹ ∈ P := (h_step_4233 π aux_sym_5293).2
  have hpW : W.valuation p < 1 := hW.2 π h_step_23770
  have aux_sym_2075 : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have h_step_42658 : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (AuxNs3477.aux_lt_lem_185 h_step_18222 hx).le
  have germ : ∀ Q A, aux_decl_578 Γ Q A → AuxNs4911 W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have h_step_25723 : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have h_step_14678 : (A : Set M.K) ⊆ P := fun x hx => h_step_18222 (hdom.1 hx)
    obtain ⟨huniq, h_step_23599⟩ := aux_sym_1552 M Γ Q A (insert P₀ T) hA hB.aux_sym_939 hB.place P
      (Set.mem_insert_of_mem _ hP) h_step_14678
    have h_step_12739 : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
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
    have h_step_7145 : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b h_step_11398 hQ
      obtain ⟨c, hc, a, h_step_43564, ha⟩ := h_step_23599 ⟨b, hA.le h_step_11398⟩ h_step_11398 hQ
      obtain ⟨c', rfl⟩ := aux_sym_2075 c hc
      refine ⟨c' • a, A.smul_mem h_step_43564 c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have h_step_25255 : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b h_step_11398 h_step_39649
      refine lt_of_le_of_ne (h_step_12739 _ h_step_11398) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b h_step_11398 h1
      exact h_step_39649.ne (AuxNs3477.aux_lem_65 h0 (h_step_25723 b h_step_11398) (h_step_25723 _ hinv))
    have h_step_18606 : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => h_step_7145 b hb (h_step_25255 b hb h)
    have h_step_50797 : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b h_step_11398 h; exact ⟨b, h_step_11398, by simpa using h⟩
      | succ k ih =>
        intro y hy b h_step_11398 h
        have h_step_39649 : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact AuxNs3477.aux_lt_lem_1134 (mul_mem (W.pow_mem h_step_50797 k) hy) hpW
          have h2 := AuxNs3477.aux_lt_lem_185 h_step_18222 h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', h_step_43839, hb'⟩ := h_step_18606 b h_step_11398 h_step_39649
        refine ih y hy b' h_step_43839 ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact AuxNs3477.aux_lt_lem_1134 h_step_20477 (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, h_step_18606, ?_⟩
    intro y hy
    obtain ⟨c, hc, h_step_54585, -⟩ := hA.aux_sym_7565
    obtain ⟨hD, -, h_step_54662⟩ := hb.aux_sym_7071 M c hc
    have h_step_42762 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (h_step_54662 x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (h_step_4233 a ha).2 (h_step_14678 (h_step_54585 hax))
    obtain ⟨s, h_step_33768, hs1, hsy⟩ :=
      ((hb.aux_sym_4512 M.K _ hD.fld_1644 hD.fraction).2.2 P h_step_42762).1 y (h_step_18222 hy)
    obtain ⟨a1, aux_sym_4153, h_step_11729⟩ := (h_step_54662 s).1 h_step_33768
    obtain ⟨a2, aux_sym_2090, h_step_22079⟩ := (h_step_54662 (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible aux_sym_2090 hπ
    obtain ⟨s2, aux_sym_4074⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have h_step_39202 : s2 ∈ A := by rw [aux_sym_4074, mul_smul]; exact A.smul_mem (h_step_54585 h_step_11729) _
    obtain ⟨t1, aux_sym_799⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have h_step_36086 : t1 ∈ A := by rw [aux_sym_799]; exact A.smul_mem (h_step_54585 h_step_22079) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [aux_sym_4074, aux_sym_799, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have h_step_50212 : P.valuation s2 = 1 := by
      rw [aux_sym_4074, Algebra.smul_def, map_mul, h_step_32310 _ (mul_ne_zero u.ne_zero aux_sym_4153), one_mul]
      exact hs1
    have h_step_35857 : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have aux_sym_3246 : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, h_step_39202, by simp⟩
        | succ n ih =>
          obtain ⟨r, h_step_11615, hr⟩ := ih
          rcases lt_or_eq_of_le (h_step_12739 ⟨r, hA.le h_step_11615⟩ h_step_11615) with hlt | heq
          · obtain ⟨b', h_step_43839, hb'⟩ := h_step_7145 r h_step_11615 hlt
            refine ⟨b', h_step_43839, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (AuxNs3477.aux_lt_lem_1134 (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r h_step_11615 heq
            exact absurd ⟨n, r, h_step_11615, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, h_step_14678 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have aux_sym_5952 : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let aux_sym_2443 : A := algebraMap M.O A π
      have h_step_47421 : (aux_sym_2443 : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J aux_sym_2443}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, aux_sym_5952] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply AuxNs3477.aux_lt_lem_185 h_step_18222
          have e : ((z * aux_sym_2443 - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [h_step_47421]
          rw [← e]
          exact hz
        have h_step_2415 : W.valuation ((z : M.K) * p) < 1 := AuxNs3477.aux_lt_lem_1134 (h_step_25723 _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation h_step_2415 hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, h_step_39202⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, h_step_11615, hr⟩ := aux_sym_3246 n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, h_step_11615⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, aux_sym_5952]
        have e : ((⟨r, h_step_11615⟩ * aux_sym_2443 ^ n - ⟨s2, h_step_39202⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [h_step_47421]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, aux_sym_5952] at hmem
      exact absurd h_step_50212 (ne_of_lt hmem)
    obtain ⟨e, r, h_step_11615, hr0, h_step_50125, hr⟩ := h_step_35857
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem h_step_36086 h_step_50125) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine AuxNs3477.aux_lt_lem_1134 ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (h_step_18222 hy)) (h_step_14678 h_step_50125)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, h_step_18606, hsurj⟩ := germ Q A hA hdom
    have h_step_4077 : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, h_step_43564, ha⟩ := hsurj y h_step_4077
    have h_step_24638 : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (AuxNs3477.aux_lt_lem_185 h_step_18222 ha)
    obtain ⟨b', h_step_43839, hb'⟩ := h_step_18606 a h_step_43564 h_step_24638
    refine ⟨π, h_step_23770, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (h_step_42658 _ (AuxNs3477.aux_lt_lem_1134 h_step_20477 ha))
        (h_step_42658 _ (AuxNs3477.aux_lt_lem_1134 h_step_20477 hb'))) (hdom.1 h_step_43839)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨h_step_6581, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' h_step_43269 h_step_2618 => by
        by_cases h : P' = P₀
        · rw [h] at h_step_2618
          have h' := huniq P₀ (Set.mem_insert _ _) h_step_2618
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h h_step_43269
      exact hA.aux_sym_2694 f h_step_6581 a ha haf
    · rintro ⟨a, h_step_43564, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 h_step_43564) (h_step_42658 _ ha)

end aux_sym_5167.AuxNs2369
