module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

variable {k : Type*} [Field k] {a b : ℕ}

private theorem finsupp_eq_lem_161 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt]

def AuxNs1898 (a b : ℕ) (f g : MvPolynomial (Fin 2) k) (wf aux_sym_9138 : ℕ) : Prop :=
  ∀ (n : ℕ) (h : MvPolynomial (Fin 2) k), h.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n →
    wf + aux_sym_9138 < n + a + b → h ∈ Ideal.span {f, g}

theorem AuxNs1898.symm {f g : MvPolynomial (Fin 2) k} {wf aux_sym_9138 : ℕ}
    (H : AuxNs1898 a b f g wf aux_sym_9138) : AuxNs1898 a b g f aux_sym_9138 wf := by
  intro n h hh hn
  have := H n h hh (by omega)
  rwa [Set.pair_comm] at this

theorem of_mvpoly_lem_77 {f g : MvPolynomial (Fin 2) k} {wf aux_sym_9138 : ℕ} (hu : IsUnit f) :
    AuxNs1898 a b f g wf aux_sym_9138 := by
  intro n h _ _
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.mem_span_pair.2 ⟨h * ↑u⁻¹, 0, by simp [mul_assoc]⟩

theorem AuxNs1898.mono {f g g' : MvPolynomial (Fin 2) k} {wf aux_sym_9138 : ℕ}
    (H : AuxNs1898 a b f g' wf aux_sym_9138) (hg' : g' ∈ Ideal.span {f, g}) : AuxNs1898 a b f g wf aux_sym_9138 := by
  intro n h hh hn
  refine (Ideal.span_le.2 ?_) (H n h hh hn)
  exact Set.insert_subset_iff.2 ⟨Ideal.subset_span (Set.mem_insert _ _), Set.singleton_subset_iff.2 hg'⟩

private theorem eq_of_mvpoly_lem_35 {h : MvPolynomial (Fin 2) k} {n : ℕ}
    (hh : h.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n) :
    weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) n h = h := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rfl
  · by_contra aux_sym_8036
    exact hd (hh (Ne.symm aux_sym_8036))

private theorem eq_zero_of_mvpoly_lem_37 {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w) (hn : n < w) :
    weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) n (A * f) = 0 := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [coeff_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).trans (by simp)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · exfalso
      have h1 := hf h0
      have h2 : Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d =
          Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) x.1 + Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) x.2 := by
        rw [← hx, map_add]
      omega
  · rfl

private theorem of_mvpoly_lem_11 {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w) (hn : w ≤ n) :
    weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) n (A * f) =
      weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) (n - w) A * f := by
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d =
          Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) x.1 + Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_pos (by omega)]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d =
          Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) x.1 + Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_neg (by omega), zero_mul]

private theorem mem_of_mvpoly_lem_8 {f A : MvPolynomial (Fin 2) k} {w n : ℕ} (I : Ideal (MvPolynomial (Fin 2) k))
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w) (hfI : f ∈ I) :
    weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) n (A * f) ∈ I := by
  by_cases hn : w ≤ n
  · rw [of_mvpoly_lem_11 hf hn]
    exact I.mul_mem_left _ hfI
  · rw [eq_zero_of_mvpoly_lem_37 hf (by omega)]
    exact I.zero_mem

theorem AuxNs1898.aux_lem_129 {f g₁ g₂ : MvPolynomial (Fin 2) k} {wf w₁ w₂ : ℕ}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) wf)
    (hg₁ : g₁.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w₁)
    (H₁ : AuxNs1898 a b f g₁ wf w₁) (H₂ : AuxNs1898 a b f g₂ wf w₂) :
    AuxNs1898 a b f (g₁ * g₂) wf (w₁ + w₂) := by
  intro n h hh hn
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 (H₁ n h hh (by omega))
  have hsplit : h = weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) n (A * f) +
      weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) n (B * g₁) := by
    rw [← map_add, hAB, eq_of_mvpoly_lem_35 hh]
  rw [hsplit]
  refine add_mem (mem_of_mvpoly_lem_8 _ hf (Ideal.subset_span (Set.mem_insert _ _))) ?_
  by_cases hle : w₁ ≤ n
  · rw [of_mvpoly_lem_11 hg₁ hle]
    obtain ⟨C, D, hCD⟩ := Ideal.mem_span_pair.1
      (H₂ (n - w₁) _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (by omega))
    rw [← hCD]
    exact Ideal.mem_span_pair.2 ⟨C * g₁, D, by ring⟩
  · rw [eq_zero_of_mvpoly_lem_37 hg₁ (by omega)]
    exact Ideal.zero_mem _

private theorem iff_of_mvpoly_lem_33 {φ : MvPolynomial (Fin 2) k} : X 0 ∣ φ ↔ ∀ e ∈ φ.support, e 0 ≠ 0 := by
  have hs : ({X 0} : Set (MvPolynomial (Fin 2) k)) = X '' {0} := Set.image_singleton.symm
  rw [← Ideal.mem_span_singleton, hs, mem_ideal_span_X_image]
  simp

private theorem mvpoly_lem_264 : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) k) := by
  intro hu
  have := iff_of_mvpoly_lem_33.1 (isUnit_iff_dvd_one.1 hu) 0
    (by simp)
  simp at this

private theorem coeff_finsupp_of_mvpoly_lem_4 (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n) :
    X 0 ∣ φ - monomial (Finsupp.single (1 : Fin 2) (n / b)) (φ.coeff (Finsupp.single (1 : Fin 2) (n / b))) := by
  rw [iff_of_mvpoly_lem_33]
  intro e he h0
  rw [mem_support_iff, coeff_sub, coeff_monomial] at he
  have he1 : e = Finsupp.single (1 : Fin 2) (e 1) := by
    ext i
    fin_cases i <;> simp [h0]
  by_cases hed : Finsupp.single (1 : Fin 2) (n / b) = e
  · rw [if_pos hed, hed, sub_self] at he
    exact he rfl
  · rw [if_neg hed, sub_zero] at he
    have hw := hφ he
    rw [finsupp_eq_lem_161, h0, zero_mul, zero_add] at hw
    have h1 : e 1 = n / b := by rw [← hw, Nat.mul_div_cancel _ hb]
    apply hed
    rw [he1, h1]

private theorem coeff_finsupp_ne_zero_of_mvpoly_lem_3 (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n) (h : ¬ X 0 ∣ φ) :
    φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0 := by
  intro h0
  apply h
  have := coeff_finsupp_of_mvpoly_lem_4 hb hφ
  rwa [h0, monomial_zero, sub_zero] at this

private theorem eq_of_mvpoly_coeff_lem_15 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n) (hc : φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0) :
    n / b * b = n := by
  have := hφ hc
  rw [finsupp_eq_lem_161] at this
  simpa using this

private theorem mvpoly_lem_220 :
    (X 0 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) a :=
  isWeightedHomogeneous_monomial _ _ _ (by rw [finsupp_eq_lem_161]; simp)

private theorem ne_zero_of_mvpoly_lem_10 {g₁ : MvPolynomial (Fin 2) k} {w : ℕ}
    (h : (X 0 * g₁).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w) :
    g₁.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (w - a) ∧ (g₁ ≠ 0 → a ≤ w) := by
  have key : ∀ d, g₁.coeff d ≠ 0 → Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d + a = w := by
    intro d hd
    have aux_sym_8036 : (X 0 * g₁).coeff (d + Finsupp.single (0 : Fin 2) 1) ≠ (0 : k) := by rwa [mul_comm, coeff_mul_X]
    have hw := h aux_sym_8036
    rw [map_add, finsupp_eq_lem_161 (d := Finsupp.single (0 : Fin 2) 1)] at hw
    simpa using hw
  refine ⟨?_, fun aux_sym_8036 => ?_⟩
  · intro d hd
    have := key d hd
    omega
  · obtain ⟨d, hd⟩ := ne_zero_iff.1 aux_sym_8036
    have := key d hd
    omega

private theorem of_mvpoly_lem_38 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h₁ : φ.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n) (h₂ : ψ.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n) :
    (φ - ψ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) n := by
  intro d hd
  rw [coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact h₂ hd
  · exact h₁ h

theorem of_mvpoly_lem_302 (hb : 0 < b) {f : MvPolynomial (Fin 2) k} {wf : ℕ}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) wf) (h_step_35875 : ¬ X 0 ∣ f) :
    AuxNs1898 a b f (X 0) wf a := by
  intro n h hh hn
  obtain ⟨q, hq⟩ := coeff_finsupp_of_mvpoly_lem_4 hb hh
  obtain ⟨r, hr⟩ := coeff_finsupp_of_mvpoly_lem_4 hb hf
  have hc := coeff_finsupp_ne_zero_of_mvpoly_lem_3 hb hf h_step_35875
  have hmf := eq_of_mvpoly_coeff_lem_15 hf hc
  have hmem : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) ∈
      Ideal.span {f, X 0} := by
    by_cases h0 : h.coeff (Finsupp.single (1 : Fin 2) (n / b)) = 0
    · rw [h0, monomial_zero]
      exact Ideal.zero_mem _
    · have hnb := eq_of_mvpoly_coeff_lem_15 hh h0
      have hle : wf / b ≤ n / b := by
        by_contra hlt
        push_neg at hlt
        have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul, hnb, hmf] at this
        omega
      have hM : monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) = f - X 0 * r := by
        rw [← hr]
        ring
      have hsplit : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) =
          monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
              (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) *
            monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := by
        rw [monomial_mul, ← Finsupp.single_add, Nat.sub_add_cancel hle, div_mul_cancel₀ _ hc]
      have key : monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * f +
          -(monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * r) * X 0 ∈
          Ideal.span {f, X 0} := Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
      convert key using 1
      rw [hsplit, hM]
      ring
  rw [sub_eq_iff_eq_add.1 hq]
  refine add_mem ?_ hmem
  rw [mul_comm]
  exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

theorem of_mvpoly_lem_395 (hb : 0 < b) {f g g₁ : MvPolynomial (Fin 2) k} {wf aux_sym_9138 : ℕ}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) wf) (hg : g.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_9138)
    (hfg : IsRelPrime f g) (h_step_35875 : ¬ X 0 ∣ f) (hg₁ : g = X 0 * g₁)
    (IH : a ≤ aux_sym_9138 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_9138 - a) →
      IsRelPrime f g₂ → AuxNs1898 a b f g₂ wf (aux_sym_9138 - a)) :
    AuxNs1898 a b f g wf aux_sym_9138 := by
  subst hg₁
  obtain ⟨h₁, h₂⟩ := ne_zero_of_mvpoly_lem_10 hg
  by_cases h0 : g₁ = 0
  · subst h0
    exact of_mvpoly_lem_77 (hfg dvd_rfl (by rw [mul_zero]; exact dvd_zero f))
  have hle := h₂ h0
  have H := AuxNs1898.aux_lem_129 hf mvpoly_lem_220 (of_mvpoly_lem_302 hb hf h_step_35875)
    (IH hle g₁ h₁ fun d hd₁ hd₂ => hfg hd₁ (dvd_mul_of_dvd_right hd₂ _))
  rwa [Nat.add_sub_cancel' hle] at H

theorem of_mvpoly_lem_203 (hb : 0 < b) {f g : MvPolynomial (Fin 2) k} {wf aux_sym_9138 : ℕ}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) wf) (hg : g.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_9138)
    (hfg : IsRelPrime f g) (h_step_35875 : ¬ X 0 ∣ f) (h_step_22154 : ¬ X 0 ∣ g) (hle : wf ≤ aux_sym_9138)
    (IH : a ≤ aux_sym_9138 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_9138 - a) →
      IsRelPrime f g₂ → AuxNs1898 a b f g₂ wf (aux_sym_9138 - a)) :
    AuxNs1898 a b f g wf aux_sym_9138 := by
  have hc := coeff_finsupp_ne_zero_of_mvpoly_lem_3 hb hf h_step_35875
  have he := coeff_finsupp_ne_zero_of_mvpoly_lem_3 hb hg h_step_22154
  have hmf := eq_of_mvpoly_coeff_lem_15 hf hc
  have hng := eq_of_mvpoly_coeff_lem_15 hg he
  have hmn : wf / b ≤ aux_sym_9138 / b := Nat.div_le_div_right hle
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (Fin 2) k, t = monomial (Finsupp.single (1 : Fin 2) (aux_sym_9138 / b - wf / b))
      (g.coeff (Finsupp.single (1 : Fin 2) (aux_sym_9138 / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := ⟨_, rfl⟩
  have h_step_50472 : t.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_9138 - wf) := by
    have hw : (aux_sym_9138 / b - wf / b) * b = aux_sym_9138 - wf := by rw [Nat.sub_mul, hng, hmf]
    rw [ht]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [finsupp_eq_lem_161]; simpa using hw)
  have htf : (t * f).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_9138 := by
    have := h_step_50472.mul hf
    rwa [Nat.sub_add_cancel hle] at this
  obtain ⟨g', hg'⟩ : ∃ g' : MvPolynomial (Fin 2) k, g' = g - t * f := ⟨_, rfl⟩
  have h_step_54284 : g'.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_9138 := hg' ▸ of_mvpoly_lem_38 hg htf
  have h_step_36023 : g'.coeff (Finsupp.single (1 : Fin 2) (aux_sym_9138 / b)) = 0 := by
    have hs : Finsupp.single (1 : Fin 2) (aux_sym_9138 / b) =
        Finsupp.single (1 : Fin 2) (aux_sym_9138 / b - wf / b) + Finsupp.single (1 : Fin 2) (wf / b) := by
      rw [← Finsupp.single_add, Nat.sub_add_cancel hmn]
    have key : (t * f).coeff (Finsupp.single (1 : Fin 2) (aux_sym_9138 / b)) = g.coeff (Finsupp.single (1 : Fin 2) (aux_sym_9138 / b)) := by
      rw [ht, hs, coeff_monomial_mul, ← hs, div_mul_cancel₀ _ hc]
    rw [hg', coeff_sub, key, sub_self]
  have hgt : g = g' + t * f := by rw [hg']; ring
  by_cases hg0 : g' = 0
  · exact of_mvpoly_lem_77 (hfg dvd_rfl ⟨t, by rw [hgt, hg0, zero_add, mul_comm]⟩)
  obtain ⟨q, hq⟩ : X 0 ∣ g' := by
    have := coeff_finsupp_of_mvpoly_lem_4 hb h_step_54284
    rwa [h_step_36023, monomial_zero, sub_zero] at this
  have hrel : IsRelPrime f g' := fun d hd₁ hd₂ =>
    hfg hd₁ (by rw [hgt]; exact dvd_add hd₂ (dvd_mul_of_dvd_right hd₁ t))
  refine (of_mvpoly_lem_395 hb hf h_step_54284 hrel h_step_35875 hq IH).mono ?_
  rw [hg']
  exact Ideal.mem_span_pair.2 ⟨-t, 1, by ring⟩

theorem mvpoly_eq_lem_78 (ha : 0 < a) (hb : 0 < b) :
    ∀ (N : ℕ) (f g : MvPolynomial (Fin 2) k) (wf aux_sym_9138 : ℕ), wf + aux_sym_9138 = N →
      f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) wf → g.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_9138 →
      IsRelPrime f g → AuxNs1898 a b f g wf aux_sym_9138 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro f g wf aux_sym_9138 hN hf hg hfg
  have IH' : ∀ (f' g' : MvPolynomial (Fin 2) k) (wf' h_step_8209 : ℕ), wf' + h_step_8209 < N →
      f'.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) wf' → g'.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) h_step_8209 →
      IsRelPrime f' g' → AuxNs1898 a b f' g' wf' h_step_8209 :=
    fun f' g' wf' h_step_8209 hlt => IH _ hlt f' g' wf' h_step_8209 rfl
  by_cases h_step_35875 : X 0 ∣ f
  · obtain ⟨f₁, hf₁⟩ := h_step_35875
    have h_step_22154 : ¬ X 0 ∣ g := fun hd => mvpoly_lem_264 (hfg ⟨f₁, hf₁⟩ hd)
    exact (of_mvpoly_lem_395 hb hg hf hfg.symm h_step_22154 hf₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm
  by_cases h_step_22154 : X 0 ∣ g
  · obtain ⟨g₁, hg₁⟩ := h_step_22154
    exact of_mvpoly_lem_395 hb hf hg hfg h_step_35875 hg₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  rcases le_total wf aux_sym_9138 with hle | hle
  · exact of_mvpoly_lem_203 hb hf hg hfg h_step_35875 h_step_22154 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  · exact (of_mvpoly_lem_203 hb hg hf hfg.symm h_step_22154 h_step_35875 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm

theorem aux_sym_9890 : auxDef_13564 := by
  intro p _ a b wf aux_sym_9138 K f g i ha hb _ hf hg hfg hK
  have hX : (X i ^ K : aux_sym_7579 p).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_5167.AuxNs191.wt a b i * K) := by
    rw [X_pow_eq_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [finsupp_eq_lem_161]; fin_cases i <;> simp [aux_sym_5167.AuxNs191.wt, mul_comm])
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1
    (mvpoly_eq_lem_78 ha hb _ f g wf aux_sym_9138 rfl hf hg hfg _ _ hX hK)
  exact ⟨A, B, hAB.symm⟩

end aux_sym_5167.AuxNs191.aux_sym_9507
