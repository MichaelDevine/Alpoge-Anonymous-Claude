module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

variable {k : Type*} [Field k] {a b : ℕ}

private theorem witt_subspace_eq_lem_3140 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic2.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic2.Roth.wt]

def WittSubspaceNs302 (a b : ℕ) (f g : MvPolynomial (Fin 2) k) (wf matrixDef_798 : ℕ) : Prop :=
  ∀ (n : ℕ) (h : MvPolynomial (Fin 2) k), h.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n →
    wf + matrixDef_798 < n + a + b → h ∈ Ideal.span {f, g}

theorem WittSubspaceNs302.symm {f g : MvPolynomial (Fin 2) k} {wf matrixDef_798 : ℕ}
    (H : WittSubspaceNs302 a b f g wf matrixDef_798) : WittSubspaceNs302 a b g f matrixDef_798 wf := by
  intro n h hh hn
  have := H n h hh (by omega)
  rwa [Set.pair_comm] at this

theorem witt_subspace_prop_of_mvpoly_poly_lem_64 {f g : MvPolynomial (Fin 2) k} {wf matrixDef_798 : ℕ} (hu : IsUnit f) :
    WittSubspaceNs302 a b f g wf matrixDef_798 := by
  intro n h _ _
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.mem_span_pair.2 ⟨h * ↑u⁻¹, 0, by simp [mul_assoc]⟩

theorem WittSubspaceNs302.mono {f g g' : MvPolynomial (Fin 2) k} {wf matrixDef_798 : ℕ}
    (H : WittSubspaceNs302 a b f g' wf matrixDef_798) (hg' : g' ∈ Ideal.span {f, g}) : WittSubspaceNs302 a b f g wf matrixDef_798 := by
  intro n h hh hn
  refine (Ideal.span_le.2 ?_) (H n h hh hn)
  exact Set.insert_subset_iff.2 ⟨Ideal.subset_span (Set.mem_insert _ _), Set.singleton_subset_iff.2 hg'⟩

private theorem witt_subspace_eq_of_mvpoly_poly_lem_62 {h : MvPolynomial (Fin 2) k} {n : ℕ}
    (hh : h.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n) :
    weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) n h = h := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rfl
  · by_contra coeff_ne_zero_of_val_lem
    exact hd (hh (Ne.symm coeff_ne_zero_of_val_lem))

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_62 {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w) (hn : n < w) :
    weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) n (A * f) = 0 := by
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
      have h2 : Finsupp.weight (Arithmetic2.Roth.wt a b) d =
          Finsupp.weight (Arithmetic2.Roth.wt a b) x.1 + Finsupp.weight (Arithmetic2.Roth.wt a b) x.2 := by
        rw [← hx, map_add]
      omega
  · rfl

private theorem witt_subspace_eq_of_mvpoly_poly_lem_16 {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w) (hn : w ≤ n) :
    weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) n (A * f) =
      weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) (n - w) A * f := by
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (Arithmetic2.Roth.wt a b) d =
          Finsupp.weight (Arithmetic2.Roth.wt a b) x.1 + Finsupp.weight (Arithmetic2.Roth.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_pos (by omega)]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (Arithmetic2.Roth.wt a b) d =
          Finsupp.weight (Arithmetic2.Roth.wt a b) x.1 + Finsupp.weight (Arithmetic2.Roth.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_neg (by omega), zero_mul]

private theorem witt_subspace_mem_of_mvpoly_poly_lem_8 {f A : MvPolynomial (Fin 2) k} {w n : ℕ} (I : Ideal (MvPolynomial (Fin 2) k))
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w) (hfI : f ∈ I) :
    weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) n (A * f) ∈ I := by
  by_cases hn : w ≤ n
  · rw [witt_subspace_eq_of_mvpoly_poly_lem_16 hf hn]
    exact I.mul_mem_left _ hfI
  · rw [witt_subspace_eq_zero_of_mvpoly_poly_lem_62 hf (by omega)]
    exact I.zero_mem

theorem WittSubspaceNs302.core_arithmetic_eq_lem_72 {f g₁ g₂ : MvPolynomial (Fin 2) k} {wf w₁ w₂ : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) wf)
    (hg₁ : g₁.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w₁)
    (H₁ : WittSubspaceNs302 a b f g₁ wf w₁) (H₂ : WittSubspaceNs302 a b f g₂ wf w₂) :
    WittSubspaceNs302 a b f (g₁ * g₂) wf (w₁ + w₂) := by
  intro n h hh hn
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 (H₁ n h hh (by omega))
  have hsplit : h = weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) n (A * f) +
      weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) n (B * g₁) := by
    rw [← map_add, hAB, witt_subspace_eq_of_mvpoly_poly_lem_62 hh]
  rw [hsplit]
  refine add_mem (witt_subspace_mem_of_mvpoly_poly_lem_8 _ hf (Ideal.subset_span (Set.mem_insert _ _))) ?_
  by_cases hle : w₁ ≤ n
  · rw [witt_subspace_eq_of_mvpoly_poly_lem_16 hg₁ hle]
    obtain ⟨C, D, hCD⟩ := Ideal.mem_span_pair.1
      (H₂ (n - w₁) _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (by omega))
    rw [← hCD]
    exact Ideal.mem_span_pair.2 ⟨C * g₁, D, by ring⟩
  · rw [witt_subspace_eq_zero_of_mvpoly_poly_lem_62 hg₁ (by omega)]
    exact Ideal.zero_mem _

private theorem mvpoly_poly_supp_iff_lem_4 {φ : MvPolynomial (Fin 2) k} : X 0 ∣ φ ↔ ∀ e ∈ φ.support, e 0 ≠ 0 := by
  have hs : ({X 0} : Set (MvPolynomial (Fin 2) k)) = X '' {0} := Set.image_singleton.symm
  rw [← Ideal.mem_span_singleton, hs, mem_ideal_span_X_image]
  simp

private theorem mvpoly_poly_eq_lem_2178 : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) k) := by
  intro hu
  have := mvpoly_poly_supp_iff_lem_4.1 (isUnit_iff_dvd_one.1 hu) 0
    (by simp)
  simp at this

private theorem coeff_dvd_of_mvpoly_poly_lem_4 (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n) :
    X 0 ∣ φ - monomial (Finsupp.single (1 : Fin 2) (n / b)) (φ.coeff (Finsupp.single (1 : Fin 2) (n / b))) := by
  rw [mvpoly_poly_supp_iff_lem_4]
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
    rw [witt_subspace_eq_lem_3140, h0, zero_mul, zero_add] at hw
    have h1 : e 1 = n / b := by rw [← hw, Nat.mul_div_cancel _ hb]
    apply hed
    rw [he1, h1]

private theorem coeff_ne_zero_of_mvpoly_poly_lem_10 (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n) (h : ¬ X 0 ∣ φ) :
    φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0 := by
  intro h0
  apply h
  have := coeff_dvd_of_mvpoly_poly_lem_4 hb hφ
  rwa [h0, monomial_zero, sub_zero] at this

private theorem witt_subspace_eq_of_mvpoly_poly_lem_466 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n) (hc : φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0) :
    n / b * b = n := by
  have := hφ hc
  rw [witt_subspace_eq_lem_3140] at this
  simpa using this

private theorem mvpoly_poly_weighted_homog_prop_lem_16 :
    (X 0 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) a :=
  isWeightedHomogeneous_monomial _ _ _ (by rw [witt_subspace_eq_lem_3140]; simp)

private theorem weighted_homog_ne_zero_of_mvpoly_poly_lem {g₁ : MvPolynomial (Fin 2) k} {w : ℕ}
    (h : (X 0 * g₁).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w) :
    g₁.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (w - a) ∧ (g₁ ≠ 0 → a ≤ w) := by
  have key : ∀ d, g₁.coeff d ≠ 0 → Finsupp.weight (Arithmetic2.Roth.wt a b) d + a = w := by
    intro d hd
    have coeff_ne_zero_of_val_lem : (X 0 * g₁).coeff (d + Finsupp.single (0 : Fin 2) 1) ≠ (0 : k) := by rwa [mul_comm, coeff_mul_X]
    have hw := h coeff_ne_zero_of_val_lem
    rw [map_add, witt_subspace_eq_lem_3140 (d := Finsupp.single (0 : Fin 2) 1)] at hw
    simpa using hw
  refine ⟨?_, fun coeff_ne_zero_of_val_lem => ?_⟩
  · intro d hd
    have := key d hd
    omega
  · obtain ⟨d, hd⟩ := ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have := key d hd
    omega

private theorem weighted_homog_prop_of_mvpoly_poly_lem_8 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h₁ : φ.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n) (h₂ : ψ.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n) :
    (φ - ψ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) n := by
  intro d hd
  rw [coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact h₂ hd
  · exact h₁ h

theorem witt_subspace_prop_of_mvpoly_poly_lem_236 (hb : 0 < b) {f : MvPolynomial (Fin 2) k} {wf : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) wf) (h_fin_place_prod_eq_hyp_2 : ¬ X 0 ∣ f) :
    WittSubspaceNs302 a b f (X 0) wf a := by
  intro n h hh hn
  obtain ⟨q, hq⟩ := coeff_dvd_of_mvpoly_poly_lem_4 hb hh
  obtain ⟨r, hr⟩ := coeff_dvd_of_mvpoly_poly_lem_4 hb hf
  have hc := coeff_ne_zero_of_mvpoly_poly_lem_10 hb hf h_fin_place_prod_eq_hyp_2
  have hmf := witt_subspace_eq_of_mvpoly_poly_lem_466 hf hc
  have hmem : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) ∈
      Ideal.span {f, X 0} := by
    by_cases h0 : h.coeff (Finsupp.single (1 : Fin 2) (n / b)) = 0
    · rw [h0, monomial_zero]
      exact Ideal.zero_mem _
    · have hnb := witt_subspace_eq_of_mvpoly_poly_lem_466 hh h0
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

theorem witt_subspace_prop_of_mvpoly_poly_lem_314 (hb : 0 < b) {f g g₁ : MvPolynomial (Fin 2) k} {wf matrixDef_798 : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) wf) (hg : g.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) matrixDef_798)
    (hfg : IsRelPrime f g) (h_fin_place_prod_eq_hyp_2 : ¬ X 0 ∣ f) (hg₁ : g = X 0 * g₁)
    (IH : a ≤ matrixDef_798 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (matrixDef_798 - a) →
      IsRelPrime f g₂ → WittSubspaceNs302 a b f g₂ wf (matrixDef_798 - a)) :
    WittSubspaceNs302 a b f g wf matrixDef_798 := by
  subst hg₁
  obtain ⟨h₁, h₂⟩ := weighted_homog_ne_zero_of_mvpoly_poly_lem hg
  by_cases h0 : g₁ = 0
  · subst h0
    exact witt_subspace_prop_of_mvpoly_poly_lem_64 (hfg dvd_rfl (by rw [mul_zero]; exact dvd_zero f))
  have hle := h₂ h0
  have H := WittSubspaceNs302.core_arithmetic_eq_lem_72 hf mvpoly_poly_weighted_homog_prop_lem_16 (witt_subspace_prop_of_mvpoly_poly_lem_236 hb hf h_fin_place_prod_eq_hyp_2)
    (IH hle g₁ h₁ fun d hd₁ hd₂ => hfg hd₁ (dvd_mul_of_dvd_right hd₂ _))
  rwa [Nat.add_sub_cancel' hle] at H

theorem witt_subspace_prop_of_mvpoly_poly_lem_154 (hb : 0 < b) {f g : MvPolynomial (Fin 2) k} {wf matrixDef_798 : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) wf) (hg : g.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) matrixDef_798)
    (hfg : IsRelPrime f g) (h_fin_place_prod_eq_hyp_2 : ¬ X 0 ∣ f) (h_eq_hyp_3916 : ¬ X 0 ∣ g) (hle : wf ≤ matrixDef_798)
    (IH : a ≤ matrixDef_798 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (matrixDef_798 - a) →
      IsRelPrime f g₂ → WittSubspaceNs302 a b f g₂ wf (matrixDef_798 - a)) :
    WittSubspaceNs302 a b f g wf matrixDef_798 := by
  have hc := coeff_ne_zero_of_mvpoly_poly_lem_10 hb hf h_fin_place_prod_eq_hyp_2
  have he := coeff_ne_zero_of_mvpoly_poly_lem_10 hb hg h_eq_hyp_3916
  have hmf := witt_subspace_eq_of_mvpoly_poly_lem_466 hf hc
  have hng := witt_subspace_eq_of_mvpoly_poly_lem_466 hg he
  have hmn : wf / b ≤ matrixDef_798 / b := Nat.div_le_div_right hle
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (Fin 2) k, t = monomial (Finsupp.single (1 : Fin 2) (matrixDef_798 / b - wf / b))
      (g.coeff (Finsupp.single (1 : Fin 2) (matrixDef_798 / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := ⟨_, rfl⟩
  have h_step_hyp_57022 : t.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (matrixDef_798 - wf) := by
    have hw : (matrixDef_798 / b - wf / b) * b = matrixDef_798 - wf := by rw [Nat.sub_mul, hng, hmf]
    rw [ht]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [witt_subspace_eq_lem_3140]; simpa using hw)
  have htf : (t * f).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) matrixDef_798 := by
    have := h_step_hyp_57022.mul hf
    rwa [Nat.sub_add_cancel hle] at this
  obtain ⟨g', hg'⟩ : ∃ g' : MvPolynomial (Fin 2) k, g' = g - t * f := ⟨_, rfl⟩
  have h_step_hyp_61350 : g'.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) matrixDef_798 := hg' ▸ weighted_homog_prop_of_mvpoly_poly_lem_8 hg htf
  have h_step_hyp_40776 : g'.coeff (Finsupp.single (1 : Fin 2) (matrixDef_798 / b)) = 0 := by
    have hs : Finsupp.single (1 : Fin 2) (matrixDef_798 / b) =
        Finsupp.single (1 : Fin 2) (matrixDef_798 / b - wf / b) + Finsupp.single (1 : Fin 2) (wf / b) := by
      rw [← Finsupp.single_add, Nat.sub_add_cancel hmn]
    have key : (t * f).coeff (Finsupp.single (1 : Fin 2) (matrixDef_798 / b)) = g.coeff (Finsupp.single (1 : Fin 2) (matrixDef_798 / b)) := by
      rw [ht, hs, coeff_monomial_mul, ← hs, div_mul_cancel₀ _ hc]
    rw [hg', coeff_sub, key, sub_self]
  have hgt : g = g' + t * f := by rw [hg']; ring
  by_cases hg0 : g' = 0
  · exact witt_subspace_prop_of_mvpoly_poly_lem_64 (hfg dvd_rfl ⟨t, by rw [hgt, hg0, zero_add, mul_comm]⟩)
  obtain ⟨q, hq⟩ : X 0 ∣ g' := by
    have := coeff_dvd_of_mvpoly_poly_lem_4 hb h_step_hyp_61350
    rwa [h_step_hyp_40776, monomial_zero, sub_zero] at this
  have hrel : IsRelPrime f g' := fun d hd₁ hd₂ =>
    hfg hd₁ (by rw [hgt]; exact dvd_add hd₂ (dvd_mul_of_dvd_right hd₁ t))
  refine (witt_subspace_prop_of_mvpoly_poly_lem_314 hb hf h_step_hyp_61350 hrel h_fin_place_prod_eq_hyp_2 hq IH).mono ?_
  rw [hg']
  exact Ideal.mem_span_pair.2 ⟨-t, 1, by ring⟩

theorem mvpoly_poly_weighted_homog_eq_lem_4 (ha : 0 < a) (hb : 0 < b) :
    ∀ (N : ℕ) (f g : MvPolynomial (Fin 2) k) (wf matrixDef_798 : ℕ), wf + matrixDef_798 = N →
      f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) wf → g.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) matrixDef_798 →
      IsRelPrime f g → WittSubspaceNs302 a b f g wf matrixDef_798 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro f g wf matrixDef_798 hN hf hg hfg
  have IH' : ∀ (f' g' : MvPolynomial (Fin 2) k) (wf' h_step_hyp_9346 : ℕ), wf' + h_step_hyp_9346 < N →
      f'.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) wf' → g'.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) h_step_hyp_9346 →
      IsRelPrime f' g' → WittSubspaceNs302 a b f' g' wf' h_step_hyp_9346 :=
    fun f' g' wf' h_step_hyp_9346 hlt => IH _ hlt f' g' wf' h_step_hyp_9346 rfl
  by_cases h_fin_place_prod_eq_hyp_2 : X 0 ∣ f
  · obtain ⟨f₁, hf₁⟩ := h_fin_place_prod_eq_hyp_2
    have h_eq_hyp_3916 : ¬ X 0 ∣ g := fun hd => mvpoly_poly_eq_lem_2178 (hfg ⟨f₁, hf₁⟩ hd)
    exact (witt_subspace_prop_of_mvpoly_poly_lem_314 hb hg hf hfg.symm h_eq_hyp_3916 hf₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm
  by_cases h_eq_hyp_3916 : X 0 ∣ g
  · obtain ⟨g₁, hg₁⟩ := h_eq_hyp_3916
    exact witt_subspace_prop_of_mvpoly_poly_lem_314 hb hf hg hfg h_fin_place_prod_eq_hyp_2 hg₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  rcases le_total wf matrixDef_798 with hle | hle
  · exact witt_subspace_prop_of_mvpoly_poly_lem_154 hb hf hg hfg h_fin_place_prod_eq_hyp_2 h_eq_hyp_3916 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  · exact (witt_subspace_prop_of_mvpoly_poly_lem_154 hb hg hf hfg.symm h_eq_hyp_3916 h_fin_place_prod_eq_hyp_2 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm

theorem weighted_homog_eq_lem_30 : IdealMatrixDetStruct := by
  intro p _ a b wf matrixDef_798 K f g i ha hb _ hf hg hfg hK
  have hX : (X i ^ K : MatrixLinearNs1918 p).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (Arithmetic2.Roth.wt a b i * K) := by
    rw [X_pow_eq_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [witt_subspace_eq_lem_3140]; fin_cases i <;> simp [Arithmetic2.Roth.wt, mul_comm])
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1
    (mvpoly_poly_weighted_homog_eq_lem_4 ha hb _ f g wf matrixDef_798 rfl hf hg hfg _ _ hX hK)
  exact ⟨A, B, hAB.symm⟩

end Arithmetic2.Roth.WittSubspaceNs1056
