import Proofs.NumberField.NumberFieldPlaceMvpoly82

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946 MvPolynomial

namespace AuxNs6327

variable {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787]

omit [NumberField E] in
lemma aeval_eq_of_mvpoly_lem_89 {ι : Type} (x : ι → E) (p : MvPolynomial ι ℤ) :
    aeval (fun i => up (x i)) p = up (aeval x p) :=
  MvPolynomial.aeval_algebraMap_apply aux_sym_7787 x p

lemma aux_eq_lem_16050 {s : ℕ} (b w : Fin s → E) (π : Fin s × Fin s) :
    aux_sym_326 (fun i => up (b i)) (fun i => up (w i)) π = up (aux_sym_326 b w π) := by
  simp [aux_sym_326]

lemma aux_sym_158 {v : AbsoluteValue aux_sym_7787 ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (aux_sym_6589 : ∀ a : E, v (up a) = l a ^ t) (x y : E) :
    (v (up x) ≤ v (up y) ↔ l x ≤ l y) ∧ (v (up x) < v (up y) ↔ l x < l y) := by
  rw [aux_sym_6589, aux_sym_6589]
  exact ⟨Real.rpow_le_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht,
    Real.rpow_lt_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht⟩

lemma of_place_lem_21 {v : AbsoluteValue aux_sym_7787 ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (aux_sym_6589 : ∀ a : E, v (up a) = l a ^ t) {s r : ℕ} (b : Fin s → E) (u : Fin r → Fin s → E) (p : ℕ)
    (h : AuxNs38 l b u p) : AuxNs38 v (fun i => up (b i)) (fun a i => up (u a i)) p := by
  have le := fun x y => (aux_sym_158 ht aux_sym_6589 x y).1
  have lt := fun x y => (aux_sym_158 ht aux_sym_6589 x y).2
  have eq : ∀ x y : E, v (up x) = v (up y) → l x = l y := fun x y h =>
    le_antisymm ((le x y).1 h.le) ((le y x).1 h.ge)
  have e1 : v (up (1 : E)) = 1 := by simp
  have l1 : l (1 : E) = 1 := map_one l
  obtain ⟨⟨ρ, c0, h1, h2, h3⟩, hc, hu, hr⟩ := h
  refine ⟨⟨fun a => up (ρ a), fun π => up (c0 π), fun a => ?_, fun π => ?_, fun a π => ?_⟩,
    fun a i => ?_, fun a i hi => ?_, fun a i j l' hj hl heq => ?_⟩
  · have hx : (p : aux_sym_7787) * up (ρ a) = up ((p : E) * ρ a) := by simp
    show v ((p : aux_sym_7787) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h1 a).trans_eq l1.symm)).trans_eq e1
  · exact ((le _ 1).2 ((h2 π).trans_eq l1.symm)).trans_eq e1
  · have hx : aux_sym_326 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a) =
        up (aux_sym_326 b (u a) π - c0 π * ρ a) := by simp [aux_sym_326]
    show v (aux_sym_326 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h3 a π).trans_eq l1.symm)).trans_eq e1
  · have hx : (p : aux_sym_7787) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : aux_sym_7787) * up (u a i)) ≤ v (up (b i))
    rw [hx]; exact (le _ _).2 (hc a i)
  · have h_step_48525 : l (b i) = 1 := (eq (b i) 1 (hi.trans e1.symm)).trans l1
    have hx : (p : aux_sym_7787) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : aux_sym_7787) * up (u a i)) < 1
    rw [hx]; exact ((lt _ 1).2 ((hu a i h_step_48525).trans_eq l1.symm)).trans_eq e1
  · have hb1 : up (b i) - up (b j) = up (b i - b j) := by simp
    have hb2 : up (b i) - up (b l') = up (b i - b l') := by simp
    have heq' : l (b i - b j) = l (b i - b l') := eq _ _ (by rw [← hb1, ← hb2]; exact heq)
    have hx : (p : aux_sym_7787) * (aux_sym_326 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        aux_sym_326 (fun i => up (b i)) (fun i => up (u a i)) (i, l')) =
        up ((p : E) * (aux_sym_326 b (u a) (i, j) - aux_sym_326 b (u a) (i, l'))) := by simp [aux_sym_326]
    show v ((p : aux_sym_7787) * (aux_sym_326 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        aux_sym_326 (fun i => up (b i)) (fun i => up (u a i)) (i, l'))) < 1
    rw [hx]; exact ((lt _ 1).2 ((hr a i j l' hj hl heq').trans_eq l1.symm)).trans_eq e1

end AuxNs6327

open AuxNs6327 in
theorem aux_lem_15642 : AuxNs6327 := by
  intro aux_sym_5374 h_step_1523 hE d s A ε hε
  obtain ⟨D, hD⟩ := h_step_1523 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_step_1054, aux_sym_5944⟩ := hE D s A (ε / (s * D + 1)) hε'
  refine ⟨Z, h_step_1054, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_step_10826, hFE, h_step_36039, hγ⟩ := hD F hF b hb
  choose b' hb' using h_step_36039
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have aux_sym_8036 : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨aux_sym_6200, aux_sym_4620⟩, h_step_12015, h_step_12022, aux_sym_7774⟩ := aux_sym_5944 E b' h_step_10826 hinj aux_sym_8036
  have h_step_8519 : 0 ≤ ht (fun i => up (b' i)) :=
    (aux_sym_5374.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (aux_sym_5374.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_10826) h_step_8519
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v aux_sym_6589 p hp hvp => ?_⟩⟩
  · have h_step_51736 : aeval b' p = 0 := (algebraMap E aux_sym_7787).injective (by rw [map_zero, ← h0]; exact (aeval_eq_of_mvpoly_lem_89 b' p).symm)
    have := aux_sym_6200 a p hp h_step_51736
    have hg : ∀ i, aux_sym_5438 (fun i => up (b' i)) p i = up (aux_sym_5438 b' p i) := fun i => aeval_eq_of_mvpoly_lem_89 b' (pderiv i p)
    calc ∑ i, up (u a i) * aux_sym_5438 (fun i => up (b' i)) p i = ∑ i, up (u a i * aux_sym_5438 b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * aux_sym_5438 b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E aux_sym_7787)
  · rcases aux_sym_4620 n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_eq_of_mvpoly_lem_89 (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E aux_sym_7787))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := aux_sym_7787)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E aux_sym_7787).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← h_step_12015 φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := h_step_12022 (InfinitePlace.mk (σ.comp (algebraMap E aux_sym_7787))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E aux_sym_7787)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (aux_sym_326 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E aux_sym_7787)) (aux_sym_326 b' (u a) π)‖ := by rw [aux_eq_lem_16050]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := aux_sym_5374.restrict E v aux_sym_6589 ⟨p, hp.ne_zero, hvp⟩
    have aux_sym_2101 : l (p : E) < 1 := by
      have := (aux_sym_158 ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact of_place_lem_21 ht htv b' u p (aux_sym_7774 l p hp aux_sym_2101)

end aux_sym_5167.AuxNs6225.AuxNs9
