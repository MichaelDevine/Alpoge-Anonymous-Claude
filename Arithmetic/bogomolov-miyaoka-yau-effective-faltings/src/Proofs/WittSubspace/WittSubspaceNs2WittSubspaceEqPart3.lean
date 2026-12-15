import Proofs.WittSubspace.WittSubspaceNs2ArtinGaloisNs1314

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting MvPolynomial

namespace WittSubspaceNs1114

variable {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462]

omit [NumberField E] in
lemma witt_subspace_eq_of_mvpoly_poly_lem_164 {ι : Type} (x : ι → E) (p : MvPolynomial ι ℤ) :
    aeval (fun i => up (x i)) p = up (aeval x p) :=
  MvPolynomial.aeval_algebraMap_apply ArtinGaloisStruct462 x p

lemma witt_subspace_eq_lem_3450 {s : ℕ} (b w : Fin s → E) (π : Fin s × Fin s) :
    convex_measure_le_lem_54 (fun i => up (b i)) (fun i => up (w i)) π = up (convex_measure_le_lem_54 b w π) := by
  simp [convex_measure_le_lem_54]

lemma val_mem_lem {v : AbsoluteValue ArtinGaloisStruct462 ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (core_arithmetic_eq_lem_15176 : ∀ a : E, v (up a) = l a ^ t) (x y : E) :
    (v (up x) ≤ v (up y) ↔ l x ≤ l y) ∧ (v (up x) < v (up y) ↔ l x < l y) := by
  rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]
  exact ⟨Real.rpow_le_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht,
    Real.rpow_lt_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht⟩

lemma witt_subspace_eq_of_fin_place_lem_90 {v : AbsoluteValue ArtinGaloisStruct462 ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (core_arithmetic_eq_lem_15176 : ∀ a : E, v (up a) = l a ^ t) {s r : ℕ} (b : Fin s → E) (u : Fin r → Fin s → E) (p : ℕ)
    (h : WittSubspaceNs8 l b u p) : WittSubspaceNs8 v (fun i => up (b i)) (fun a i => up (u a i)) p := by
  have le := fun x y => (val_mem_lem ht core_arithmetic_eq_lem_15176 x y).1
  have lt := fun x y => (val_mem_lem ht core_arithmetic_eq_lem_15176 x y).2
  have eq : ∀ x y : E, v (up x) = v (up y) → l x = l y := fun x y h =>
    le_antisymm ((le x y).1 h.le) ((le y x).1 h.ge)
  have e1 : v (up (1 : E)) = 1 := by simp
  have l1 : l (1 : E) = 1 := map_one l
  obtain ⟨⟨ρ, c0, h1, h2, h3⟩, hc, hu, hr⟩ := h
  refine ⟨⟨fun a => up (ρ a), fun π => up (c0 π), fun a => ?_, fun π => ?_, fun a π => ?_⟩,
    fun a i => ?_, fun a i hi => ?_, fun a i j l' hj hl heq => ?_⟩
  · have hx : (p : ArtinGaloisStruct462) * up (ρ a) = up ((p : E) * ρ a) := by simp
    show v ((p : ArtinGaloisStruct462) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h1 a).trans_eq l1.symm)).trans_eq e1
  · exact ((le _ 1).2 ((h2 π).trans_eq l1.symm)).trans_eq e1
  · have hx : convex_measure_le_lem_54 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a) =
        up (convex_measure_le_lem_54 b (u a) π - c0 π * ρ a) := by simp [convex_measure_le_lem_54]
    show v (convex_measure_le_lem_54 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h3 a π).trans_eq l1.symm)).trans_eq e1
  · have hx : (p : ArtinGaloisStruct462) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : ArtinGaloisStruct462) * up (u a i)) ≤ v (up (b i))
    rw [hx]; exact (le _ _).2 (hc a i)
  · have h_eq_hyp_8490 : l (b i) = 1 := (eq (b i) 1 (hi.trans e1.symm)).trans l1
    have hx : (p : ArtinGaloisStruct462) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : ArtinGaloisStruct462) * up (u a i)) < 1
    rw [hx]; exact ((lt _ 1).2 ((hu a i h_eq_hyp_8490).trans_eq l1.symm)).trans_eq e1
  · have hb1 : up (b i) - up (b j) = up (b i - b j) := by simp
    have hb2 : up (b i) - up (b l') = up (b i - b l') := by simp
    have heq' : l (b i - b j) = l (b i - b l') := eq _ _ (by rw [← hb1, ← hb2]; exact heq)
    have hx : (p : ArtinGaloisStruct462) * (convex_measure_le_lem_54 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        convex_measure_le_lem_54 (fun i => up (b i)) (fun i => up (u a i)) (i, l')) =
        up ((p : E) * (convex_measure_le_lem_54 b (u a) (i, j) - convex_measure_le_lem_54 b (u a) (i, l'))) := by simp [convex_measure_le_lem_54]
    show v ((p : ArtinGaloisStruct462) * (convex_measure_le_lem_54 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        convex_measure_le_lem_54 (fun i => up (b i)) (fun i => up (u a i)) (i, l'))) < 1
    rw [hx]; exact ((lt _ 1).2 ((hr a i j l' hj hl heq').trans_eq l1.symm)).trans_eq e1

end WittSubspaceNs1114

open WittSubspaceNs1114 in
theorem witt_subspace_eq_lem_1670 : WittSubspaceNs1114 := by
  intro PolynomialRingsStruct220 h_eq_hyp_244 hE d s A ε hε
  obtain ⟨D, hD⟩ := h_eq_hyp_244 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_diff_hyp, IsConvexMeasureExistsPred82⟩ := hE D s A (ε / (s * D + 1)) hε'
  refine ⟨Z, h_diff_hyp, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_le_hyp_2940, hFE, h_eq_hyp_6258, hγ⟩ := hD F hF b hb
  choose b' hb' using h_eq_hyp_6258
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have coeff_ne_zero_of_val_lem : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨val_fld_3716, val_fld_2744⟩, h_zmod_eq_hyp_14, h_le_hyp_3290, core_arithmetic_le_lem_4802⟩ := IsConvexMeasureExistsPred82 E b' h_le_hyp_2940 hinj coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_280 : 0 ≤ ht (fun i => up (b' i)) :=
    (PolynomialRingsStruct220.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (PolynomialRingsStruct220.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2940) h_ne_zero_hyp_280
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v core_arithmetic_eq_lem_15176 p hp hvp => ?_⟩⟩
  · have h_deriv_hyp_28 : aeval b' p = 0 := (algebraMap E ArtinGaloisStruct462).injective (by rw [map_zero, ← h0]; exact (witt_subspace_eq_of_mvpoly_poly_lem_164 b' p).symm)
    have := val_fld_3716 a p hp h_deriv_hyp_28
    have hg : ∀ i, deriv_sum_eq_lem_42 (fun i => up (b' i)) p i = up (deriv_sum_eq_lem_42 b' p i) := fun i => witt_subspace_eq_of_mvpoly_poly_lem_164 b' (pderiv i p)
    calc ∑ i, up (u a i) * deriv_sum_eq_lem_42 (fun i => up (b' i)) p i = ∑ i, up (u a i * deriv_sum_eq_lem_42 b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * deriv_sum_eq_lem_42 b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E ArtinGaloisStruct462)
  · rcases val_fld_2744 n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := witt_subspace_eq_of_mvpoly_poly_lem_164 (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E ArtinGaloisStruct462))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := ArtinGaloisStruct462)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E ArtinGaloisStruct462).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← h_zmod_eq_hyp_14 φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := h_le_hyp_3290 (InfinitePlace.mk (σ.comp (algebraMap E ArtinGaloisStruct462))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E ArtinGaloisStruct462)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (convex_measure_le_lem_54 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E ArtinGaloisStruct462)) (convex_measure_le_lem_54 b' (u a) π)‖ := by rw [witt_subspace_eq_lem_3450]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := PolynomialRingsStruct220.restrict E v core_arithmetic_eq_lem_15176 ⟨p, hp.ne_zero, hvp⟩
    have combinatorics_graph_ne_zero_lem_98 : l (p : E) < 1 := by
      have := (val_mem_lem ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact witt_subspace_eq_of_fin_place_lem_90 ht htv b' u p (core_arithmetic_le_lem_4802 l p hp combinatorics_graph_ne_zero_lem_98)

end Arithmetic2.Parshin.WittSubspaceNs2
