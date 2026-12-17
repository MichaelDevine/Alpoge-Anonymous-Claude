import Proofs.NumberField.NumberFieldPlaceMvpoly21

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.One aux_sym_5167.aux_sym_10678.AuxNs6472

namespace AuxNs763

theorem aeval_eq_of_mvpoly_lem_29 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A) (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_eq_of_mvpoly_lem_122 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_eq_of_mvpoly_lem_29, h, map_smul]

theorem aeval_eq_of_mvpoly_lem_51 {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f) (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aeval_eq_of_mvpoly_lem_122 h, Algebra.smul_def, map_pow, map_natCast]

theorem mvpoly_eq_lem_111 {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_aeval_eq_of_mvpoly_lem_19 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem aux_le_lem_9907 (d : ℕ) : 2 * (d + 1).factorial ≤ aux_sym_471 d := by
  unfold aux_sym_471
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end AuxNs763

open AuxNs763 in
theorem aux_lem_4736 : AuxNs763 := by
  intro hS hG d
  set 𝒮 := listDef_51 (X : Fin d → MvPolynomial (Fin d) ℚ) with h_step_2388
  have aux_sym_2965 : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, aux_sym_270 2 (aux_sym_471 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, aux_sym_270 2 (aux_sym_471 d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (aux_sym_2965.2 _ (List.get_mem _ _)).2
  choose ξ h_step_55180 hξ using hF
  refine ⟨𝒮.length, ξ, aux_sym_2965.1.trans (aux_le_lem_9907 d), fun i => h_step_55180 i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 aux_sym_6589 h_step_47011
  set a := aux_sym_10132 k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 aux_sym_6589 ?_ ?_
  · intro cc
    obtain ⟨γ, h_step_29846, hγ⟩ := h_step_47011 cc
    refine ⟨γ, h_step_29846, ?_⟩
    intro g hg hg0
    have h_step_49089 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h_step_2388, ← hS.1, ← h_step_49089]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have aux_sym_2202 : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (h_step_29846 l).1.symm
    have aux_sym_6647 : aeval a (ξ i) = 0 := by
      rw [aeval_eq_of_mvpoly_lem_51 (hξ i), aux_sym_2202, ← coeff_aeval_eq_of_mvpoly_lem_19, hg0, mul_zero]
    have h := hγ i aux_sym_6647
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aeval_eq_of_mvpoly_lem_122 (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf aux_sym_706
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aeval_eq_of_mvpoly_lem_51 (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc aux_sym_706⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aeval_eq_of_mvpoly_lem_51 (mvpoly_eq_lem_111 (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', auxDef_7086, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end aux_sym_5167.AuxNs108
