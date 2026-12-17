module
public import Proofs.Derivation.DerivationMvpolyPoly11
public import Proofs.MvPolynomial.MvpolyPolyComplexEq
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private def aux_sym_636 (x : aux_sym_1936 g) : aux_sym_765 g →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : aux_sym_1936 g => ℂ) x).comp (aux_sym_765 g).val

private theorem mvpoly_aeval_lem_24 {M : ℕ} (N : AuxNs5899 g M) (x : aux_sym_1936 g) :
    (aux_sym_636 x).toRingHom.comp (MvPolynomial.aeval N.aux_sym_198).toRingHom =
      MvPolynomial.eval fun i => (N.aux_sym_198 i).1 x := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp [aux_sym_636]

private theorem mvpoly_poly_of_complex_lem_5 {M : ℕ} (N : AuxNs5899 g M) (x : aux_sym_1936 g) (y : aux_sym_765 g)
    (ν : Polynomial (MvPolynomial (optionDef_95 g) ℂ)) :
    (Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν).1 x =
      (ν.map (MvPolynomial.eval fun i => (N.aux_sym_198 i).1 x)).eval (y.1 x) := by
  have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval N.aux_sym_198).toRingHom (aux_sym_636 x).toRingHom y
  rw [mvpoly_aeval_lem_24] at this
  rw [Polynomial.eval_map]
  exact this

theorem AuxNs5899.mvpoly_poly_ne_zero_lem_4 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∀ (N : AuxNs5899 g M) (y : aux_sym_765 g), y ∈ subalgebraComplexDef_4 g M →
      ∃ (ν : Polynomial (MvPolynomial (optionDef_95 g) ℂ)) (δ : MvPolynomial (optionDef_95 g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : aux_sym_1936 g, (∀ i, (N.aux_sym_198 i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  classical
  intro N y hy
  obtain ⟨δ, K, hδ, hcard, hdiff, hbound⟩ := AuxNs5899.mvpoly_complex_ne_zero_lem_18 hL N y hy
  have hex : ∀ j, ∃ q : MvPolynomial (optionDef_95 g) ℂ, ∀ w, MvPolynomial.eval w δ ≠ 0 →
      N.complexDef_328 y j w = MvPolynomial.eval w q := fun j => by
    obtain ⟨C, D, hb⟩ := hbound j
    exact mvpoly_complex_ne_zero_of_deriv_lem hδ (hdiff j) hb
  choose p hp using hex
  let q : ℕ → MvPolynomial (optionDef_95 g) ℂ := fun j => if j = 0 then 1 else p j
  have hq : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ (hf : (N.complexDef_6 y w).Finite) (j : ℕ),
      MvPolynomial.eval w (q j) = hf.toFinset.val.esymm j := by
    intro w hw hf j
    by_cases hj : j = 0
    · subst hj; simp [q, Multiset.esymm]
    · simp [q, hj, ← hp j w hw, AuxNs5899.complexDef_328, hf]
  let ν : Polynomial (MvPolynomial (optionDef_95 g) ℂ) :=
    ∑ j ∈ Finset.range (K + 1), Polynomial.C ((-1) ^ j * q j) * Polynomial.X ^ (K - j)
  have hν : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ hf : (N.complexDef_6 y w).Finite, hf.toFinset.card = K →
      ν.map (MvPolynomial.eval w) = (hf.toFinset.val.map fun t => Polynomial.X - Polynomial.C t).prod := by
    intro w hw hf hK
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Finset.card_val, hK]
    simp only [ν, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hq w hw hf j, mul_assoc]
  refine ⟨ν, δ, ?_, hδ, ?_, ?_⟩
  · have h0 : Polynomial.C ((-1 : MvPolynomial (optionDef_95 g) ℂ) ^ 0 * q 0) * Polynomial.X ^ (K - 0) =
        Polynomial.X ^ K := by simp [q]
    simp only [ν]
    rw [Finset.sum_range_succ', h0, add_comm]
    refine (Polynomial.monic_X_pow K).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).2 fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
  ·
    have hD : MvPolynomial.aeval N.aux_sym_198 δ ≠ 0 := fun h0 =>
      hδ (algebraicIndependent_iff_injective_aeval.1 N.aux_sym_2425 (h0.trans (map_zero _).symm))
    have hmul : Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν * MvPolynomial.aeval N.aux_sym_198 δ = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      show (Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν).1 x * (MvPolynomial.aeval N.aux_sym_198 δ).1 x = 0
      have h_step_14152 := RingHom.congr_fun (mvpoly_aeval_lem_24 N x) δ
      change (MvPolynomial.aeval N.aux_sym_198 δ).1 x = _ at h_step_14152
      rw [h_step_14152, mvpoly_poly_of_complex_lem_5]
      by_cases hw : MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 x) δ = 0
      · rw [hw, mul_zero]
      obtain ⟨hf, hK⟩ := hcard _ hw
      rw [hν _ hw hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero, zero_mul]
      rw [Multiset.map_map, Multiset.mem_map]
      exact ⟨y.1 x, hf.mem_toFinset.2 ⟨x, fun i => rfl, rfl⟩, by simp⟩
    exact (mul_eq_zero.1 hmul).resolve_right hD
  · intro w₀ hw₀ y₀ hy₀
    obtain ⟨hf, hK⟩ := hcard w₀ hw₀
    rw [hν w₀ hw₀ hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
      Multiset.mem_map] at hy₀
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := hy₀
    have hyv : y₀ = v := by simpa [sub_eq_zero] using aux_sym_10642
    obtain ⟨x, hx, hxv⟩ := hf.mem_toFinset.1 (Finset.mem_def.2 aux_sym_6589)
    exact ⟨x, hx, hxv.trans hyv.symm⟩

theorem AuxNs5899.mvpoly_poly_ne_zero_lem_12 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    0 < M → 4 ∣ M → ∀ (N : AuxNs5899 g M) (y : aux_sym_765 g), y ∈ subalgebraComplexDef_4 g M →
      ∃ (ν : Polynomial (MvPolynomial (optionDef_95 g) ℂ)) (δ : MvPolynomial (optionDef_95 g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : aux_sym_1936 g, (∀ i, (N.aux_sym_198 i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h_step_35330 => AuxNs5899.mvpoly_poly_ne_zero_lem_4 (h_step_7816 M hM aux_sym_7333 h_step_35330)⟩

end aux_sym_5167.aux_sym_6953
