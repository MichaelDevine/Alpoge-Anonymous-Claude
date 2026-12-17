module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField Module WeierstrassCurve Finset

section AuxNs6470

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private lemma aux_eq_lem_4329 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 w (x * y) = aux_sym_7900 w x + aux_sym_7900 w y := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma aux_eq_lem_16337 (x : K) (n : ℕ) : aux_sym_7900 w (x ^ n) = n * aux_sym_7900 w x := by
  simp [aux_sym_7900, WithZero.log_pow]

private lemma sum_prod_eq_of_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    aux_sym_7900 w (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_7900 w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_7900]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, aux_eq_lem_4329 w (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

end AuxNs6470

private lemma aux_eq_lem_11570 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (W : WeierstrassCurve F) : aux_sym_4971 (W.baseChange L) = algebraMap F L (aux_sym_4971 W) := by
  simp [aux_sym_4971, baseChange, map_c₄, map_Δ]

theorem aux_lem_15601 : auxDef_10370 := by
  classical
  intro h_step_23605 h_step_33213 h_step_18107 h_step_23787 h_step_6052 F _ _ W p L hΔ hp hp3 hfin h_step_43967 hpL hL v aux_sym_6589
  have := Fact.mk hp
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨w, e, he, h_step_26621, hdvd⟩ := h_step_33213 F L v
  obtain ⟨E, ⟨h_step_47908, -⟩, aux_sym_8200⟩ := h_step_6052 F W p hΔ hp3
  have hdesc (u : Fin 2 → ZMod p) :
      ∃ T : (W.baseChange L).toAffine.Point, Affine.Point.map (W' := W) L.val T = E u := by
    refine h_step_18107 F W L (E u) fun σ hσ => hL σ hσ _ ?_
    rw [← map_nsmul]
    convert map_zero E
    ext i
    simp
  choose T hT using hdesc
  have h_step_39509 : (W.baseChange L).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have horder (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (T u) = p := by
    rw [← addOrderOf_injective _ (Affine.Point.map_injective (W' := W) L.val), hT,
      addOrderOf_injective E h_step_47908]
    exact addOrderOf_eq_prime (by ext i; simp) hu
  have hloc (u : Fin 2 → ZMod p) (hu : u ≠ 0) :=
    h_step_23787 L (W.baseChange L) p (T u) h_step_39509 hp hp3 (by convert horder u hu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ZMod p) → L, ∀ u, ρ u = weierstrassFinsetProdDef (W.baseChange L) p (T u) :=
    ⟨_, fun _ => rfl⟩
  have h_step_50866 : (p : L) ^ (12 * (p - 1)) * ∏ u ∈ univ.erase 0, ρ u = 1 := by
    apply L.val.toRingHom.injective
    have hE (u : Fin 2 → ZMod p) : weierstrassFinsetProdDef _ p (E u) = L.val (ρ u) := by
      rw [hρ, ← hT]
      exact h_step_23605 _ _ _ W L.val p (T u)
    simpa [hE, map_prod] using aux_sym_8200
  have h_step_22640 (u : Fin 2 → ZMod p) (hu : u ∈ univ.erase 0) : ρ u ≠ 0 :=
    hρ u ▸ (hloc u (ne_of_mem_erase hu)).1
  have hsum : 12 * ((p : ℤ) - 1) * (e * aux_sym_7900 v (p : F)) +
      ∑ u ∈ univ.erase 0, aux_sym_7900 w (ρ u) = 0 := by
    have := congrArg (aux_sym_7900 w) h_step_50866
    have h_step_38512 : aux_sym_7900 w (p : L) = e * aux_sym_7900 v (p : F) := by
      rw [← h_step_26621, map_natCast]
    rw [aux_eq_lem_4329 w (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (prod_ne_zero_iff.2 h_step_22640),
      aux_eq_lem_16337, sum_prod_eq_of_finset_lem_10 w _ _ h_step_22640, h_step_38512] at this
    simpa [Nat.cast_sub hp.one_le, aux_sym_7900] using this
  have hj : aux_sym_7900 w (aux_sym_4971 (W.baseChange L)) = e * aux_sym_7900 v (aux_sym_4971 W) := by
    rw [aux_eq_lem_11570, h_step_26621]
  have h_step_50881 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : ¬ (p : ℤ) ∣ e := fun h => hpL ((Int.natCast_dvd_natCast.mp h).trans (hdvd h_step_43967))
  have hpp : ¬ (p : ℤ) ∣ p - 1 := fun h =>
    h_step_50881.not_dvd_one (by simpa using dvd_sub (dvd_refl (p : ℤ)) h)
  have h_step_26083 : aux_sym_7900 w (aux_sym_4971 (W.baseChange L)) < 0 := by
    rw [hj]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast he) aux_sym_6589
  by_cases h_step_41736 : ∃ u ∈ univ.erase 0, ¬ aux_sym_7900 w (ρ u) ≤ (p - 1) * (e * aux_sym_7900 v (aux_sym_4971 W))
  · obtain ⟨u, hu, hlt⟩ := h_step_41736
    have h := ((hloc u (ne_of_mem_erase hu)).2 w).2 h_step_26083
    rw [← hρ, hj] at h
    have aux_sym_2075 : (p : ℤ) ∣ (p - 1) * (e * aux_sym_7900 v (aux_sym_4971 W)) :=
      ⟨-aux_sym_7900 w (ρ u), by linarith [h.resolve_left hlt]⟩
    left
    rcases h_step_50881.dvd_or_dvd aux_sym_2075 with h1 | h2
    · exact absurd h1 hpp
    · exact (h_step_50881.dvd_or_dvd h2).resolve_left hpe
  · push Not at h_step_41736
    right
    have hcard : ((univ.erase (0 : Fin 2 → ZMod p)).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hle := sum_le_card_nsmul _ _ _ h_step_41736
    rw [nsmul_eq_mul, hcard] at hle
    have hc : 0 < ((p : ℤ) - 1) * e := by
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      exact mul_pos (by linarith) (by exact_mod_cast he)
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination hle - hsum

end AuxNs3019
