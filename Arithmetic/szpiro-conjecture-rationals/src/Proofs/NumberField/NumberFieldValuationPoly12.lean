module
public import Proofs.General.AuxLemmas67

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

section
variable {L : Type} [Field L] [NumberField L]

def numberFieldIdealRingHomDef (w : aux_sym_7730 L) (γ : L ≃ₐ[ℚ] L) : Ideal (𝓞 L) :=
  w.asIdeal.comap (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L)

theorem number_field_iff_of_alg_hom_lem {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} {x : 𝓞 L} :
    x ∈ numberFieldIdealRingHomDef w γ ↔ RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal := Iff.rfl

theorem number_field_mem_of_alg_hom_lem_2 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} {n : ℕ} {x : 𝓞 L}
    (hx : x ∈ numberFieldIdealRingHomDef w γ ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  Ideal.mem_comap.mp (Ideal.le_comap_pow (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L) n hx)

theorem number_field_eq_of_alg_hom_lem_2 (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ.symm x) = x :=
  RingOfIntegers.ext (γ.apply_symm_apply (x : L))

theorem number_field_eq_of_alg_hom_lem (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ.symm (RingOfIntegers.mapAlgEquiv γ x) = x :=
  RingOfIntegers.ext (γ.symm_apply_apply (x : L))

theorem prime_of_alg_hom_lem (w : aux_sym_7730 L) (γ : L ≃ₐ[ℚ] L) : Prime (numberFieldIdealRingHomDef w γ) := by
  haveI := w.isPrime
  refine Ideal.prime_of_isPrime ?_ (Ideal.comap_isPrime _ _)
  intro hbot
  obtain ⟨z, hz, h_step_18726⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h1 : RingOfIntegers.mapAlgEquiv γ.symm z ∈ numberFieldIdealRingHomDef w γ := by
    rw [number_field_iff_of_alg_hom_lem, number_field_eq_of_alg_hom_lem_2]; exact hz
  rw [hbot, Ideal.mem_bot] at h1
  apply h_step_18726
  rw [← number_field_eq_of_alg_hom_lem_2 γ z, h1, map_zero]

theorem number_field_mem_of_alg_hom_lem {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (h : numberFieldIdealRingHomDef w γ = w.asIdeal)
    {n : ℕ} {x : 𝓞 L} (hx : x ∈ w.asIdeal ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  number_field_mem_of_alg_hom_lem_2 (by rw [h]; exact hx)

theorem eq_of_alg_hom_lem_289 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (h : numberFieldIdealRingHomDef w γ = w.asIdeal) :
    numberFieldIdealRingHomDef w γ.symm = w.asIdeal := by
  ext x
  rw [number_field_iff_of_alg_hom_lem]
  nth_rewrite 1 [← h]
  rw [number_field_iff_of_alg_hom_lem, number_field_eq_of_alg_hom_lem_2]

theorem aux_le_lem_7630 (w : aux_sym_7730 L) {a b : 𝓞 L} (ha : a ≠ 0)
    (h : ∀ n : ℕ, a ∈ w.asIdeal ^ n → b ∈ w.asIdeal ^ n) : w.intValuation b ≤ w.intValuation a := by
  have aux_sym_4200 := (WithZero.exp_log (w.intValuation_ne_zero a ha)).symm
  set m := WithZero.log (w.intValuation a)
  have hm : m ≤ 0 := by
    have := w.intValuation_le_one a
    rw [aux_sym_4200, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact this
  have hn : (-((-m).toNat : ℤ)) = m := by omega
  have hle : w.intValuation a ≤ WithZero.exp (-((-m).toNat : ℤ)) := by rw [hn, ← aux_sym_4200]
  have hb := (w.intValuation_le_pow_iff_mem b _).mpr (h _ ((w.intValuation_le_pow_iff_mem a _).mp hle))
  rw [hn, ← aux_sym_4200] at hb
  exact hb

theorem of_alg_hom_lem_111 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (h : numberFieldIdealRingHomDef w γ = w.asIdeal) : AuxNs5301 w γ := by
  have hint : ∀ a : 𝓞 L, w.intValuation (RingOfIntegers.mapAlgEquiv γ a) = w.intValuation a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero]
    have ha' : RingOfIntegers.mapAlgEquiv γ a ≠ 0 := by
      intro h0
      apply ha
      rw [← number_field_eq_of_alg_hom_lem γ a, h0, map_zero]
    refine le_antisymm (aux_le_lem_7630 w ha fun n hn =>
      number_field_mem_of_alg_hom_lem h hn) (aux_le_lem_7630 w ha' fun n hn => ?_)
    rw [← number_field_eq_of_alg_hom_lem γ a]
    exact number_field_mem_of_alg_hom_lem (eq_of_alg_hom_lem_289 h) hn
  intro y
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have e1 : ∀ c : 𝓞 L, γ (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L (RingOfIntegers.mapAlgEquiv γ c) :=
    fun _ => rfl
  rw [map_div₀, e1, e1, map_div₀, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
    w.valuation_of_algebraMap, w.valuation_of_algebraMap, hint, hint]

theorem aux_lem_1038 (w : aux_sym_7730 L) {q : ℕ} (hq : q ≠ 0) (N : ℤ) :
    ∃ M : ℕ, ∀ x : 𝓞 L, x ∈ w.asIdeal ^ M → aux_sym_10637 w q N (x : L) := by
  have aux_sym_6589 : w.valuation L ((q : L) ^ N) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq))
  refine ⟨(WithZero.log (w.valuation L ((q : L) ^ N))).natAbs, fun x hx => ?_⟩
  unfold aux_sym_10637
  rw [show (x : L) = algebraMap (𝓞 L) L x from rfl, w.valuation_of_algebraMap,
    ← WithZero.exp_log aux_sym_6589]
  refine ((w.intValuation_le_pow_iff_mem x _).mpr hx).trans (WithZero.exp_le_exp.mpr ?_)
  rcases Int.natAbs_eq (WithZero.log (w.valuation L ((q : L) ^ N))) with h | h <;> omega

theorem prod_mem_of_finset_lem_3 {R κ : Type} [CommRing R] (I : Ideal R) (s : Finset κ) (f : κ → R)
    (h : ∀ k ∈ s, f k - 1 ∈ I) : (∏ k ∈ s, f k) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun k hk => by rw [Ideal.Quotient.eq.mpr (h k hk), map_one]

end

theorem aux_lem_3082 : auxDef_12556 := by
  intro hI L _ _ _ ι _ Φ w q N hq
  classical
  obtain ⟨M, hM⟩ := aux_lem_1038 w hq.1.ne_zero (N : ℤ)
  let aux_sym_8606 : (L ≃ₐ[ℚ] L) → Prop := fun γ => ∃ d : L ≃ₐ[ℚ] L, AuxNs5301 w d ∧ d (Φ.ρ Φ.i₀) = γ (Φ.ρ Φ.i₀)
  have h_step_44515 : ∀ γ γ', numberFieldIdealRingHomDef w γ' = numberFieldIdealRingHomDef w γ → aux_sym_8606 γ' → aux_sym_8606 γ := by
    rintro γ γ' hP ⟨d, hd, h_step_37884⟩
    have hδ : numberFieldIdealRingHomDef w (γ'.symm.trans γ) = w.asIdeal := by
      ext x
      have e1 : RingOfIntegers.mapAlgEquiv (γ'.symm.trans γ) x =
          RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ'.symm x) := RingOfIntegers.ext rfl
      rw [number_field_iff_of_alg_hom_lem, e1, ← number_field_iff_of_alg_hom_lem, ← hP, number_field_iff_of_alg_hom_lem, number_field_eq_of_alg_hom_lem_2]
    have hk := of_alg_hom_lem_111 hδ
    refine ⟨d.trans (γ'.symm.trans γ), fun y => ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, hk, hd]
    · rw [AlgEquiv.trans_apply, h_step_37884, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  let S : Finset (Ideal (𝓞 L)) := Finset.univ.image (numberFieldIdealRingHomDef w)
  have h_step_33434 : ∀ P ∈ S, Prime (id P) := by
    intro P hP
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hP
    exact prime_of_alg_hom_lem w γ
  obtain ⟨e, he⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => M) h_step_33434
    (fun _ _ _ _ h => h) (fun P => if ∃ γ, aux_sym_8606 γ ∧ numberFieldIdealRingHomDef w γ = P.1 then 1 else 0)
  have hmem : ∀ γ, numberFieldIdealRingHomDef w γ ∈ S := fun γ => Finset.mem_image_of_mem _ (Finset.mem_univ γ)
  have h_step_52168 : ∀ γ, aux_sym_8606 γ → RingOfIntegers.mapAlgEquiv γ e - 1 ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (numberFieldIdealRingHomDef w γ) (hmem γ)
    rw [if_pos ⟨γ, hγ, rfl⟩] at h1
    have h2 := number_field_mem_of_alg_hom_lem_2 h1
    rwa [map_sub, map_one] at h2
  have h_step_21078 : ∀ γ, ¬ aux_sym_8606 γ → RingOfIntegers.mapAlgEquiv γ e ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (numberFieldIdealRingHomDef w γ) (hmem γ)
    rw [if_neg (fun ⟨γ', hγ', hP⟩ => hγ (h_step_44515 γ γ' hP hγ')), sub_zero] at h1
    exact number_field_mem_of_alg_hom_lem_2 h1
  let F : ι → Finset (L ≃ₐ[ℚ] L) := fun i => Finset.univ.filter fun γ => γ (Φ.ρ Φ.i₀) = Φ.ρ i
  let y : ι → L := fun i => if ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then
    algebraMap (𝓞 L) L (∏ γ ∈ F i, RingOfIntegers.mapAlgEquiv γ e) else 0
  have hequiv : ∀ (γ' : L ≃ₐ[ℚ] L) i j, γ' (Φ.ρ i) = Φ.ρ j → γ' (y i) = y j := by
    intro γ' i j hij
    have hji : γ'⁻¹ (Φ.ρ j) = Φ.ρ i := by
      rw [← hij, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        obtain ⟨γ, hγ⟩ := hi
        exact ⟨γ' * γ, by rw [AlgEquiv.mul_apply, hγ, hij]⟩
      simp only [y, if_pos hi, if_pos hj, map_prod]
      refine Finset.prod_nbij' (fun γ => γ' * γ) (fun δ => γ'⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        rw [AlgEquiv.mul_apply, hγ, hij]
      · intro δ hδ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
        rw [AlgEquiv.mul_apply, hδ, hji]
      · intro γ _
        exact inv_mul_cancel_left γ' γ
      · intro δ _
        exact mul_inv_cancel_left γ' δ
      · intro γ _
        rfl
    · have hj : ¬ ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ'⁻¹ * δ, by rw [AlgEquiv.mul_apply, hδ, hji]⟩
      simp only [y, if_neg hi, if_neg hj, map_zero]
  obtain ⟨a, aux_sym_8921, ha⟩ := hI L ι Φ y hequiv
  refine ⟨a, aux_sym_8921, fun i => ⟨fun h_step_42453 => ?_, fun h_step_54295 => ?_⟩⟩
  · obtain ⟨d, hd, hdi⟩ := h_step_42453
    have hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i := ⟨d, hdi⟩
    rw [ha i]
    simp only [y, if_pos hi]
    rw [← map_one (algebraMap (𝓞 L) L), ← map_sub]
    refine hM _ (prod_mem_of_finset_lem_3 _ _ _ fun γ hγ => h_step_52168 γ ⟨d, hd, ?_⟩)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [hdi, hγ]
  · rw [ha i]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · simp only [y, if_pos hi]
      refine hM _ ?_
      obtain ⟨γ, hγ⟩ := hi
      have h_step_4862 : γ ∈ F i := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hγ
      rw [← Finset.mul_prod_erase _ _ h_step_4862]
      exact Ideal.mul_mem_right _ _ (h_step_21078 γ fun ⟨d, hd, h_step_20077⟩ => h_step_54295 ⟨d, hd, h_step_20077.trans hγ⟩)
    · simp only [y, if_neg hi]
      unfold aux_sym_10637
      rw [map_zero]
      exact zero_le'

end aux_sym_5167.aux_sym_10678.Loc
