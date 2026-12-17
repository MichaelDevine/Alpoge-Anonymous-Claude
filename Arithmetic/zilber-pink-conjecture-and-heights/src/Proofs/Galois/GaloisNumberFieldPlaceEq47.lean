import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.General.CardEq5
import Proofs.Finset.FinsetCardEq7
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.NumberField.NumberFieldPlaceFinsetEq4

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

private theorem aux_eq_lem_301 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((auxDef_1666 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (auxDef_1666 φ H h x)

private theorem eq_of_galois_number_field_lem_5 (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (k : ℕ) (w : InfinitePlace M) :
    ((placeDef_14 K M σ) ^ k) w = (σ⁻¹ ^ k) • w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem place_finrank_of_subgroup_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    auxDef_12612 (auxDef_1666 (auxDef_2812 (placeDef_14 K M σ)) (finsetSumDef_39 (InfinitePlace M))
        (aux_mem_lem_1851 _)) (Module.finrank K M) ∧
      cardDef_7 (auxDef_1666 (auxDef_2812 (placeDef_14 K M σ)) (finsetSumDef_39 (InfinitePlace M))
        (aux_mem_lem_1851 _)) (Module.finrank K M) =
        (2 ^ (placeAlgHomFinsetDef K M).card : ℚ) / Module.finrank K M := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have hcard : Nat.card Gal(M/K) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have h_step_24119 : placeDef_14 K M σ ^ Module.finrank K M = 1 := by
    ext w
    rw [eq_of_galois_number_field_lem_5, ← hcard, pow_card_eq_one', one_smul]
    rfl
  have hc : ∀ w : InfinitePlace M, (placeDef_14 K M σ w).comap (algebraMap K M) =
      w.comap (algebraMap K M) := fun w =>
    ((mem_orbit_iff (k := K)).mp (MulAction.mem_orbit w σ⁻¹)).symm
  have hsurj : Function.Surjective fun w : InfinitePlace M => w.comap (algebraMap K M) :=
    comap_surjective
  have h_step_11660 : ∀ x y : InfinitePlace M, x.comap (algebraMap K M) = y.comap (algebraMap K M) →
      ∃ i : ℕ, (placeDef_14 K M σ ^ i) x = y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) hxy
    have hg' : g ∈ Submonoid.powers σ⁻¹ := by
      rw [mem_powers_iff_mem_zpowers, Subgroup.zpowers_inv]
      exact hσ g
    obtain ⟨i, hi⟩ := hg'
    subst hi
    exact ⟨i, by rw [eq_of_galois_number_field_lem_5]; exact hg⟩
  obtain ⟨h_step_44218, h_step_19817, h_step_22959⟩ := card_prod_eq_lem_5 (placeDef_14 K M σ) (Module.finrank K M) hn h_step_24119
    (fun w => w.comap (algebraMap K M)) hc hsurj h_step_11660
  have h_step_39819 : cardDef_7 (auxDef_2812 (placeDef_14 K M σ)) (Module.finrank K M) =
      ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
        Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} := h_step_22959
  have hmem : ∀ b : InfinitePlace M → ℤ, b ∈ finsetSumDef_39 (InfinitePlace M) ↔ ∑ x, b x = 0 :=
    fun b => Iff.rfl
  let aux_sym_4924 : (InfinitePlace M → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun f => ∑ x, f x) fun a b => by simp [Finset.sum_add_distrib]
  have h_step_2441 : ∀ b, aux_sym_4924 b = ∑ x, b x := fun b => rfl
  have hex := aux_eq_lem_7582
    (auxDef_1666 (auxDef_2812 (placeDef_14 K M σ)) (finsetSumDef_39 (InfinitePlace M))
      (aux_mem_lem_1851 _)) (auxDef_2812 (placeDef_14 K M σ)) (1 : AddMonoid.End ℤ)
    (Module.finrank K M) (finsetSumDef_39 (InfinitePlace M)).subtype aux_sym_4924 Subtype.val_injective
    (by
      intro k
      obtain ⟨w₀⟩ : Nonempty (InfinitePlace M) := inferInstance
      exact ⟨Pi.single w₀ k, by simp [h_step_2441]⟩)
    (by
      intro b
      rw [h_step_2441]
      constructor
      · intro hb
        exact ⟨⟨b, (hmem b).mpr hb⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (hmem a).mp a.2)
    (fun a => rfl)
    (fun b => by
      show ∑ x, b (placeDef_14 K M σ x) = ∑ x, b x
      exact Equiv.sum_comp _ b)
    (by
      refine AddMonoidHom.ext fun a => Subtype.ext ?_
      have h := aux_eq_lem_301 (auxDef_2812 (placeDef_14 K M σ)) (finsetSumDef_39 (InfinitePlace M))
        (aux_mem_lem_1851 _) (Module.finrank K M) a
      rw [h_step_44218] at h
      exact h)
    h_step_44218 (one_pow _)
  obtain ⟨h_step_2914, hq⟩ := hex.2.2 h_step_19817 (aux_eq_lem_12003 _ hn).1
  refine ⟨h_step_2914, ?_⟩
  rw [(aux_eq_lem_12003 _ hn).2, h_step_39819] at hq
  have key : ∀ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      if (v.IsReal ∧ ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v ∧ w.IsComplex)
      then 2 else 1 := by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    subst hw
    have h_step_23817 : Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} =
        Nat.card (MulAction.orbit Gal(M/K) w) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w' => by rw [mem_orbit_iff (k := K), eq_comm])
    have aux_sym_10391 : Nat.card (MulAction.stabilizer Gal(M/K) w) *
        Nat.card (MulAction.orbit Gal(M/K) w) = Module.finrank K M := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index, hcard]
    have hst := card_stabilizer (k := K) (w := w)
    have hiff : (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
        w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) ↔
        IsRamified K w := by
      rw [isRamified_iff]
      constructor
      · rintro ⟨hr, w', hw', hc'⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) hw'.symm
        exact ⟨isComplex_smul_iff.mp hc', hr⟩
      · rintro ⟨hc', hr⟩
        exact ⟨hr, w, rfl, hc'⟩
    show ((Module.finrank K M : ℕ) : ℚ) / Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} = _
    rw [h_step_23817]
    by_cases hu : IsUnramified K w
    · have h1 : ¬ (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
          w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) :=
        fun h => (hiff.mp h) hu
      simp only [h1, reduceIte]
      simp only [hst, hu, reduceIte, one_mul] at aux_sym_10391
      rw [aux_sym_10391, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    · simp only [hiff.mpr hu, and_self, reduceIte]
      simp only [hst, hu, reduceIte] at aux_sym_10391
      have h0 : (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        intro h0
        rw [h0] at aux_sym_10391
        omega
      have h2 : ((Module.finrank K M : ℕ) : ℚ) = 2 * (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) := by
        exact_mod_cast aux_sym_10391.symm
      rw [h2, mul_div_assoc, div_self h0, mul_one]
  have aux_sym_8200 : ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      2 ^ (placeAlgHomFinsetDef K M).card := by
    rw [Finset.prod_congr rfl fun v _ => key v, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype fun v : InfinitePlace K => v.IsReal)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hr, hw⟩
      refine ⟨⟨v, hr⟩, ?_, rfl⟩
      simp only [placeAlgHomFinsetDef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · rintro ⟨v', hv', rfl⟩
      simp only [placeAlgHomFinsetDef, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact ⟨v'.2, hv'⟩
  rw [aux_sym_8200] at hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), hq]

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
