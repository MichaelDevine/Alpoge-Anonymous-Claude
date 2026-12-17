module
public import Proofs.NumberField.NumberFieldMvpolyPoly39
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open Polynomial

namespace AuxNs5451

variable {A : Type} [CommRing A] [IsDomain A] {S : Type} [Field S] (i : A →+* S)

def auxDef_9723 (O : ValuationSubring S) (f : A) : Prop := ∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)

theorem exists_of_prime_lem_5 (hi : Function.Injective i) {f : A} (hf : Prime f) :
    ∃ O : ValuationSubring S, auxDef_9723 i O f := by
  let P : Ideal A := Ideal.span {f}
  haveI : P.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have aux_sym_8036 : ∀ a : A, a ≠ 0 → i a ≠ 0 := fun a ha => (map_ne_zero_iff i hi).mpr ha
  have hu : ∀ s : P.primeCompl, IsUnit (i s) := fun s =>
    IsUnit.mk0 _ (aux_sym_8036 _ fun h => s.2 (h ▸ P.zero_mem))
  let L := Localization.AtPrime P
  let φ : L →+* S := IsLocalization.lift hu
  have hφ : ∀ a, φ (algebraMap A L a) = i a := IsLocalization.lift_eq hu
  have aux_sym_1068 : ∀ (a : A) (s : P.primeCompl), φ (IsLocalization.mk' L a s) * i s = i a := fun a s => by
    rw [← hφ s, ← map_mul, IsLocalization.mk'_spec, hφ]
  let T : Subring S := φ.range
  have h_step_48527 : i f ∈ T := ⟨algebraMap A L f, hφ f⟩
  let I : Ideal T := Ideal.span {⟨i f, h_step_48527⟩}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨x, hx⟩ := c.2
    obtain ⟨⟨a, s⟩, aux_sym_10975⟩ := IsLocalization.mk'_surjective P.primeCompl x
    have hx' : φ (IsLocalization.mk' L a s) = c := by rw [← hx]; exact congrArg φ aux_sym_10975
    have hc' : (c : S) * i f = 1 := congrArg Subtype.val hc
    have h2 : i (a * f) = i s := by
      rw [map_mul, ← aux_sym_1068 a s, hx']
      linear_combination (i s) * hc'
    exact s.2 (hi h2 ▸ P.mul_mem_left a (Ideal.subset_span rfl))
  obtain ⟨O, h_step_21574, h_step_690⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : ∀ a, i a ∈ O := fun a => h_step_21574 ⟨algebraMap A L a, hφ a⟩
  have h_step_24803 : O.valuation (i f) < 1 :=
    O.mem_nonunits_iff.mp (h_step_690 ⟨⟨i f, h_step_48527⟩, Ideal.subset_span rfl, rfl⟩)
  refine ⟨O, fun a => ⟨hmem a, fun h => ?_, ?_⟩⟩
  · by_contra aux_sym_8343
    have hs : a ∈ P.primeCompl := fun h' => aux_sym_8343 (Ideal.mem_span_singleton.mp h')
    have ha0 : i a ≠ 0 := aux_sym_8036 a fun h0 => hs (h0 ▸ P.zero_mem)
    have hinv : (i a)⁻¹ ∈ O := by
      refine h_step_21574 ⟨IsLocalization.mk' L (1 : A) ⟨a, hs⟩, ?_⟩
      have := aux_sym_1068 1 ⟨a, hs⟩
      rw [map_one] at this
      exact eq_inv_of_mul_eq_one_left this
    have h1 : O.valuation (i a) * O.valuation (i a)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
    have h3 := mul_le_mul' (le_refl (O.valuation (i a))) ((O.valuation_le_one_iff _).mpr hinv)
    rw [h1, mul_one] at h3
    exact absurd (h3.trans_lt h) (lt_irrefl 1)
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_mul]
    calc O.valuation (i f) * O.valuation (i b) ≤ O.valuation (i f) * 1 :=
          mul_le_mul' le_rfl ((O.valuation_le_one_iff _).mpr (hmem b))
      _ < 1 := by rwa [mul_one]

theorem of_prime_lem_132 [UniqueFactorizationMonoid A] (hi : Function.Injective i) (b : A) (hb : b ≠ 0)
    (a : A) (ha : ∀ f, Prime f → f ∣ b → ∀ O : ValuationSubring S, auxDef_9723 i O f → i a / i b ∈ O) : b ∣ a := by
  revert hb a
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun b => b ≠ 0 → ∀ a, (∀ f, Prime f → f ∣ b →
      ∀ O : ValuationSubring S, auxDef_9723 i O f → i a / i b ∈ O) → b ∣ a) b (fun h => absurd rfl h)
    (fun u hu _ a _ => hu.dvd) ?_
  intro c p hc hp ih _ a ha
  have hpc : i (p * c) ≠ 0 := (map_ne_zero_iff i hi).mpr (mul_ne_zero hp.ne_zero hc)
  have hip : i p ≠ 0 := (map_ne_zero_iff i hi).mpr hp.ne_zero
  obtain ⟨O, hO⟩ := exists_of_prime_lem_5 i hi hp
  have hpa : p ∣ a := by
    refine (hO a).2.mp ?_
    have hx := ha p hp (dvd_mul_right p c) O hO
    have h1 : O.valuation (i a) = O.valuation (i a / i (p * c)) * (O.valuation (i p) * O.valuation (i c)) := by
      rw [← map_mul O.valuation (i p), ← map_mul i, ← map_mul, div_mul_cancel₀ _ hpc]
    rw [h1]
    calc O.valuation (i a / i (p * c)) * (O.valuation (i p) * O.valuation (i c))
        ≤ 1 * (O.valuation (i p) * 1) :=
          mul_le_mul' ((O.valuation_le_one_iff _).mpr hx) (mul_le_mul' le_rfl ((O.valuation_le_one_iff _).mpr (hO c).1))
      _ < 1 := by rw [one_mul, mul_one]; exact (hO p).2.mpr dvd_rfl
  obtain ⟨a', rfl⟩ := hpa
  refine mul_dvd_mul_left p (ih hc a' fun f hf hfc O hO => ?_)
  have := ha f hf (dvd_mul_of_dvd_right hfc p) O hO
  rwa [map_mul, map_mul, mul_div_mul_left _ _ hip] at this

theorem aux_lem_14276 {F : A[X]} (hF : F.Monic) {O : ValuationSubring S} (hO : ∀ a, i a ∈ O) {z : S}
    (hz : F.eval₂ i z = 0) : z ∈ O := by
  let j : A →+* O := i.codRestrict O hO
  have hint : IsIntegral O z := ⟨F.map j, hF.map j, by rw [eval₂_map]; exact hz⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact hw ▸ w.2

theorem eval_sum_eq_of_poly_lem_2 [IsAlgClosed S] [DecidableEq S] {F : A[X]} (q : A[X]) (hF : F.Monic)
    (hs : (F.map i).Separable) :
    ((F.derivative * q) %ₘ F).map i = ∑ y ∈ (F.map i).roots.toFinset,
      C (q.eval₂ i y) * (((F.map i).roots.erase y).map fun z => X - C z).prod := by
  have hG : (F.map i).Monic := hF.map i
  have aux_sym_2720 : (F.map i).Splits := IsAlgClosed.splits _
  have hnd : (F.map i).roots.Nodup := nodup_roots hs
  have hcard : (F.map i).roots.toFinset.card = F.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← aux_sym_2720.natDegree_eq_card_roots, hF.natDegree_map]
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (F.map i).roots.toFinset
  · rw [hcard, ← degree_eq_natDegree hF.ne_zero]
    exact degree_map_le.trans_lt (degree_modByMonic_lt _ hF)
  · rw [hcard, ← mem_degreeLT]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    have hy' : y ∈ (F.map i).roots := Multiset.mem_toFinset.mp hy
    have hpos : 0 < (F.map i).roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨y, hy'⟩
    rw [mem_degreeLT]
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_erase_of_mem hy',
      ← aux_sym_2720.natDegree_eq_card_roots, hF.natDegree_map] at *
    exact Nat.pred_lt hpos.ne'
  · intro z hz
    have hz' : z ∈ (F.map i).roots := Multiset.mem_toFinset.mp hz
    have h_step_18726 : F.eval₂ i z = 0 := by
      rw [← eval_map]; exact (mem_roots hG.ne_zero).mp hz'
    have key := congrArg (eval₂ i z) (modByMonic_add_div (F.derivative * q) F)
    rw [eval₂_add, eval₂_mul, h_step_18726, zero_mul, add_zero, eval₂_mul] at key
    rw [eval_map, key, eval_finset_sum, Finset.sum_eq_single z]
    · have hd := aux_sym_2720.eval_root_derivative hG hz'
      rw [derivative_map, eval_map] at hd
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_sub, eval_X, eval_C]
      rw [hd, mul_comm]
    · intro y _ hyz
      rw [eval_mul, eval_multiset_prod, Multiset.prod_eq_zero, mul_zero]
      exact Multiset.mem_map.mpr ⟨X - C z, Multiset.mem_map.mpr ⟨z, hnd.mem_erase_iff.mpr ⟨fun h => hyz h.symm, hz'⟩,
        rfl⟩, by simp⟩
    · intro h; exact absurd hz h

end AuxNs5451

open AuxNs5451 in
public theorem aux_lem_7024 : AuxNs5451 := by
  intro A _ _ _ F q Δ N hF hΔ hsep aux_sym_1515
  classical
  let K := FractionRing A
  let S := AlgebraicClosure K
  let i : A →+* S := (algebraMap K S).comp (algebraMap A K)
  have hi : Function.Injective i := (algebraMap K S).injective.comp (IsFractionRing.injective A K)
  have hs : (F.map i).Separable := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hsep
    have h := congrArg (map i) hcd
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at h
    refine ⟨C (i Δ)⁻¹ * c.map i, C (i Δ)⁻¹ * d.map i, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ ((map_ne_zero_iff i hi).mpr hΔ), C_1]
  rw [C_dvd_iff_dvd_coeff]
  intro j
  refine of_prime_lem_132 i hi (Δ ^ N) (pow_ne_zero _ hΔ) _ fun f hf h_step_43487 O hO => ?_
  have h_step_27837 : ∀ a, i a ∈ O := fun a => (hO a).1
  rw [← coeff_map, eval_sum_eq_of_poly_lem_2 i q hF hs, finset_sum_coeff, Finset.sum_div]
  refine sum_mem fun y hy => ?_
  have hy0 : F.eval₂ i y = 0 := by
    rw [← eval_map]; exact (mem_roots (hF.map i).ne_zero).mp (Multiset.mem_toFinset.mp hy)
  rw [coeff_C_mul, mul_div_right_comm]
  refine mul_mem ?_ ?_
  · rw [map_pow]; exact aux_sym_1515 S i O f y hi hf (hf.dvd_of_dvd_pow h_step_43487) hO hy0
  · have hl : (((F.map i).roots.erase y).map fun z => X - C z).prod ∈ lifts (algebraMap O S) := by
      refine Subsemiring.multiset_prod_mem _ _ fun p hp => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hp
      have h_step_18726 : F.eval₂ i z = 0 := by
        rw [← eval_map]; exact (mem_roots (hF.map i).ne_zero).mp (Multiset.mem_of_mem_erase hz)
      exact (mem_lifts _).mpr ⟨X - C ⟨z, aux_lem_14276 i hF h_step_27837 h_step_18726⟩, by simp⟩
    obtain ⟨w, hw⟩ := (lifts_iff_coeff_lifts _).mp hl j
    exact hw ▸ w.2

end aux_sym_5167.aux_sym_6953.AuxNs6656
