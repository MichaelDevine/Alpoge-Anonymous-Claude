module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation3
public import Proofs.Weierstrass.WeierstrassFinsetProdEq

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem zmod_ne_zero_of_prime_option_lem (p : ℕ) [Fact p.Prime] (c : Option (ZMod p))
    (k : (ZMod p)ˣ) : (k : ZMod p) • zmodOptionDef_5 p c ≠ 0 := by
  intro h
  cases c with
  | none => simpa [zmodOptionDef_5] using congrFun h 1
  | some t => simpa [zmodOptionDef_5] using congrFun h 0

private theorem zmod_finset_of_prime_lem_2 (p : ℕ) [Fact p.Prime] :
    Set.BijOn (fun aux_sym_3549 : Option (ZMod p) × (ZMod p)ˣ => (aux_sym_3549.2 : ZMod p) • zmodOptionDef_5 p aux_sym_3549.1)
      Set.univ (Finset.univ.erase (0 : Fin 2 → ZMod p) : Set (Fin 2 → ZMod p)) := by
  refine ⟨fun aux_sym_3549 _ => ?_, fun aux_sym_3549 _ h_step_25497 _ h => ?_, fun v aux_sym_6589 => ?_⟩
  · simpa using zmod_ne_zero_of_prime_option_lem p aux_sym_3549.1 aux_sym_3549.2
  · obtain ⟨c, k⟩ := aux_sym_3549
    obtain ⟨c', k'⟩ := h_step_25497
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases c with _ | t <;> rcases c' with _ | t' <;>
      simp only [zmodOptionDef_5, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, Units.ne_zero, Option.some.injEq] at h0 h1 ⊢
    · exact Units.ext h1
    · exact k'.ne_zero h0.symm
    · exact ⟨mul_left_cancel₀ k'.ne_zero (h0 ▸ h1), Units.ext h0⟩
  · have aux_sym_10642 : v ≠ 0 := by simpa using aux_sym_6589
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        exact aux_sym_10642 (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨(none, Units.mk0  (v 1) h1), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [zmodOptionDef_5, h0]
    · refine ⟨(some (v 1 / v    0), Units.mk0 (v 0) h0), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [zmodOptionDef_5, mul_div_cancel₀ _ h0]

open Classical in
private theorem zmod_finset_iff_of_weierstrass_lem {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    (he : weierstrassZmodDef_3 W p e) (T : auxDef_4766 W) :
    T ∈ (Finset.univ.erase (0 : Fin 2 → ZMod p)).image e ↔ p • T = 0 ∧ T ≠ 0 := by
  constructor
  · intro hT
    obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, fun h => Finset.ne_of_mem_erase aux_sym_6589 (he.1 (h.trans (map_zero e).symm))⟩
    rw [← map_nsmul, show p • v = 0 from funext fun i => by simp, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (he.2 T h1)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
      ⟨fun h => h2 (by rw [h, map_zero]), Finset.mem_univ _⟩, rfl⟩

open Classical in
private theorem zmod_finset_mem_of_weierstrass_lem {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e e' : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    (he : weierstrassZmodDef_3 W p e) (aux_sym_7719 : weierstrassZmodDef_3 W p e') :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), weierstrassFinsetProdDef _ p (e v) =
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), weierstrassFinsetProdDef _ p (e' v) := by
  rw [← Finset.prod_image he.1.injOn, ← Finset.prod_image aux_sym_7719.1.injOn]
  congr 1
  ext T
  rw [zmod_finset_iff_of_weierstrass_lem he, zmod_finset_iff_of_weierstrass_lem aux_sym_7719]

open Classical in
private theorem zmod_finset_mem_of_weierstrass_lem_2 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    (he : weierstrassZmodDef_3 W p e) :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), weierstrassFinsetProdDef _ p (e v) =
      ∏ c : Option (ZMod p), weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p
        (e (zmodOptionDef_5 p c)) ^ (p - 1) := by
  have h_step_26621 (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (e u) = p := by
    refine addOrderOf_eq_prime ?_ fun h => hu (he.1 (h.trans (map_zero e).symm))
    rw [← map_nsmul, show p • u = 0 from funext fun i => by simp, map_zero]
  have hk (c : Option (ZMod p)) (k : (ZMod p)ˣ) :
      weierstrassFinsetProdDef _ p (e ((k : ZMod p) • zmodOptionDef_5 p c)) = weierstrassFinsetProdDef _ p (e (zmodOptionDef_5 p c)) := by
    have hc : zmodOptionDef_5 p c ≠ 0 := by simpa using zmod_ne_zero_of_prime_option_lem p c 1
    refine aux_lem_3722 _ _ p _ _ Fact.out (h_step_26621 _ hc)
      (h_step_26621 _ (zmod_ne_zero_of_prime_option_lem p c k))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ZMod p).val, ?_⟩)
    rw [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb := zmod_finset_of_prime_lem_2 p
  rw [← Finset.prod_nbij (s := Finset.univ) (fun aux_sym_3549 => (aux_sym_3549.2 : ZMod p) • zmodOptionDef_5 p aux_sym_3549.1)
    (fun aux_sym_3549 _ => hb.mapsTo (Set.mem_univ aux_sym_3549)) (by simpa using hb.injOn) (by simpa using hb.surjOn)
    (fun _ _ => rfl), Finset.univ_product_univ.symm, Finset.prod_product]
  simp only [hk, Finset.prod_const, Finset.card_univ, ZMod.card_units]

open Classical in
theorem zmod_option_eq_of_weierstrass_lem (h_step_39657 : weierstrassNumberFieldZmodDef) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e) :
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) * ∏ c : Option (ZMod p),
      weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e (zmodOptionDef_5 p c)) ^ (p - 1) = 1 := by
  obtain ⟨e', aux_sym_7719, aux_sym_8200⟩ := h_step_39657 F W p hΔ hp
  rw [← zmod_finset_mem_of_weierstrass_lem_2 he, zmod_finset_mem_of_weierstrass_lem he aux_sym_7719]
  exact aux_sym_8200

end AuxNs3019
