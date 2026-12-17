module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.NumberField.NumberFieldDerivationMvpoly33
public import Proofs.NumberField.NumberFieldMvpolyPoly55

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890
open aux_sym_5167.AuxNs2660.aux_sym_335

theorem aux_sym_8775 : AuxNs6810 := by
  intro h_step_52772 G G' hlift aux_sym_8186 aux_sym_9085 aux_sym_6873 E O g γ ι _ c ξ R hO hc hR
  have hG := hlift.1
  have up : ∀ {i : ℕ} {z : E.K}, i ≤ 99 → aux_sym_9536 (G^[i] g) E.y z → aux_sym_9536 (G' g) E.y z :=
    fun hi hz => aux_sym_10705 (hlift.le le_rfl hi) hz
  have coef : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {i : ℕ} {a : E.K}, i ≤ 98 →
      a ∈ gen c → aux_sym_9536 (G^[i] g) E.y a → (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a) := by
    intro D hD i a hi ha aux_sym_2965
    have hinv : aux_sym_9536 (G^[i + 1] g) E.y a⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (aux_sym_8186.1 E _ a a aux_sym_2965 aux_sym_2965).2.2.2.1
    refine ⟨?_, (hR.2.2.2 D hD).2 a ha (up (by omega) aux_sym_2965)⟩
    rcases O.mem_or_inv_mem a with h | h
    · exact Or.inl (hR.2.2.1 a ha (up (by omega) aux_sym_2965) h)
    · exact Or.inr (hR.2.2.1 a⁻¹ (inv_mem ha) (up (by omega) hinv) h)
  have aux_sym_5417 : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : E.K,
      IsAlgebraic (gen c) x → aux_sym_9536 g E.y x → IsIntegral R (D x / x) := by
    intro D hD x hxa aux_sym_2965
    by_cases hx : x = 0
    · rw [hx, div_zero]
      exact isIntegral_zero
    have hxi := hxa.isIntegral
    obtain ⟨aux_sym_8921, hPc⟩ := aux_sym_6873 E g γ c x hc aux_sym_2965 hxa
    set p := (minpoly (gen c) x).map (algebraMap (gen c) E.K) with h_step_493
    have hpx : p.eval x = 0 := by rw [h_step_493, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    have hpd : p.derivative.eval x = Polynomial.aeval x (minpoly (gen c) x).derivative := by
      rw [h_step_493, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact (minpoly.irreducible hxi).separable.aeval_derivative_ne_zero (minpoly.aeval _ x)
    have h_step_45916 : x * p.derivative.eval x ≠ 0 := mul_ne_zero hx hd
    have h_step_39927 : aux_sym_9536 (G^[3] g) E.y (x * p.derivative.eval x)⁻¹ := by
      have hle : p.natDegree ≤ G g := by rw [h_step_493, Polynomial.natDegree_map]; exact aux_sym_8921
      have h2 : G^[2] g = G (G g) := rfl
      have h_step_34892 : 2 * (G g + 2) ≤ G^[2] g := by
        have h4 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [h2]
        nlinarith [hG.2 (G g)]
      have hw : ∀ l, aux_sym_9536 (G^[2] g) E.y ((fun o : Option ℕ => o.elim x p.coeff) l) := by
        rintro (_ | n)
        · exact aux_sym_10705 (hG.aux_sym_582 2 g) aux_sym_2965
        · refine aux_sym_10705 (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) ?_
          show aux_sym_9536 (G^[1] g) E.y (((minpoly (gen c) x).map (algebraMap (gen c) E.K)).coeff n)
          rw [Polynomial.coeff_map]
          exact hPc n
      rw [Function.iterate_succ_apply']
      refine (aux_sym_8186.2.1 E (G^[2] g) (Option ℕ)).1 _ _ hw
        ⟨1, mvpolyFinsetFinsuppDef (p.natDegree + 1), ⟨by simp, ?_⟩, ?_, ?_, ?_⟩
      · rw [← C_1, C_apply, aux_lem_20747]
        exact Nat.one_le_two_pow
      · obtain ⟨h1, h3⟩ := mvpoly_coeff_le_lem_10 (p.natDegree + 1)
        refine ⟨h1.trans (by omega), h3.trans ?_⟩
        calc (p.natDegree + 1) * (p.natDegree + 1) ≤ 2 ^ (p.natDegree + 1) * 2 ^ (p.natDegree + 1) :=
              Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le
          _ = 2 ^ (p.natDegree + 1 + (p.natDegree + 1)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ G^[2] g := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [poly_coeff_eq_lem_20]
        exact h_step_45916
      · rw [poly_coeff_eq_lem_20, map_one, mul_inv_cancel₀ h_step_45916]
    have h_step_26437 : IsAlgebraic (gen c) (x * p.derivative.eval x)⁻¹ := by
      refine IsAlgebraic.inv ?_
      have hmem : x * p.derivative.eval x ∈ Algebra.adjoin (gen c) {x} := by
        rw [hpd]
        exact mul_mem (Algebra.subset_adjoin rfl) (Polynomial.aeval_mem_adjoin_singleton _ _)
      exact (IsIntegral.of_mem_of_fg _ hxi.fg_adjoin_singleton _ hmem).isAlgebraic
    obtain ⟨-, aux_sym_9943⟩ := aux_sym_6873 E (G^[3] g) γ c _
      ⟨hc.1.trans (hG.aux_sym_582 3 g), hc.2.1.trans (hG.aux_sym_582 3 g),
        fun l => aux_sym_10705 (hG.aux_sym_582 3 g) (hc.2.2 l)⟩ h_step_39927 h_step_26437
    set q := (minpoly (gen c) (x * p.derivative.eval x)⁻¹).map (algebraMap (gen c) E.K) with h_step_34025
    have h_step_14307 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by
      rw [h_step_34025, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    refine of_poly_subalgebra_lem_2 D h_step_52772 hR.1 (hR.2.2.2 D hD).1 ((minpoly.monic hxi).map _)
      ((minpoly.monic h_step_26437.isIntegral).map _) ?_ hx hpx hd h_step_14307
    rintro a (ha | ha)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 1) (by norm_num) (SetLike.coe_mem _) (hPc n)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 4) (by norm_num) (SetLike.coe_mem _) (aux_sym_9943 n)
  have hfin : {x | IsAlgebraic (gen c) x ∧ aux_sym_9536 g E.y x ∧ x ∈ O}.Finite :=
    (aux_sym_9085 E g hc.1).1.subset fun x hx => hx.2.1
  set T := hfin.toFinset
  have hT : ∀ x, x ∈ (T : Set E.K) ↔ IsAlgebraic (gen c) x ∧ aux_sym_9536 g E.y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ E.K := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set E.K) = Algebra.adjoin ℚ ((R : Set E.K) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set E.K), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs aux_sym_2965 h_step_16278 => le_sup_right (a := R) (Algebra.subset_adjoin ((hT s).2 ⟨hs, aux_sym_2965, h_step_16278⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs aux_sym_2965 => aux_lem_21223 le_sup_left (aux_sym_5417 D hD s hs aux_sym_2965)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun t ht => ((hT t).1 ht).2.2) :
      R ⊔ Algebra.adjoin ℚ (T : Set E.K) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact aux_lem_21223 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hra, hrs, -⟩ := (hT r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (of_subalgebra_lem_53 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (aux_lem_21223 le_sup_left (aux_sym_5417 D hD r hra hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu aux_sym_6589 =>
      rw [map_add]
      exact hu.add aux_sym_6589
    | mul u v hu' hv' hu aux_sym_6589 =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((of_subalgebra_lem_53 hu').mul aux_sym_6589).add ((of_subalgebra_lem_53 hv').mul hu)

end aux_sym_5167.AuxNs2660
