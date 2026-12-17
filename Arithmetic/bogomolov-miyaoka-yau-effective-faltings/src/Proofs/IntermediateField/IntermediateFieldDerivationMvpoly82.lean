module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs4808

theorem aux_sym_6781 {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : aux_sym_9536 g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_step_8519, -, hH⟩ := hx
  have h : IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
    refine not_not.mp fun h => h_step_8519 ?_
    have hind := (hy.option_iff_transcendental x).mpr h
    refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
    rw [aeval_map_algebraMap, map_zero, map_zero]
    exact hH
  exact h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin E _)

theorem eq_of_derivation_lem_233 (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (D : Derivation S.E Ω Ω) (P : S.G.AuxStruct13 Ω) (n : ℕ) : S.derivationDef_128 D (n • P) = n • S.derivationDef_128 D P := by
  funext a
  simp only [AuxNs1802.derivationDef_128, map_nsmul, Pi.smul_apply]

theorem aux_eq_zero_lem_433 (S : AuxNs1802) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (ho : S.ω.auxDef_5983 o ξ) (hP : P.AuxNs346 ξ)
    (hb : IsTranscendenceBasis S.E fun t : T => ξ t) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)}
    {aux_sym_444 : Fin (S.r + 1) → Ω} (ho' : S.ω.auxDef_5983 o' aux_sym_444) (hP' : (R • P).AuxNs346 aux_sym_444) (D : Derivation S.E Ω Ω)
    (hD : ∀ l, D (aux_sym_444 l) = 0) : D = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have aux_sym_6589 : ∀ a, S.derivationDef_128 D (R • P) a = 0 := fun a => by
    rw [AuxNs1802.derivationDef_128, S.G.aux_lem_11449 S.homogeneous a _ hP' ho']
    simp [AuxNs3590.aux_sym_42, hD]
  have hv' : ∀ a, S.ω.aux_sym_42 a o ξ (D.restrictScalars S.k) = 0 := fun a => by
    have h := aux_sym_6589 a
    rw [eq_of_derivation_lem_233, Pi.smul_apply, nsmul_eq_mul, AuxNs1802.derivationDef_128, S.G.aux_lem_11449 S.homogeneous a _ hP ho] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hR)
  have hξ := S.spanning Ω o ξ ho (D.restrictScalars S.k) hv'
  ext f
  rw [Derivation.zero_apply]
  exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range fun t : T => ξ t)
    (by rintro _ ⟨t, rfl⟩; exact hξ t) (hb.isAlgebraic_field.isAlgebraic f)

end AuxNs4808

open AuxNs4808 in
theorem finset_exists_lem_14 {G : ℕ → ℕ} (hT : AuxNs210 G) (aux_sym_3059 : AuxNs1276 G) (hG : aux_sym_8606 G) (S : AuxNs1802)
    {g : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AuxNs3565 g P o ξ T) (hb : IsTranscendenceBasis S.E fun t : T => ξ t)
    {R : ℕ} (hR : R ≠ 0) (h_step_4125 : R ≤ g) :
    ∃ (o' : Fin (S.r + 1)) (aux_sym_444 : Fin (S.r + 1) → Ω) (T' : Finset (Fin (S.r + 1))),
      S.AuxNs3565 (G (G g)) (R • P) o' aux_sym_444 T' ∧ IsTranscendenceBasis S.E (fun t : T' => aux_sym_444 t) ∧
        ∀ l, aux_sym_9536 (G g) (fun t : T => ξ t) (aux_sym_444 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hcard : Fintype.card T ≤ g := by
    have h := Finset.card_le_univ T
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    omega
  have h_step_2695 : g ≤ G g := ((Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)).trans' (by omega)).trans (hG.2 g)
  obtain ⟨o', aux_sym_444, ho', hP', hs⟩ := aux_sym_3059 S g θ hS Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (R : ℤ)) (by simpa using hcard) hP.2.2.1 fun _ => ⟨hP.2.1, by simpa using h_step_4125, hP.2.2.2⟩
  have hP'' : (R • P).AuxNs346 aux_sym_444 := by simpa using hP'
  obtain ⟨T', h_step_24740, h_step_27515⟩ := S.finset_exists_of_card_lem_2 hT.1.2.2.1 hG
    ((S.aux_iff_lem_1309 _).1 hP.2.2.1) (hcard.trans h_step_2695) aux_sym_444 (hr.trans h_step_2695) hs
  have hind : AlgebraicIndependent S.E (fun t : T' => aux_sym_444 t) := (S.aux_iff_lem_1309 _).2 h_step_24740
  refine ⟨o', aux_sym_444, T', ⟨ho', hP'', hind, h_step_27515⟩, ?_, hs⟩
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun c => ?_⟩
  by_contra hc
  obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.derivation_eq_lem (K := Ω) ((hind.option_iff_transcendental c).2 hc)
    fun j => j.elim (1 : Ω) fun _ => 0
  have h_step_12634 : ∀ l, D (aux_sym_444 l) = 0 := fun l =>
    IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range fun t : T' => aux_sym_444 t)
      (by rintro _ ⟨t, rfl⟩; simpa using hD (some t)) (aux_sym_6781 hind (h_step_27515 l))
  have h1 := hD none
  rw [aux_eq_zero_lem_433 S hP.1 hP.2.1 hb hR ho' hP'' D h_step_12634] at h1
  simp at h1

end AuxNs3019.AuxNs3294.AuxNs5236
