module
public import Proofs.Derivation.DerivationMvpolyRingHomEq12

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs554

theorem sum_eq_lem_664 (S : AuxNs1802) (hC : AuxNs2887) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.intermediateFieldMvpolyAevalDef o ζ) (Φ : S.ω.AuxNs1344 o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_step_30632 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {L : Type} [Field L] [Algebra S.k L] (x : Fin (S.r + 1) → L) (hx : S.ω.auxDef_5983 b x)
    (D : Derivation S.k L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.aux_sym_42 a b x D * aeval x (d a l) := by
  obtain ⟨K₀, _, _, _, _, Z, -, aux_sym_5944⟩ := AuxNs1802.aux_eq_lem_16292 hC S hgen
  let Ω := AlgebraicClosure L
  let h_step_28677 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_step_28677.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_step_28677.commutes c).symm
  obtain ⟨D₁, h_step_41229⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := S.k) (C := L) (K := Ω) D
  have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
    IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
  obtain ⟨h_step_12969, h_step_47296⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := S.k) (C := S.E) (K := Ω) D₁ hE
  have hc : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap L Ω (x m)) p = algebraMap L Ω (aeval x p) := fun p =>
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.k L Ω) x p
  have h_step_30220 : S.ω.auxDef_5983 b fun m => algebraMap L Ω (x m) :=
    ⟨hx.1, show algebraMap L Ω (x b) = 1 by rw [hx.2.1, map_one], fun i => by rw [hc, hx.2.2 i, map_zero]⟩
  have key := aeval_sum_eq_of_derivation_lem_2 S hgen Φ hb h_step_30632 d hd aux_sym_5944 _ h_step_30220 h_step_12969 l
  apply (algebraMap L Ω).injective
  rw [← h_step_41229, ← h_step_47296, key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [AuxNs3590.aux_sym_42, map_mul, map_sum, hc, h_step_47296, h_step_41229]

end AuxNs554

theorem aux_lem_2671 : AuxNs554 := by
  intro hC h_step_36498 k _ _ r ι ρ hρ ω G aux_sym_2720 aux_sym_446 K _ _ o ζ hgen b hb
  classical
  by_cases h_step_30632 : ζ b = 0
  · refine ⟨fun _ _ => 0, fun L _ _ x hx D l => absurd ?_ (one_ne_zero (α := L))⟩
    obtain ⟨P, hP⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
    have h0 := hgen.2.2 L P (X b) 1 (isHomogeneous_X k b) (by simp [h_step_30632])
    obtain ⟨u, -, hxu⟩ := (AuxNs3590.AuxStruct13.aux_lem_21389 P).aux_lem_11091 hP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact this
  obtain ⟨Φ⟩ := h_step_36498 k r ι ρ hρ ω G aux_sym_2720 aux_sym_446 K o ζ hgen
  have hreg := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hreg
  choose h hh using hreg
  obtain ⟨lam, aux_sym_6910⟩ := AuxNs554.sum_eq_of_lin_indep_lem Φ.independent
  refine ⟨fun a l => ∑ j, C (lam a j) * h j l, fun L _ _ x hx D l => ?_⟩
  have hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
      Φ.D i (ζ l / ζ b) := by
    intro i l
    have e1 : ∀ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
        ∑ j, algebraMap k K (Φ.e i a * lam a j) * aeval (fun m => ζ m / ζ b) (h j l) := fun a => by
      simp only [map_sum, map_mul, aeval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, aux_sym_6910]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp)]
    rw [if_pos rfl, map_one, one_mul, hh]
  exact AuxNs554.sum_eq_lem_664
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := aux_sym_2720, closed := aux_sym_446,
      E := AlgebraicClosure k } hC hgen Φ hb h_step_30632 _ hd x hx D l

end AuxNs3019.AuxNs3294
