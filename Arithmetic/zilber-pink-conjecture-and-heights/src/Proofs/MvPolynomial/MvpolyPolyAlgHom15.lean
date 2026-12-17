module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq8
public import Proofs.MvPolynomial.MvpolyPolyFinset10
public import Proofs.MvPolynomial.MvpolyFinsetCardEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72

namespace MvpolyPolyNs91

theorem of_mvpoly_poly_lem_97 {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      mvpolyPolyEvalDef_14 c t θ W := by
  unfold mvpolyPolyEvalDef_14
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [aux_sym_636]) (fun i => ?_)
  cases i <;> simp [aux_sym_636]

theorem of_mvpoly_poly_lem_108 {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : AuxNs4315 b F) :
    AuxNs302 b b F := h

end MvpolyPolyNs91

open MvpolyPolyNs91 in
theorem aux_lem_10405 : auxDef_4701 := by
  intro _ γ ι s b W D P hW h_step_39649 h_step_46571 hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with h_step_44747
  have hW' : W'.Monic := hW.map _
  have aux_sym_8921 : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := (D * P) ^ W'.natDegree %ₘ W' with hF
  have h_step_19074 : AuxNs302 b b W' := by
    refine ⟨natDegree_map_le.trans h_step_39649.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs409.AuxNs5374.aux_sym_10023 hinj (h_step_39649.2 k)
  have hsF : AuxNs302 b ((b + 2) ^ 4) F := by
    have h1 := of_mvpoly_lem_353 (of_mvpoly_poly_lem_108 h_step_46571) (of_mvpoly_poly_lem_108 hPb)
    have h2 := of_mvpoly_lem_52 h1 W'.natDegree
    have hd : W'.natDegree ≤ b := aux_sym_8921 ▸ h_step_39649.1
    have h3 := of_mvpoly_poly_lem_41 hW' h_step_19074 h2
    refine aux_lem_20031 h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have aux_sym_7858 : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := AuxNs1574.aux_lem_26256 F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← MvpolyPolyNs.poly_alg_hom_iff_of_mvpoly_lem (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, of_mvpoly_poly_lem_97]
  have hmul : mvpolyPolyEvalDef_14 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      mvpolyPolyEvalDef_14 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        mvpolyPolyEvalDef_14 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [mvpolyPolyEvalDef_14, eval₂_mul]
  rw [hmul]
  constructor
  · intro h h_step_30850
    by_cases hD : mvpolyPolyEvalDef_14 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h h_step_30850 hD, mul_zero]
  · intro h h_step_30850 hD
    exact (mul_eq_zero.mp (h h_step_30850)).resolve_left hD

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
