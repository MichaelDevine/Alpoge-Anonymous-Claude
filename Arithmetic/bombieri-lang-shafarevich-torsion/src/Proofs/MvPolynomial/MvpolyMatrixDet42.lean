import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly48

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4157 MvPolynomial aux_sym_5167.V

theorem aux_lem_17741 : auxDef_12237 := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs2905.derivation_lem_7 hD hE
    (aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs2905.aux_lem_519 P T hP)
  have hδ := aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs2905.det_ne_zero_lem P.aux_sym_1508 b hbt
  set δ := (Matrix.of fun l j => P.aux_sym_1508 j ((P.x ∘ T) l)).det
  let P' : Pair := { P with aux_sym_1508 := b }
  have h_step_4656 : ∀ u, P.aux_sym_10671 u = P'.aux_sym_10671 u * δ := fun u =>
    aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs2905.matrix_det_of_derivation_lem_7 P.aux_sym_1508 b hb u
  let 𝒞' : AuxNs6103.aux_sym_280 P' m k fun i => f i / δ ^ m :=
    { aux_sym_5798 := 𝒞.aux_sym_5798, aux_sym_10853 := 𝒞.aux_sym_10853, aux_sym_7565 := 𝒞.aux_sym_7565, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [h_step_4656, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.aux_sym_7565 t) ^ k) = _
        rw [show AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.aux_sym_7565 t) ^ k) =
          AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.s t) * (f i / P.x (𝒞.aux_sym_7565 t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
