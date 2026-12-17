module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq7
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq12

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs6103.AuxNs377

private theorem aux_sym_5402 {K σ : Type} [Field K] (A : Subring K) (u : σ → K) (hu : ∀ i, u i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval u P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hu i)

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AuxNs409 r p γ K)
  {F : Type} [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {c : γ → F} {x : Fin (r + 1) → F}
  (hA : ∀ i, X.W i ∈ z.A) (h_step_51209 : ∀ i, (X.W i)⁻¹ ∈ z.A) (aux_sym_1515 : ∀ i, z.val (X.W i) = Sum.elim c x i)
include hA h_step_51209 aux_sym_1515

theorem aux_eq_lem_3660 (l : Fin (r + 1)) : z.val (X.auxDef_261 l) = x l := aux_sym_1515 (.inr l)

theorem aux_sym_2929 (b l : Fin (r + 1)) : X.aux_sym_177 b l ∈ z.A := by
  rw [aux_sym_177, div_eq_mul_inv]; exact mul_mem (hA _) (h_step_51209 _)

theorem aux_eq_lem_14933 (b l : Fin (r + 1)) : z.val (X.aux_sym_177 b l) = auxDef_8411 x b l := by
  rw [aux_sym_177, div_eq_mul_inv, auxDef_261, auxDef_261, aux_lem_585 z (hA (.inr l)) (h_step_51209 (.inr b)), aux_sym_1515 (.inr l), auxDef_8411, div_eq_mul_inv]
  show _ = x l * (x b)⁻¹
  by_cases hb : X.auxDef_261 b = 0
  · have hxb : x b = 0 := by rw [← X.aux_eq_lem_3660 z hA h_step_51209 aux_sym_1515, hb, aux_sym_290]
    rw [show X.W (.inr b) = 0 from hb, inv_zero, aux_sym_290, hxb, inv_zero]
    rfl
  · rw [(aux_sym_63 z (hA _) (h_step_51209 _) hb).1, aux_sym_1515 (.inr b)]
    rfl

theorem aux_mem_lem_2114 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.aux_sym_2394 b ε l ∈ z.A := by
  unfold aux_sym_2394; split_ifs
  · exact add_mem (one_mem _) (X.aux_sym_2929 z hA h_step_51209 aux_sym_1515 b l)
  · exact X.aux_sym_2929 z hA h_step_51209 aux_sym_1515 b l

theorem aux_lem_22758 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.aux_sym_2394 b ε l) = X.auxDef_11846 x b ε l := by
  unfold aux_sym_2394 auxDef_11846; split_ifs
  · rw [aux_lem_530 z (one_mem _) (X.aux_sym_2929 z hA h_step_51209 aux_sym_1515 b l), aux_lem_319, X.aux_eq_lem_14933 z hA h_step_51209 aux_sym_1515]
  · exact X.aux_eq_lem_14933 z hA h_step_51209 aux_sym_1515 b l

theorem aux_lem_27685 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.aux_sym_257 b ε l ∈ z.A := by
  unfold aux_sym_257; split_ifs
  · exact one_mem _
  · exact X.aux_mem_lem_2114 z hA h_step_51209 aux_sym_1515 b ε l

theorem aux_eq_lem_9283 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.aux_sym_257 b ε l) = X.auxDef_8535 x b ε l := by
  unfold aux_sym_257 auxDef_8535; split_ifs
  · exact aux_lem_319 z
  · exact X.aux_lem_22758 z hA h_step_51209 aux_sym_1515 b ε l

theorem aux_lem_381 (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : X.coeff b i l ∈ z.A := by
  refine aux_sym_5402 z.A _ (fun a => ?_) _
  rcases a with j | j
  · exact hA _
  · exact X.aux_sym_2929 z hA h_step_51209 aux_sym_1515 b j

theorem coeff_eq_lem_58 (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) :
    z.val (X.coeff b i l) = X.auxDef_1910 c x b i l := by
  have hm : ∀ a, Sum.elim (fun j => X.W (.inl j)) (X.aux_sym_177 b) a ∈ z.A := fun a => by
    rcases a with j | j
    · exact hA _
    · exact X.aux_sym_2929 z hA h_step_51209 aux_sym_1515 b j
  have he : (fun a => z.val (Sum.elim (fun j => X.W (.inl j)) (X.aux_sym_177 b) a)) = Sum.elim c (auxDef_8411 x b) := by
    funext a
    rcases a with j | j
    · exact aux_sym_1515 (.inl j)
    · exact X.aux_eq_lem_14933 z hA h_step_51209 aux_sym_1515 b j
  rw [coeff, (aux_sym_10227 z _ hm _).2, auxDef_1910, he]

theorem aux_eq_lem_14253 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    z.val (X.aux_sym_288 b ε φ a) = X.auxDef_13346 c x b ε φ a := by
  rcases a with j | t
  · exact aux_sym_1515 (.inl j)
  · exact X.aux_lem_22758 z hA h_step_51209 aux_sym_1515 b ε (φ t)

theorem sum_prod_eq_of_derivation_lem_7 (hX : X.AuxNs327 g) {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (aux_sym_2511 : X.auxDef_13547 aux_sym_1508)
    (aux_sym_5952 : ∀ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 β.1 β.2.1 β.2.2) ∈ z.A)
    (b : Fin (r + 1)) (hb : x b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    z.val (X.f s) = ∑ φ : X.T → Fin (r + 1), (∏ t, X.auxDef_1910 c x b (X.J s t) (φ t) * X.auxDef_8535 x b ε (φ t)) *
      (∏ j : X.U, c j) * z.val (aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 b ε φ)) := by
  have h_step_29888 : X.auxDef_261 b ≠ 0 := fun h => hb (by rw [← X.aux_eq_lem_3660 z hA h_step_51209 aux_sym_1515, h, aux_sym_290])
  have hP : ∀ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.aux_sym_257 b ε (φ t)) ∈ z.A := fun φ =>
    prod_mem fun t _ => mul_mem (X.aux_lem_381 z hA h_step_51209 aux_sym_1515 _ _ _) (X.aux_lem_27685 z hA h_step_51209 aux_sym_1515 _ _ _)
  have hU : (∏ j : X.U, X.W (.inl j)) ∈ z.A := prod_mem fun j _ => hA _
  rw [X.coeff_sum_eq_of_derivation_lem_2 hX aux_sym_2511 b h_step_29888 ε s, sum_lem_4 z _ _ fun φ => mul_mem (mul_mem (hP φ) hU) (aux_sym_5952 (b, ε, φ))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [aux_lem_585 z (mul_mem (hP φ) hU) (aux_sym_5952 (b, ε, φ)), aux_lem_585 z (hP φ) hU,
    aux_lem_14696 z _ _ fun t => mul_mem (X.aux_lem_381 z hA h_step_51209 aux_sym_1515 _ _ _) (X.aux_lem_27685 z hA h_step_51209 aux_sym_1515 _ _ _),
    aux_lem_14696 z _ _ fun j => hA _]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [aux_lem_585 z (X.aux_lem_381 z hA h_step_51209 aux_sym_1515 _ _ _) (X.aux_lem_27685 z hA h_step_51209 aux_sym_1515 _ _ _),
      X.coeff_eq_lem_58 z hA h_step_51209 aux_sym_1515, X.aux_eq_lem_9283 z hA h_step_51209 aux_sym_1515]
  · exact Finset.prod_congr rfl fun j _ => aux_sym_1515 _

end AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
