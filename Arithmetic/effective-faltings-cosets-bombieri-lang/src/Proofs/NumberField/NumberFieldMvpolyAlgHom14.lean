module
public import Proofs.NumberField.NumberFieldMvpolyFinrank88
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4794
open NumberField Height MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {k : Type} [Field k] {r : ℕ} {κ : Type} [Fintype κ]

abbrev mvpolyDef_208 (π : κ → MvPolynomial (Fin (r + 1)) k) : Type := Σ i, (π i).support

def coeffDef_31 (π : κ → MvPolynomial (Fin (r + 1)) k) (j : mvpolyDef_208 π) : k := (π j.1).coeff j.2

def aux_sym_10631 (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) : MvPolynomial (mvpolyDef_208 π ⊕ Fin (r + 1)) ℤ :=
  ∑ α : (π i).support, X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) 1)

open scoped Classical in
private def finsetFinsuppDef_11 (n e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

private theorem card_le_lem_224 (n e : ℕ) : (finsetFinsuppDef_11 n e).card ≤ (e + 1) ^ (n + 1) := by
  classical
  unfold finsetFinsuppDef_11
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

private theorem aux_le_lem_8643 {p : MvPolynomial (Fin (r + 1)) k} {d : ℕ} (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ (r + 1) := by
  classical
  have hsub : p.support ⊆ finsetFinsuppDef_11 r d := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun l => ?_, by simp⟩
    have h := ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hp
    rw [Finset.mem_range]
    omega
  exact (Finset.card_le_card hsub).trans (card_le_lem_224 r d)

theorem aeval_eq_of_mvpoly_lem_84 (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) (L : Type) [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval (Sum.elim (fun j => algebraMap k L (coeffDef_31 π j)) x) (aux_sym_10631 π i) = aeval x (π i) := by
  classical
  unfold aux_sym_10631
  simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one,
    one_mul, coeffDef_31]
  conv_rhs => rw [(π i).as_sum]
  rw [map_sum]
  simp only [aeval_monomial]
  exact Finset.sum_coe_sort (π i).support
    (fun α => algebraMap k L ((π i).coeff α) * α.prod fun n e => x n ^ e)

theorem of_mvpoly_lem_227 (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d)
    (i : κ) : aux_sym_388 ((d + 2) ^ (r + 2)) (aux_sym_10631 π i) := by
  classical
  have h_step_12338 : ∀ α ∈ (Finset.univ : Finset (π i).support), aux_sym_388 (1 + d)
      (X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) :
        MvPolynomial (mvpolyDef_208 π ⊕ Fin (r + 1)) ℤ) := by
    intro α _
    have hm : aux_sym_388 d (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_monomial _ one_ne_zero]
        exact (le_totalDegree α.2).trans (hd i)
      · rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        simpa using Nat.one_le_two_pow
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := aux_lem_31905 (mvpolyDef_208 π ⊕ Fin (r + 1)) (mvpolyDef_208 π ⊕ Fin (r + 1))
      1 d (X (Sum.inl ⟨i, α⟩)) (rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)))
    obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ := aux_lem_31905 (Fin (r + 1)) (mvpolyDef_208 π ⊕ Fin (r + 1)) d d
      (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) 0
    exact hmul (hX _) (h_step_55918 hm Sum.inr)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := aux_lem_31905 (mvpolyDef_208 π ⊕ Fin (r + 1)) (π i).support
    (1 + d) 0 0 0
  have h := (hsum Finset.univ _ h_step_12338).1
  rw [Finset.card_univ, Fintype.card_coe] at h
  have hle : 1 + d + (π i).support.card ≤ (d + 2) ^ (r + 2) := by
    have hc := aux_le_lem_8643 (hd i)
    have hA : (d + 1) ^ (r + 1) ≤ (d + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
    have hA1 : 1 ≤ (d + 2) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  exact ⟨h.1.trans hle, h.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

theorem card_le_of_mvpoly_lem (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d) :
    Fintype.card (mvpolyDef_208 π) ≤ Fintype.card κ * (d + 1) ^ (r + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (π i).support ≤ ∑ _i : κ, (d + 1) ^ (r + 1) :=
        Finset.sum_le_sum fun i _ => by rw [Fintype.card_coe]; exact aux_le_lem_8643 (hd i)
    _ = Fintype.card κ * (d + 1) ^ (r + 1) := by simp

theorem sum_eq_of_number_field_mvpoly_lem [NumberField k] (π : κ → MvPolynomial (Fin (r + 1)) k) :
    ∑ j, logHeight₁ (coeffDef_31 π j) = ∑ i, aux_decl_970 (π i) := by
  unfold coeffDef_31 aux_decl_970
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (π i).support (fun α => logHeight₁ ((π i).coeff α))

end AuxNs3019.AuxNs3294.AuxNs4794
