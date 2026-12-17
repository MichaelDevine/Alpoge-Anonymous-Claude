module
public import Proofs.MvPolynomial.MvpolyAlgHomPrimeLe
public import Proofs.Galois.GaloisIntermediateFieldValuationMem

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1476
open MvPolynomial AuxNs6531

theorem poly_card_mem_of_alg_hom_lem (S : AuxNs1802) (h_step_50127 : AuxNs2802) (h_step_14446 : AuxNs5432)
    {O : ValuationSubring S.E}
    (h_step_52168 : S.AuxNs6688 O) {p : ℕ} (hp : p.Prime) (h_step_40064 : O.valuation (p : S.E) < 1) (R : AuxNs361 S O)
    (hG₀ : R.G₀ = ⊤) (hunit : O.valuation (R.n : S.E) = 1) (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_step_44751 : algHomDef_112 O p I) (σ : S.E ≃ₐ[S.k] S.E) (Φ₀ : Polynomial ℤ)
    (h_step_53276 : ∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.AuxNs56 O (Polynomial.aeval
        (S.aux_sym_47 σ) Φ₀ u) 0)
    {A : Set (S.G.AuxStruct13 S.E)} (h_step_6495 : ∀ x ∈ A, S.aux_sym_47 σ x ∈ A) (aux_sym_7472 : ∀ τ ∈ I, ∀ x ∈ A,
        S.aux_sym_47 τ x - x ∈ R.S₀)
    {x x' : S.G.AuxStruct13 S.E} (hx : x ∈ A) (hx' : x' ∈ A) (h_step_30331 : IsOfFinAddOrder (x' - x)) :
    Polynomial.aeval (S.aux_sym_47 σ) ((R.n * p ^ h_step_44751.toFinset.card) • Φ₀) (x' - x) ∈ R.S₀ := by
  obtain ⟨-, H₁, -, hH₁, -⟩ := h_step_50127 S O h_step_52168
  set y := Polynomial.aeval (S.aux_sym_47 σ) Φ₀ (x' - x) with hy
  have hyc : S.AuxNs56 O y 0 := h_step_53276 _ h_step_30331
  have aux_sym_5826 : IsOfFinAddOrder y := by
    obtain ⟨m, hm, h_step_51707⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h_step_30331
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, by rw [hy, ← map_nsmul, h_step_51707, map_zero]⟩
  obtain ⟨a, ha⟩ := AuxNs2317.eq_zero_of_prime_lem_16 S hp h_step_40064 (h_step_14446 S O h_step_52168).2 hH₁
      ((hH₁ y).2 hyc)
    aux_sym_5826.addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero y)
  have h_step_47505 : ∀ j : ℕ, ∀ t ∈ A, (S.aux_sym_47 σ ^ j) t ∈ A := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_step_6495 t ht)
  have aux_sym_4717 : ∀ τ ∈ I, S.aux_sym_47 τ y - y ∈ R.S₀ := by
    intro τ hτ
    let M : AddSubgroup (S.G.AuxStruct13 S.E) :=
      R.S₀.comap (S.aux_sym_47 τ - 1 : Module.End ℤ (S.G.AuxStruct13 S.E)).toAddMonoidHom
    have h_step_14520 : ∀ z, z ∈ M ↔ S.aux_sym_47 τ z - z ∈ R.S₀ := fun z => Iff.rfl
    have h_step_54427 : ∀ i : ℕ, ((S.aux_sym_47 σ) ^ i) (x' - x) ∈ M := by
      intro i
      rw [h_step_14520, map_sub, map_sub, show ∀ a b : S.G.AuxStruct13 S.E, S.aux_sym_47 τ a - S.aux_sym_47 τ b - (a - b) =
        (S.aux_sym_47 τ a - a) - (S.aux_sym_47 τ b - b) from fun a b => by abel]
      exact sub_mem (aux_sym_7472 τ hτ _ (h_step_47505 i _ hx')) (aux_sym_7472 τ hτ _ (h_step_47505 i _ hx))
    have aux_sym_6589 : y ∈ M := by
      rw [hy, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (h_step_54427 i) _
    exact (h_step_14520 _).1 aux_sym_6589
  have h := card_mem_of_alg_hom_prime_lem R hunit p hp h_step_40064 I hI h_step_44751 y a (by rw [hG₀]; trivial)
    (AuxStruct121.aux_lem_31300 R.toAuxStruct121 hyc) ha aux_sym_4717
  rw [map_nsmul, LinearMap.smul_apply]
  exact h

end AuxNs3019.AuxNs3294.AuxNs1476
