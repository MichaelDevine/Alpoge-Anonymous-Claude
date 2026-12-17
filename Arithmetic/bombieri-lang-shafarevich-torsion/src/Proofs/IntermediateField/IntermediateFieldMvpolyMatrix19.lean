import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly11
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq4
set_option autoImplicit false

namespace aux_sym_7646.C
open MvPolynomial aux_sym_4033 aux_sym_7646.B aux_sym_10825 AuxNs5650

theorem aux_lem_20416 : AuxStruct259 → AuxStruct2 := by
  intro o N n d k R J _ _ _ _ _ _ G x y D ⟨hG, aux_sym_10448, e, γ, can⟩ ⟨ge, top⟩ fr
  have pt := on hG ge
  have z : ∀ j, aeval x (G j) = 0 := fun j => pt.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨ρ, Δ, h⟩ := aux_decl_21 pt.1 top fr.dual (M := fun j i => aeval x (pderiv i (G j))) (fun j => by
    have := congrArg (aeval x) (hG j).sum_X_mul_pderiv
    rw [map_nsmul, z, smul_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X, mul_comm]).trans this) fun j a => (aux_decl_49 (D a) x (G j)).symm.trans (by rw [z, map_zero])
  have aux_sym_6281 : ∀ ι κ, aeval x (aux_sym_14 G ι κ) = ρ ι * Δ κ := fun ι κ => (AlgHom.map_det _ _).trans ((h κ).1 ι)
  have ch : ∀ (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) → ∃ (S : Fin n → Fin N) (ι₀ : _) (κ : Fin (N - (n + 1)) → Fin N),
      (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) ∧ O.valuation (aeval ((x l)⁻¹ • x) (aux_sym_14 G ι₀ κ)) = 1 ∧ ∀ ι, O.valuation (aeval ((x l)⁻¹ • x) (aux_sym_14 G ι κ)) ≤ 1 ∧
        O.valuation (aeval ((x l)⁻¹ • x) (aux_sym_14 G ι κ)) = O.valuation (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) *
          O.valuation (AuxNs5267.aux_sym_2504.J.aux_sym_7980 D fun b => x (S b) / x l) := fun O l aux_sym_7136 aux_sym_7933 m => by
    have ev : ∀ p : aux_sym_123 N k, ((eval₂ ((algebraMap k R).codRestrict O aux_sym_7136) (fun j => ⟨_, m j⟩) p : O) : R) = aeval ((x l)⁻¹ • x) p := fun p =>
      (eval₂_comp_left O.subtype _ _ p).trans (congrArg (eval₂ (algebraMap k R) · p) (_root_.funext fun j => div_eq_inv_mul _ _))
    obtain ⟨S, ι₀, κ, -, u, c⟩ := o.fld_2260 N n 0 0 e d k O J ((algebraMap k R).codRestrict O aux_sym_7136) G γ l (fun j => ⟨_, m j⟩) hG can (Subtype.ext (div_self aux_sym_7933))
      fun j => Subtype.ext ((ev _).trans ((aux_decl_721 (hG j) _ x).trans (by rw [z, mul_zero]; rfl)))
    refine ⟨S, ι₀, κ, c, by rw [← ev]; exact (O.valuation_eq_one_iff _).1 u, fun ι => ⟨by rw [← ev]; exact O.valuation_le_one _, ?_⟩⟩
    obtain ⟨s, t⟩ := (h κ).2 l S aux_sym_7933 c
    have a : aeval ((x l)⁻¹ • x) (aux_sym_14 G ι κ) = (x l)⁻¹ ^ ((N - (n + 1)) * (d - 1)) * aeval x (aux_sym_14 G ι κ) := det_aeval_eq_of_mvpoly_lem_4 (fun i j => (hG (ι i)).pderiv) _ x
    have b : O.valuation (Δ κ) = O.valuation (x l ^ (n + 1) * AuxNs5267.aux_sym_2504.J.aux_sym_7980 D fun b => x (S b) / x l) := by
      rw [AuxNs5267.aux_sym_2504.J.aux_sym_7980, t]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [a, aux_sym_6281, map_mul, map_mul, b, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (by rw [inv_pow]; ring)
  refine ⟨ρ, fun ι ι' κ => by rw [aux_sym_6281, aux_sym_6281, mul_left_comm], ?_, fun m g => ⟨fun hg O l ι aux_sym_7136 aux_sym_7933 aux_sym_1403 => ?_, fun hg O ⟨_, aux_sym_7136⟩ => ?_⟩⟩
  · obtain ⟨ι, κ, p, -, q⟩ := aux_sym_10448 R (algebraMap k R) x pt
    exact ⟨ι, fun r => q (by rw [← aeval_def, map_mul, aux_sym_6281, r, zero_mul, mul_zero])⟩
  · obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l aux_sym_7136 aux_sym_7933 aux_sym_1403
    have h_step_34112 : aux_sym_9017.AuxStruct153 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ aux_decl_401 n) := by
      have := aux_sym_4243 (aux_decl_401 n) fr
      rwa [show y ∘ aux_decl_401 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
    have q := o.fld_2723 N n d 0 m k k R J Empty Unit (algebraMap k R) G Empty.elim _ Fin.elim0 (fun _ => x) (D ∘ aux_decl_401 n) g hG (fun _ => pt)
      (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w a => .inr ⟨(), a⟩))) h_step_34112
      (aux_sym_1573 (aux_decl_401 n) hg) O aux_sym_7136 (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι₀) (fun _ => κ) fun _ => ⟨c, aux_sym_7933, aux_sym_1403, u⟩
    have q' : O.valuation g ≤ O.valuation (AuxNs5267.aux_sym_2504.J.aux_sym_7980 D fun b => x (S b) / x l) ^ m :=
      q.trans_eq (congrArg (O.valuation · ^ m) (Matrix.det_submatrix_equiv_self (Equiv.punitProd (Fin n)) (Matrix.of fun a b => D a (x (S b) / x l))))
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    exact (mul_le_mul' q' le_rfl).trans (by rw [← mul_pow, mul_comm, ← (v ι).2]; exact pow_le_one' (v ι).1 m)
  · obtain ⟨l, aux_sym_7933, aux_sym_1403⟩ := aux_sym_7269 O pt.1
    obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l aux_sym_7136 aux_sym_7933 aux_sym_1403
    have q := (O.valuation_le_one_iff _).2 (hg O l ι₀ aux_sym_7136 aux_sym_7933 aux_sym_1403)
    refine ⟨fun b => x (S b) / x l, fun b => aux_sym_1403 _, le_trans (le_of_eq ?_) (mul_le_mul' q le_rfl)⟩
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← (v ι₀).2, u, one_pow, mul_one]

end aux_sym_7646.C
