import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem4

set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 Set

namespace aux_sym_7646.E

theorem aux_lem_13388 : AuxStruct3 → AuxStruct338 → idealRingHomAevalDef_2 → intermediateFieldAevalDef → AuxNs88 := by
  classical
  intro o _ aux_sym_1545 tm N n d a b k J _ _ _ G hG M L _ _ ξ σ top h hσ μ κ
  by_cases inj : Function.Injective κ
  swap
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 inj
    rw [aux_sym_14, Matrix.det_zero_of_column_eq ne fun s => by rw [Matrix.of_apply, Matrix.of_apply, e], map_zero, zero_mul]
    exact zero_mem _
  have h' : ∀ f, aeval ξ f = 0 ↔ f ∈ aux_decl_279 (gen G) := h
  have x0 : ξ ≠ 0 := fun z => one_ne_zero ((map_one (aeval ξ : aux_sym_123 N k →ₐ[k] L)).symm.trans ((h 1).2 fun l => by
    obtain ⟨e, q⟩ := (h (X l)).1 (by rw [aeval_X, z]; rfl) l
    exact ⟨e + 1, by rwa [mul_one, pow_succ]⟩))
  obtain ⟨e, γ, -, can⟩ := M.canonical
  obtain ⟨w, -, w₁, w₂, -⟩ := can L (algebraMap k L) ξ x0 fun f m => (h' f).2 m
  have rk := aux_sym_5246.aux_decl_128 o.aux_sym_7306 o.derive top h' ⟨w₁, w₂⟩
  have le : n + 1 ≤ N := by simpa using w₁.fintype_card_le_finrank
  obtain ⟨l, l₁, l₂⟩ := aux_sym_1545 N (n + 1) k (aux_decl_279 (gen G)) ((o.gen N k J G).2.1 (fun _ => d) hG).2.1 fun l _ => by
    by_contra q
    refine aux_sym_5246.aux_sym_242 o.aux_sym_7306 rk (fun i => aeval ξ (l i)) (algebraicIndependent_iff.2 fun R z => by_contra fun aux_sym_7579 => q ⟨R, aux_sym_7579, (h' _).1 ?_⟩)
    exact (comp_aeval_apply l (aeval ξ : aux_sym_123 N k →ₐ[k] L) R).trans z
  obtain ⟨p, u, u0, p0, hp⟩ := aux_sym_5246.aux_sym_5631 o hG (fun j => (h' _).2 ((o.sat N k _).1 (Ideal.subset_span ⟨j, rfl⟩))) l l₁
    (fun K _ φ x q => l₂ K φ x (((o.sat N k _).2.2.2.1 K φ x).1.2 q)) μ κ
  have := aux_sym_5246.aux_sym_215 (Algebra.adjoin k (range ξ)).toSubmodule (p * Polynomial.C σ) u0 fun t q => by
    obtain ⟨η, H, e₁, e₂, e₃, e₄⟩ := hp t q
    have top' : IntermediateField.adjoin k (range η) = ⊤ := top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 fun y m =>
      IntermediateField.algebra_adjoin_le_adjoin k _ (e₁.ge (Algebra.subset_adjoin m))))
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← e₄, ← e₁]
    refine tm N _ k L η κ H σ top' e₂ (aux_sym_5246.aux_lem_150 o.aux_sym_7306 (fun y => ?_) ?_) e₃ (e₁.symm ▸ hσ)
    · have s : range (fun i : {i // i ∉ range κ} => η i) = η '' (range κ)ᶜ := (image_eq_range η _).symm
      rw [s]
      have m : IntermediateField.adjoin k (range η) ≤ (algebraicClosure (IntermediateField.adjoin k (η '' (range κ)ᶜ)) L).restrictScalars k :=
        IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun i => mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (e₃ i).isAlgebraic))
      exact mem_algebraicClosure_iff.1 (m (top'.ge trivial))
    · have c : Fintype.card {i // i ∈ range κ} = N - (n + 1) := (Fintype.card_congr (Equiv.ofInjective κ inj).symm).trans (Fintype.card_fin _)
      rw [rk, Fintype.card_subtype_compl, c, Fintype.card_fin]
      omega
  rwa [Polynomial.eval_mul, Polynomial.eval_C, p0] at this

end aux_sym_7646.E
