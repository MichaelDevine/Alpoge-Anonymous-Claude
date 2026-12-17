module
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule4
public import Proofs.IntermediateField.IntermediateFieldDerivationTraceEq2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe17

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

open Classical in
def aux_sym_7233 (t f : F) : aux_sym_360 k F → F := fun P => if P.1 t ≤ 1 then 0 else f

theorem aux_mem_lem_1777 (t f : F) : (aux_sym_7233 t f : aux_sym_360 k F → F) ∈ aux_sym_4330 k F := by
  refine aux_mem_lem_2604 ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact Set.finite_empty.subset fun P hP => hP (by simp [aux_sym_7233])
  · exact (aux_lem_573 (k := k) ht).subset fun P hP h1 => hP (by simp [aux_sym_7233, h1])

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_eq_lem_10803 (h t f : F) : h • (aux_sym_7233 t f : aux_sym_360 k F → F) = aux_sym_7233 t (h * f) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [aux_sym_7233, hP]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_eq_lem_9346 (t f : F) {n : ℕ} (hn : n ≠ 0) :
    (aux_sym_7233 t f : aux_sym_360 k F → F) ^ n = aux_sym_7233 t (f ^ n) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [aux_sym_7233, hP, hn]

theorem poly_coeff_eq_of_trace_lem {t : F} (ht : auxDef_12956 k t) {f : F} {N B : k[X]}
    (hB : B.Monic) (hf : Algebra.trace k⟮t⟯ F f =
      aeval (AdjoinSimple.gen k t) N / aeval (AdjoinSimple.gen k t) B) :
    sumDef_32 k t (aux_sym_7233 t f) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  classical
  let _ : aux_sym_6047 k k⟮t⟯ := aux_lem_20822 ht
  set ξ := AdjoinSimple.gen k t with hξ
  have top : k⟮ξ⟯ = ⊤ := (lift_inj _ _).1 (by rw [lift_adjoin_simple, lift_top]; rfl)
  obtain ⟨e, e1, e2⟩ := alg_hom_option_eq_lem_2 top
  have pole : ∀ b : aux_sym_360 k k⟮t⟯, ¬ b.1 ξ ≤ 1 ↔ b = e none := by
    intro b
    obtain ⟨o, rfl⟩ := e.surjective b
    cases o with
    | none => simp only [iff_true]; rw [← aux_sym_360.aux_lem_29087, e1]; omega
    | some a =>
      have aux_sym_8036 : e (some a) ≠ e none := by simp
      have h0 := congrArg (fun D : aux_sym_4569 k k⟮t⟯ => D (e (some a))) (e2 0)
      simp [aux_eq_lem_1001] at h0
      simp only [aux_sym_8036, iff_false, not_not]
      rw [← aux_sym_360.aux_lem_29087, h0, Finsupp.single_apply]
      split_ifs <;> omega
  have aux_sym_3171 : ∀ Q : aux_sym_360 k F, (intermediateFieldDef_25 t).aux_sym_81 Q = e none ↔ ¬ Q.1 t ≤ 1 := by
    intro Q
    rw [← pole, ← (aux_lem_13791 (intermediateFieldDef_25 t) Q ξ)]
    rfl
  have hsum := aux_lem_22467 ht f (e none)
  rw [hf, poly_coeff_eq_lem_19 (intermediate_field_lem_6 ht) e1 N hB] at hsum
  rw [← hsum, sumDef_32]
  refine finsum_congr fun Q => ?_
  rw [finsum_eq_if, aux_sym_7233]
  by_cases h : Q.1 t ≤ 1
  · have h' : ¬ (intermediateFieldDef_25 t).aux_sym_81 Q = e none := fun e => (aux_sym_3171 Q).1 e h
    simp only [h, h', ↓reduceIte]
    simpa using aux_eq_lem_9274 ht Q 0 0
  · simp only [h, (aux_sym_3171 Q).2 h, ↓reduceIte]

theorem coeff_eq_of_poly_trace_lem_2 {x t : F} (hx : auxDef_12956 k x) (ht : auxDef_12956 k t) {f : F} {Q : k[X]}
    (hf : Algebra.trace k⟮t⟯ F f = aeval (AdjoinSimple.gen k t) Q) (n : ℕ) :
    sumDef_32 k x (aux_sym_7233 t (f * (t ^ (n + 1))⁻¹ * aux_sym_1376 k x t)) = -Q.coeff n := by
  have e1 : (aux_sym_7233 t (f * (t ^ (n + 1))⁻¹ * aux_sym_1376 k x t) : aux_sym_360 k F → F) =
      aux_sym_1376 k x t • (aux_sym_7233 t (f * (t ^ (n + 1))⁻¹) : aux_sym_360 k F → F) := by
    rw [aux_eq_lem_10803, mul_comm (aux_sym_1376 k x t)]
  rw [e1, ← aux_eq_lem_14482 hx ht]
  have hB : ((X : k[X]) ^ (n + 1)).Monic := monic_X_pow _
  have tr : Algebra.trace k⟮t⟯ F (f * (t ^ (n + 1))⁻¹) =
      aeval (AdjoinSimple.gen k t) Q / aeval (AdjoinSimple.gen k t) ((X : k[X]) ^ (n + 1)) := by
    have h1 : (t ^ (n + 1))⁻¹ = algebraMap k⟮t⟯ F ((AdjoinSimple.gen k t ^ (n + 1))⁻¹) := by
      rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
    rw [h1, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, hf, smul_eq_mul, aeval_X_pow,
      div_eq_inv_mul]
  rw [poly_coeff_eq_of_trace_lem ht hB tr, natDegree_X_pow, Nat.add_sub_cancel]
  congr 1
  conv_rhs => rw [← modByMonic_add_div Q ((X : k[X]) ^ (n + 1))]
  rw [coeff_add, coeff_X_pow_mul']
  simp

end aux_sym_5167.aux_sym_3096
