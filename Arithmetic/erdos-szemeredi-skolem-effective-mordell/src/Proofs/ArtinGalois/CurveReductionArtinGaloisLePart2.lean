module
public import Proofs.ArtinGalois.CurveReductionSum82
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart4
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart20

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

open Classical in
def IsArtinGaloisLePred110 (t f : F) : CoreArithmeticNs226 k F → F := fun P => if P.1 t ≤ 1 then 0 else f

theorem abs_mem_lem_268 (t f : F) : (IsArtinGaloisLePred110 t f : CoreArithmeticNs226 k F → F) ∈ submoduleDef_132 k F := by
  refine artin_galois_mem_of_abs_lem ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact Set.finite_empty.subset fun P hP => hP (by simp [IsArtinGaloisLePred110])
  · exact (convex_measure_lt_lem_4 (k := k) ht).subset fun P hP h1 => hP (by simp [IsArtinGaloisLePred110, h1])

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_ne_zero_lem_582 (h t f : F) : h • (IsArtinGaloisLePred110 t f : CoreArithmeticNs226 k F → F) = IsArtinGaloisLePred110 t (h * f) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [IsArtinGaloisLePred110, hP]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_eq_lem_5860 (t f : F) {n : ℕ} (hn : n ≠ 0) :
    (IsArtinGaloisLePred110 t f : CoreArithmeticNs226 k F → F) ^ n = IsArtinGaloisLePred110 t (f ^ n) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [IsArtinGaloisLePred110, hP, hn]

theorem coeff_nat_deg_eq_lem_36 {t : F} (ht : IsDerivCoeffExistsPred2 k t) {f : F} {N B : k[X]}
    (hB : B.Monic) (hf : Algebra.trace k⟮t⟯ F f =
      aeval (AdjoinSimple.gen k t) N / aeval (AdjoinSimple.gen k t) B) :
    sumDef_82 k t (IsArtinGaloisLePred110 t f) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  classical
  let _ : CoreArithmeticNs2252 k k⟮t⟯ := artin_galois_prop_lem_1954 ht
  set ξ := AdjoinSimple.gen k t with hξ
  have top : k⟮ξ⟯ = ⊤ := (lift_inj _ _).1 (by rw [lift_adjoin_simple, lift_top]; rfl)
  obtain ⟨e, e1, e2⟩ := artin_galois_eq_lem_5590 top
  have pole : ∀ b : CoreArithmeticNs226 k k⟮t⟯, ¬ b.1 ξ ≤ 1 ↔ b = e none := by
    intro b
    obtain ⟨o, rfl⟩ := e.surjective b
    cases o with
    | none => simp only [iff_true]; rw [← CoreArithmeticNs226.val_eq_zero_lem_16, e1]; omega
    | some a =>
      have coeff_ne_zero_of_val_lem : e (some a) ≠ e none := by simp
      have h0 := congrArg (fun D : CoreArithmeticNs1746 k k⟮t⟯ => D (e (some a))) (e2 0)
      simp [supp_eq_lem_4] at h0
      simp only [coeff_ne_zero_of_val_lem, iff_false, not_not]
      rw [← CoreArithmeticNs226.val_eq_zero_lem_16, h0, Finsupp.single_apply]
      split_ifs <;> omega
  have val_fld_1804 : ∀ Q : CoreArithmeticNs226 k F, (artinGaloisDef_588 t).tensor_liouville_le_lem_2 Q = e none ↔ ¬ Q.1 t ≤ 1 := by
    intro Q
    rw [← pole, ← (artin_galois_eq_lem_4244 (artinGaloisDef_588 t) Q ξ)]
    rfl
  have hsum := artin_galois_prop_lem_2100 ht f (e none)
  rw [hf, coeff_nat_deg_eq_lem_32 (artin_galois_mem_lem_46 ht) e1 N hB] at hsum
  rw [← hsum, sumDef_82]
  refine finsum_congr fun Q => ?_
  rw [finsum_eq_if, IsArtinGaloisLePred110]
  by_cases h : Q.1 t ≤ 1
  · have h' : ¬ (artinGaloisDef_588 t).tensor_liouville_le_lem_2 Q = e none := fun e => (val_fld_1804 Q).1 e h
    simp only [h, h', ↓reduceIte]
    simpa using artin_galois_mem_lem_782 ht Q 0 0
  · simp only [h, (val_fld_1804 Q).2 h, ↓reduceIte]

theorem coeff_eq_lem_778 {x t : F} (hx : IsDerivCoeffExistsPred2 k x) (ht : IsDerivCoeffExistsPred2 k t) {f : F} {Q : k[X]}
    (hf : Algebra.trace k⟮t⟯ F f = aeval (AdjoinSimple.gen k t) Q) (n : ℕ) :
    sumDef_82 k x (IsArtinGaloisLePred110 t (f * (t ^ (n + 1))⁻¹ * matrixLinearDef_196 k x t)) = -Q.coeff n := by
  have e1 : (IsArtinGaloisLePred110 t (f * (t ^ (n + 1))⁻¹ * matrixLinearDef_196 k x t) : CoreArithmeticNs226 k F → F) =
      matrixLinearDef_196 k x t • (IsArtinGaloisLePred110 t (f * (t ^ (n + 1))⁻¹) : CoreArithmeticNs226 k F → F) := by
    rw [artin_galois_ne_zero_lem_582, mul_comm (matrixLinearDef_196 k x t)]
  rw [e1, ← artin_galois_eq_lem_9178 hx ht]
  have hB : ((X : k[X]) ^ (n + 1)).Monic := monic_X_pow _
  have tr : Algebra.trace k⟮t⟯ F (f * (t ^ (n + 1))⁻¹) =
      aeval (AdjoinSimple.gen k t) Q / aeval (AdjoinSimple.gen k t) ((X : k[X]) ^ (n + 1)) := by
    have h1 : (t ^ (n + 1))⁻¹ = algebraMap k⟮t⟯ F ((AdjoinSimple.gen k t ^ (n + 1))⁻¹) := by
      rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
    rw [h1, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, hf, smul_eq_mul, aeval_X_pow,
      div_eq_inv_mul]
  rw [coeff_nat_deg_eq_lem_36 ht hB tr, natDegree_X_pow, Nat.add_sub_cancel]
  congr 1
  conv_rhs => rw [← modByMonic_add_div Q ((X : k[X]) ^ (n + 1))]
  rw [coeff_add, coeff_X_pow_mul']
  simp

end Arithmetic2.CurveReduction
