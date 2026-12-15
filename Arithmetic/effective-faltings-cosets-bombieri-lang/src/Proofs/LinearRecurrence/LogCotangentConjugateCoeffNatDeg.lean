module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.ArtinGalois.ArtinGaloisEndomorphismNEndomorphismCoreArithmeticMe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Polynomial Arithmetic2.V.EffectiveForm

namespace LinearRecurrenceConjugateNs

theorem coeff_nat_deg_sum_mem_lem_26 {j : ℕ} (hj : j ≠ 0) (p : ℤ[X]) (k : ℕ) :
    (p * X ^ k) %ₘ (X ^ j - 1) = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j) := by
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  rw [modByMonic_eq_of_dvd_sub hg (p₂ := ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j)),
    (modByMonic_eq_self_iff hg).2]
  · rw [show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], degree_X_pow_sub_C (Nat.pos_of_ne_zero hj),
      degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := Nat.mod_lt (l + k) (Nat.pos_of_ne_zero hj)
    omega
  · rw [show p * X ^ k = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ l * X ^ k by
      rw [← Finset.sum_mul, ← p.as_sum_range_C_mul_X_pow], ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [mul_assoc, ← pow_add, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show (X : ℤ[X]) ^ (l + k) = X ^ ((l + k) % j) * (X ^ j) ^ ((l + k) / j) by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div], ← mul_sub_one]
    refine dvd_mul_of_dvd_right ?_ _
    simpa using sub_dvd_pow_sub_pow (X ^ j : ℤ[X]) 1 ((l + k) / j)

theorem coeff_abs_le_lem_54 {j c : ℕ} (hj : j ≠ 0) {p : ℤ[X]} (hp : CoeffStruct26 c p) (k i : ℕ) :
    |((p * X ^ k) %ₘ (X ^ j - 1)).coeff i| ≤ (((c + 1) * c : ℕ) : ℤ) := by
  rw [coeff_nat_deg_sum_mem_lem_26 hj, finsetSum_coeff]
  have h_abs_hyp_36 : ∀ l ∈ Finset.range (p.natDegree + 1), |(C (p.coeff l) * X ^ ((l + k) % j)).coeff i| ≤ (c : ℤ) := by
    intro l _
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hp.2 l
    · simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_abs_hyp_36).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right c (Nat.succ_le_succ hp.1)

theorem linear_recurrence_exists_lem_32 {Φ : ℤ[X]} (hΦ : IsPolyPolyExistsPred Φ) {c j : ℕ} (hc : CoeffStruct26 c Φ) (hj : j ≠ 0) :
    ∃ (a b : ℤ[X]) (R : ℤ), R ≠ 0 ∧ R.natAbs ≤ j.factorial * ((c + 1) * c) ^ j ∧
      a * Φ + b * (X ^ j - 1) = C R := by
  classical
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  let pb := AdjoinRoot.powerBasis' hg
  have hdim : pb.dim = j := by
    rw [AdjoinRoot.powerBasis'_dim, show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], natDegree_X_pow_sub_C]
  let L := Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ)
  have hch : aeval (AdjoinRoot.mk (X ^ j - 1) Φ) L.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly L
  have artin_galois_eq_lem_782 : ∀ r : ℤ[X], aeval (AdjoinRoot.mk (X ^ j - 1) Φ) r = AdjoinRoot.mk (X ^ j - 1) (aeval Φ r) := by
    intro r
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
  obtain ⟨b, hb⟩ : (X ^ j - 1 : ℤ[X]) ∣ Φ * aeval Φ L.charpoly.divX + C (L.charpoly.coeff 0) := by
    have h := hch
    rw [← X_mul_divX_add L.charpoly, map_add, map_mul, aeval_X, aeval_C, artin_galois_eq_lem_782, AdjoinRoot.algebraMap_eq] at h
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_mul, AdjoinRoot.mk_C]
    exact h
  have diff_det_eq_of_matrix_lem_6 : L.det ≠ 0 := by
    obtain ⟨a₀, b₀, R₀, hR₀, h₀⟩ := hΦ j hj
    have e := congrArg (AdjoinRoot.mk (X ^ j - 1)) h₀
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq] at e
    have en := congrArg (Algebra.norm ℤ) e
    have hn : Algebra.norm ℤ (AdjoinRoot.mk (X ^ j - 1) Φ) = L.det := Algebra.norm_eq_matrix_det pb.basis _
    rw [map_mul, Algebra.norm_algebraMap_of_basis pb.basis, hn] at en
    intro h0
    rw [h0, mul_zero] at en
    exact pow_ne_zero _ hR₀ en.symm
  have h_step_hyp_63322 := Matrix.det_eq_sign_charpoly_coeff L
  refine ⟨-aeval Φ L.charpoly.divX, b, L.charpoly.coeff 0, fun h0 => diff_det_eq_of_matrix_lem_6 (by rw [h_step_hyp_63322, h0, mul_zero]), ?_,
    by linear_combination -hb⟩
  have h_step_hyp_1538 : ∀ i k, AbsoluteValue.abs (L i k) ≤ (((c + 1) * c : ℕ) : ℤ) := by
    intro i k
    change |Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ) i k| ≤ _
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    dsimp only
    rw [← map_pow, ← map_mul]
    change |((AdjoinRoot.powerBasisAux' hg).repr _ i)| ≤ _
    have hr := AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg (AdjoinRoot.mk (X ^ j - 1) (Φ * X ^ (k : ℕ))) i
    rw [AdjoinRoot.modByMonicHom_mk] at hr
    erw [hr]
    exact coeff_abs_le_lem_54 hj hc _ _
  have hle := Matrix.det_le h_step_hyp_1538
  have hcard : Fintype.card (Fin pb.dim) = j := by rw [Fintype.card_fin, hdim]
  rw [h_step_hyp_63322, hcard, AbsoluteValue.abs_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul] at hle
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast at hle ⊢
  rwa [nsmul_eq_mul] at hle

section Conjugate
variable {W : Type} [AddCommGroup W] {e e' f : Module.End ℤ W}

theorem abs_eq_lem_8 (h₁ : e' * e = 1) (h₂ : e * e' = 1) (n : ℕ) : (e' * f * e) ^ n = e' * f ^ n * e := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h₁]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc e e', h₂, one_mul]

theorem matrix_linear_eq_of_matrix_lem_16 (h₁ : e' * e = 1) (h₂ : e * e' = 1) (p : ℤ[X]) :
    aeval (e' * f * e) p = e' * aeval f p * e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, abs_eq_lem_8 h₁ h₂]
    simp only [← mul_assoc]
    rw [Algebra.commutes a e']

end Conjugate

theorem nat_deg_eq_lem_186 {c : ℕ} {Φ : ℤ[X]} (hΦ : CoeffStruct26 c Φ) : CoeffStruct26 (2 * c + 1) (Φ * (X - C 1)) := by
  refine ⟨natDegree_mul_le.trans (by have := natDegree_X_sub_C_le (1 : ℤ); have := hΦ.1; omega), fun i => ?_⟩
  rw [mul_sub, mul_comm Φ, coeff_sub, mul_comm, C_1, mul_one]
  rcases i with _ | i
  · rw [coeff_mul_X_zero, zero_sub, Int.natAbs_neg]; have := hΦ.2 0; omega
  · rw [coeff_mul_X]
    have := Int.natAbs_sub_le (Φ.coeff i) (Φ.coeff (i + 1))
    have := hΦ.2 i; have := hΦ.2 (i + 1); omega

end LinearRecurrenceConjugateNs

open LinearRecurrenceConjugateNs in
theorem linear_recurrence_eq_lem_428 : LinearRecurrenceConjugateNs := by
  intro G G' matrix_eq_zero_lem_168 zmodDef_324 h_step_hyp_6494 S g θ hab Ω _ _ _ _ _ _ P o ξ T Ψ F h_diff_hyp_104 hFg
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨V, σ, Φ, hV, h_step_hyp_23360, h_le_hyp_18, h_le_hyp_2960, hΦ, hΦs, hrel⟩ := zmodDef_324 S g θ hab Ω P o ξ T Ψ F h_diff_hyp_104 hFg
  have h_step_hyp_24042 : ∀ {i x : ℕ}, i ≤ 99 → x ≤ G^[i] g → x ≤ G' g := fun hi hx =>
    hx.trans ((hG.core_arithmetic_le_lem_2330 hi le_rfl).trans ((hG.core_arithmetic_le_lem_3712 (n := 99)
      (by have := hG.artin_galois_le_lem_3310 99 g; omega)).trans (by simpa using matrix_eq_zero_lem_168.2 g)))
  set c := G g
  have hc1 : c ≤ G^[1] g := le_rfl
  have norm_le_lem_26 : c ≤ G^[2] g := hG.up hc1 (by norm_num)
  have hg1 : g ≤ 2 * c + 1 := by have := hG.core_arithmetic_le_lem_36 g; omega
  have hc3 : 2 * c + 1 ≤ G^[3] g := by
    have h3 : 3 * c ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (x := 3) (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)) norm_le_lem_26
    have := hG.core_arithmetic_le_lem_36 g
    omega
  set j := (G (2 * c + 1)).factorial
  have h_le_hyp_6074 : j ≤ G^[5] g := hG.core_arithmetic_le_lem_62 (hG.abelian_heights_le_lem_2 hc3)
  have h1 : 1 ≤ G^[1] g := by have := hG.core_arithmetic_le_lem_36 g; change 1 ≤ G g; omega
  have hB : (c + 1) * c ≤ G^[5] g := hG.up (hG.tensor_liouville_le_lem_8 (hG.log_le_lem_14 hc1 h1) norm_le_lem_26) (by norm_num)
  · have hR := hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_62 h_le_hyp_6074) (hG.up (hG.artin_galois_le_of_nat_deg_lem hB h_le_hyp_6074) (by norm_num))
    have h_step_hyp_7622 : Φ ≠ 0 := by
      rintro rfl
      obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
      have h1 := congrArg (Polynomial.eval 1) h
      have h2 : (0 : ℤ) = R := by simpa using h1
      exact hR h2.symm
    obtain ⟨a, b, R, h_step_hyp_14068, h_step_hyp_35234, hab'⟩ := linear_recurrence_exists_lem_32 hΦ hΦs (Nat.factorial_ne_zero (G (2 * c + 1)))
    refine ⟨V, R.natAbs, hV.mono (h_step_hyp_24042 (i := 1) (by norm_num) hc1), h_step_hyp_23360, Int.natAbs_ne_zero.2 h_step_hyp_14068,
      h_step_hyp_24042 (i := 7) (by norm_num) (h_step_hyp_35234.trans hR), ?_⟩
    intro x w n hx hgen hn hfix τ h_mem_hyp_1220 h_step_hyp_39522
    have hstab : ∀ ρ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, ρ t = t) → ∀ h ∈ Ψ.H, S.arithmeticAction ρ h ∈ Ψ.H :=
      fun ρ hρ h hh => ((Ψ.artin_galois_prop_of_submodule_lem_10 ρ fun t ht => hρ t (h_step_hyp_23360 ht)) h).2.1 hh
    have h_sum_hyp_324 : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        Polynomial.aeval (S.arithmeticAction σ) Φ (S.arithmeticAction ρ x - x) ∈ Ψ.H := fun ρ h_step_hyp_29670 h_step_hyp_56232 =>
      hrel x w n hx (hgen.mono (h_step_hyp_24042 (i := 1) (by norm_num) hc1)) hn hfix ρ h_step_hyp_29670 h_step_hyp_56232
    have hper : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        (S.arithmeticAction σ ^ j) (S.arithmeticAction ρ x) - S.arithmeticAction ρ x ∈ Ψ.H := by
      intro ρ h_step_hyp_29670 h_step_hyp_56232
      have h_mem_hyp_2134 : ∀ t ∈ V, ρ⁻¹ t = t := fun t ht => by
        rw [AlgEquiv.aut_inv]; exact ρ.symm_apply_eq.2 (h_step_hyp_56232 t ht).symm
      have e₁ : S.arithmeticAction ρ⁻¹ * S.arithmeticAction ρ = 1 := by rw [← S.core_arithmetic_eq_lem_24950, inv_mul_cancel, S.core_arithmetic_eq_lem_248]
      have e₂ : S.arithmeticAction ρ * S.arithmeticAction ρ⁻¹ = 1 := by rw [← S.core_arithmetic_eq_lem_24950, mul_inv_cancel, S.core_arithmetic_eq_lem_248]
      have hE : ∀ z, S.arithmeticAction ρ (S.arithmeticAction ρ⁻¹ z) = z := fun z => by
        rw [← Module.End.mul_apply, e₂, Module.End.one_apply]
      have hconj : S.arithmeticAction (ρ⁻¹ * σ * ρ) = S.arithmeticAction ρ⁻¹ * S.arithmeticAction σ * S.arithmeticAction ρ := by rw [S.core_arithmetic_eq_lem_24950, S.core_arithmetic_eq_lem_24950]
      have hx₁ : Polynomial.aeval (S.arithmeticAction (ρ⁻¹ * σ * ρ)) (Φ * (X - C 1)) x ∈ Ψ.H := by
        rw [hconj, matrix_linear_eq_of_matrix_lem_16 e₁ e₂, Module.End.mul_apply, Module.End.mul_apply, map_mul, Module.End.mul_apply]
        refine hstab _ h_mem_hyp_2134 _ ?_
        have hd : Polynomial.aeval (S.arithmeticAction σ) (X - C 1 : ℤ[X]) (S.arithmeticAction ρ x) = (S.arithmeticAction (σ * ρ) x - x) - (S.arithmeticAction ρ x - x) := by
          rw [S.core_arithmetic_eq_lem_24950]; simp
        rw [hd, map_sub]
        exact Ψ.H.sub_mem (h_sum_hyp_324 _ (F.fixingSubgroup.mul_mem h_le_hyp_18 h_step_hyp_29670) fun t ht => by
          rw [AlgEquiv.mul_apply, h_step_hyp_56232 t ht, h_le_hyp_2960 t ht]) (h_sum_hyp_324 ρ h_step_hyp_29670 h_step_hyp_56232)
      have hd := h_step_hyp_6494 S (2 * c + 1) θ (hab.1.mono hg1) Ω P o ξ T (Ψ.mono hg1) (ρ⁻¹ * σ * ρ) (Φ * (X - C 1)) x w
        (fun t ht => by
          have ht' := h_step_hyp_23360 ht
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h_step_hyp_56232 t ht', h_le_hyp_2960 t ht', h_mem_hyp_2134 t ht'])
        (mul_ne_zero h_step_hyp_7622 (X_sub_C_ne_zero 1)) (nat_deg_eq_lem_186 hΦs) hx
        (hgen.mono (h_step_hyp_24042 (i := 4) (by norm_num) (hG.abelian_heights_le_lem_2 hc3))) hx₁
      change (S.arithmeticAction (ρ⁻¹ * σ * ρ) ^ j) x - x ∈ Ψ.H at hd
      rw [hconj, abs_eq_lem_8 e₁ e₂] at hd
      have := hstab ρ h_step_hyp_56232 _ hd
      rwa [map_sub, Module.End.mul_apply, Module.End.mul_apply, hE] at this
    have h₁ := hper τ h_mem_hyp_1220 h_step_hyp_39522
    have h₀ := hper 1 (one_mem _) fun t _ => rfl
    rw [S.core_arithmetic_eq_lem_248, Module.End.one_apply] at h₀
    have h₂ : (S.arithmeticAction σ ^ j) (S.arithmeticAction τ x - x) - (S.arithmeticAction τ x - x) ∈ Ψ.H := by
      rw [map_sub]
      convert Ψ.H.sub_mem h₁ h₀ using 1
      abel
    have h_le_hyp_2508 := ArtinGaloisEndomorphismNs.artin_galois_mem_of_poly_lem_2 Ψ.H (hstab σ h_le_hyp_2960) hab' (h_sum_hyp_324 τ h_mem_hyp_1220 h_step_hyp_39522) h₂
    have log_height_abs_le_lem : ((R.natAbs : ℤ)) • (S.arithmeticAction τ x - x) ∈ Ψ.H := by
      rcases Int.natAbs_eq R with h | h
      · rwa [← h]
      · rw [show (R.natAbs : ℤ) = -R by omega, neg_zsmul]
        exact Ψ.H.neg_mem h_le_hyp_2508
    rwa [natCast_zsmul] at log_height_abs_le_lem

end Corollaries.LogCotangent
