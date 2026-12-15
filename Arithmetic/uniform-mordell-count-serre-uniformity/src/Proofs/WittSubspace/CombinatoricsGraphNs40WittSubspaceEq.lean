module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq

@[expose] public section

noncomputable section
open Matrix Module

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CombinatoricsGraphNs40

theorem witt_subspace_eq_lem_3350 {x : ℚ} {m : ℕ} (h : x.den ∣ m) : ∃ z : ℤ, x * m = z := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩

theorem padic_norm_le_of_prime_lem (p : ℕ) [Fact p.Prime] {x : ℚ} {m : ℕ} (h : x.den ∣ m) :
    padicNorm p (x * m) ≤ 1 := by
  obtain ⟨z, hz⟩ := witt_subspace_eq_lem_3350 h
  rw [hz]
  exact padicNorm.of_int z

theorem padic_norm_le_of_prime_lem_10 (p : ℕ) [Fact p.Prime] {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x * y) ≤ 1 := by
  rw [padicNorm.mul]
  exact (mul_le_mul hx hy (padicNorm.nonneg y) zero_le_one).trans_eq (one_mul 1)

theorem prod_mem_of_matrix_lem_10 {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) {i : ι} (hi : i ∈ s)
    (a b : κ) : (f i a b).den ∣ ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den :=
  ((Finset.dvd_prod_of_mem (fun b => (f i a b).den) (Finset.mem_univ b)).trans
    (Finset.dvd_prod_of_mem (fun a => ∏ b, (f i a b).den) (Finset.mem_univ a))).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ a, ∏ b, (f i a b).den) hi)

theorem prod_ne_zero_of_matrix_lem {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) :
    ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _

def submoduleMatrixPrimeDef {κ : Type} [Fintype κ] (M : Nat.Primes → Matrix κ κ ℚ) (D : ℕ) : Submodule ℤ (κ → ℤ) where
  carrier := {y | ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1}
  add_mem' := by
    intro y z hy hz
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    intro q a
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h : (fun c => (((y + z) c : ℤ) : ℚ) / D) = (fun c => (y c : ℚ) / D) + fun c => (z c : ℚ) / D := by
      funext c
      simp [add_div]
    rw [h, mulVec_add, Pi.add_apply]
    exact padicNorm.nonarchimedean.trans (max_le (hy q a) (hz q a))
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro q a
    simp [mulVec, dotProduct]
  smul_mem' := by
    intro m y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro q a
    have h : (fun c => (((m • y) c : ℤ) : ℚ) / D) = (m : ℚ) • fun c => (y c : ℚ) / D := by
      funext c
      simp [mul_div_assoc]
    rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    exact padic_norm_le_of_prime_lem_10 q (padicNorm.of_int m) (hy q a)

theorem padic_norm_prime_iff_of_matrix_lem {κ : Type} [Fintype κ] {M : Nat.Primes → Matrix κ κ ℚ} {D : ℕ} {y : κ → ℤ} :
    y ∈ submoduleMatrixPrimeDef M D ↔ ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1 :=
  Iff.rfl

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CombinatoricsGraphNs40

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CombinatoricsGraphNs40

theorem prime_eq_lem_2 : PadicNormMatrixDetStruct2 := by
  intro κ _ _ M hfin diff_det_eq_of_matrix_lem_6
  classical
  have hF : ∀ q : Nat.Primes, Fact (q : ℕ).Prime := fun q => ⟨q.2⟩
  have hS : ∀ q, M q ∈ hfin.toFinset := fun q => hfin.mem_toFinset.2 ⟨q, rfl⟩
  obtain ⟨N, hN, val_fld_4070⟩ : ∃ N : ℕ, (∀ q a b, (M q a b).den ∣ N) ∧ N ≠ 0 :=
    ⟨_, fun q a b => prod_mem_of_matrix_lem_10 _ id (hS q) a b, prod_ne_zero_of_matrix_lem _ id⟩
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℕ, (∀ q a b, ((M q)⁻¹ a b).den ∣ D) ∧ D ≠ 0 :=
    ⟨_, fun q a b => prod_mem_of_matrix_lem_10 _ (·⁻¹) (hS q) a b, prod_ne_zero_of_matrix_lem _ (·⁻¹)⟩
  obtain ⟨E, hE, h_step_hyp_4904⟩ : ∃ E : ℕ, (∀ p q a b, ((M p * (M q)⁻¹) a b).den ∣ E) ∧ E ≠ 0 :=
    ⟨_, fun p q a b => prod_mem_of_matrix_lem_10 (i := (M p, M q)) (hfin.toFinset ×ˢ hfin.toFinset)
      (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹) (Finset.mem_product.2 ⟨hS p, hS q⟩) a b,
      prod_ne_zero_of_matrix_lem (hfin.toFinset ×ˢ hfin.toFinset) (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹)⟩
  have h_step_hyp_14018 : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have h_ne_zero_hyp_354 : ∀ y : κ → ℤ, ((D * N : ℕ) : ℤ) • y ∈ submoduleMatrixPrimeDef M D := by
    intro y
    rw [padic_norm_prime_iff_of_matrix_lem]
    intro q a
    have := hF q
    simp only [mulVec, dotProduct]
    refine padicNorm.sum_le' (fun c _ => ?_) zero_le_one
    have h : M q a c * ((((((D * N : ℕ) : ℤ) • y) c : ℤ) : ℚ) / D) = M q a c * N * y c := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [h]
    exact padic_norm_le_of_prime_lem_10 q (padic_norm_le_of_prime_lem q (hN q a c)) (padicNorm.of_int _)
  have hrank : finrank ℤ (submoduleMatrixPrimeDef M D) = Fintype.card κ := by
    refine le_antisymm ((Submodule.finrank_le _).trans (by simp)) ?_
    let f : (κ → ℤ) →ₗ[ℤ] submoduleMatrixPrimeDef M D :=
      LinearMap.codRestrict _ (((D * N : ℕ) : ℤ) • LinearMap.id) fun y => by
        rw [LinearMap.smul_apply, LinearMap.id_apply]
        exact h_ne_zero_hyp_354 y
    have hf : Function.Injective f := by
      intro y z h
      funext c
      simpa [f, hD0, val_fld_4070] using congrFun (congrArg Subtype.val h) c
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let b := (finBasisOfFinrankEq ℤ (submoduleMatrixPrimeDef M D) hrank).reindex (Fintype.equivFin κ).symm
  let B : Matrix κ κ ℚ := Matrix.of fun c j => ((b j : κ → ℤ) c : ℚ) / D
  have h_step_hyp_27416 : ∀ (y : κ → ℤ) (hy : y ∈ submoduleMatrixPrimeDef M D),
      B *ᵥ (fun j => (b.repr ⟨y, hy⟩ j : ℚ)) = fun c => (y c : ℚ) / D := by
    intro y hy
    funext c
    have h := congrArg (fun z : submoduleMatrixPrimeDef M D => ((z : κ → ℤ) c : ℚ)) (b.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul] at h
    rw [← h]
    simp only [B, mulVec, dotProduct, of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : IsUnit B.det := by
    let C : Matrix κ κ ℚ := Matrix.of fun j m => (b.repr ⟨_, h_ne_zero_hyp_354 (Pi.single m 1)⟩ j : ℚ)
    refine isUnit_det_of_right_inverse (B := (N : ℚ)⁻¹ • C) ?_
    ext c m
    have h := congrFun (h_step_hyp_27416 _ (h_ne_zero_hyp_354 (Pi.single m 1))) c
    simp only [mulVec, dotProduct] at h
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_apply]
    simp only [C, of_apply]
    rw [h, one_apply]
    have h_dvd_hyp_224 : (N : ℚ) ≠ 0 := by exact_mod_cast val_fld_4070
    split_ifs with abs_eq_lem_1044
    · subst abs_eq_lem_1044
      simp
      field_simp
    · simp [abs_eq_lem_1044]
  refine ⟨B, hB.ne_zero, fun q a a' => ⟨?_, ?_⟩⟩
  · have h := (b a').2
    rw [padic_norm_prime_iff_of_matrix_lem] at h
    simpa [B, mul_apply, mulVec, dotProduct] using h q a
  · have := hF q
    obtain ⟨z, hz⟩ : ∃ z : κ → ℤ, ∀ c, (M q)⁻¹ c a' * D = z c :=
      ⟨fun c => (witt_subspace_eq_lem_3350 (hD q c a')).choose,
        fun c => (witt_subspace_eq_lem_3350 (hD q c a')).choose_spec⟩
    obtain ⟨s, e, hs0, hsq, h_le_hyp_566⟩ : ∃ s e : ℕ, 0 < s ∧ ¬ (q : ℕ) ∣ s ∧ (q : ℕ) ^ e * s = E :=
      ⟨_, _, Nat.ordCompl_pos _ h_step_hyp_4904, Nat.not_dvd_ordCompl q.2 h_step_hyp_4904, Nat.ordProj_mul_ordCompl_eq_self E q⟩
    have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs0.ne'
    let y : κ → ℤ := fun c => (s : ℤ) * z c
    have hyx : (fun c => (y c : ℚ) / D) = (s : ℚ) • fun c => (M q)⁻¹ c a' := by
      funext c
      simp only [y, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [← hz c]
      field_simp
    have hy : y ∈ submoduleMatrixPrimeDef M D := by
      rw [padic_norm_prime_iff_of_matrix_lem]
      intro p a''
      have := hF p
      rw [hyx, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hcol : (M p *ᵥ fun c => (M q)⁻¹ c a') a'' = (M p * (M q)⁻¹) a'' a' := by
        simp [mulVec, dotProduct, mul_apply]
      rw [hcol]
      by_cases hpq : p = q
      · subst hpq
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (diff_det_eq_of_matrix_lem_6 p)), one_apply]
        split_ifs <;> simp [padicNorm.of_nat]
      · have hP : padicNorm p (((q : ℕ) ^ e : ℕ) : ℚ) = 1 := by
          rw [padicNorm.nat_eq_one_iff]
          intro h
          exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (p.2.dvd_of_dvd_pow h)))
        have polynomial_rings_eq_lem_1442 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
        have h : (s : ℚ) * (M p * (M q)⁻¹) a'' a' = (M p * (M q)⁻¹) a'' a' * E / (((q : ℕ) ^ e : ℕ) : ℚ) := by
          rw [← h_le_hyp_566]
          push_cast
          field_simp
        rw [h, padicNorm.div, hP, div_one]
        exact padic_norm_le_of_prime_lem p (hE p q a'' a')
    have hc := h_step_hyp_27416 y hy
    rw [hyx] at hc
    have hinv : (s : ℚ) • (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') = fun j => (b.repr ⟨y, hy⟩ j : ℚ) := by
      rw [← mulVec_smul, ← hc, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
    have hk : (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a = (b.repr ⟨y, hy⟩ a : ℚ) / s := by
      rw [eq_div_iff hs', mul_comm]
      simpa using congrFun hinv a
    have hentry : (B⁻¹ * (M q)⁻¹) a a' = (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a := by
      simp [mulVec, dotProduct, mul_apply]
    rw [Matrix.mul_inv_rev, hentry, hk, padicNorm.div, (padicNorm.nat_eq_one_iff s).2 hsq, div_one]
    exact padicNorm.of_int _

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
