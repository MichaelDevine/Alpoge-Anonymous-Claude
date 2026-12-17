import Proofs.MvPolynomial.MvpolyPolyMatrix247
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs15
import Proofs.MvPolynomial.MvpolyComplexFilterLe
import Proofs.Polynomial.PolyMatrixDet68

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5566
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_5566 AuxNs924 MvPolynomial
open aux_sym_7836 (AuxNs4060)
variable {n l R : ℕ} {H : AuxNs4060 n l} (σ : Std H) (s : Sc R H.L)
include σ
theorem card_le_lem_175 : (σ.aux_lem_12791 (Λ := ⊤)).toFinset.card ≤ n ^ n := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => Finset.univ.image H.wt) (fun ω b => ω (H.wt b))
    (fun ω u => by simpa using fun b => (σ.aux_mem_lem_99 (σ.aux_lem_12791.mem_toFinset.1 u)).1 _ ⟨b, rfl⟩) fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b).trans ?_
  simpa using Nat.pow_le_pow_left ((Finset.card_image_le (f := H.wt)).trans_eq (Finset.card_fin n)) n
include s
theorem aux_le_lem_6607 {y : aux_sym_3583 n ℂ} {t ρ} (h : aux_sym_96 H y t) (r : ∀ i, ‖y i‖ = ρ) (a) : ‖aux_decl_179 (H.wt a) t‖ ≤ R ^ 3 * ρ := by
  have γ := (aux_sym_6390.aux_sym_8820.aux_sym_5889 σ).1.toAuxStruct77
  obtain ⟨g, g1, p, -, p2, aux_sym_838⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.aux_lem_3476 g1
  have h1 := aux_sym_3170 p2
  rw [aux_sym_6328, aux_sym_838] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L ℂ y))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.aux_le_lem_5300 g1).1 y) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (aux_mem_lem_1163 h1 i a a (by simp [aux_sym_10112])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  obtain ⟨k, e⟩ := eigenvalue_mem_ball (A := ad H.L ℂ y) (μ := aux_decl_179 (H.wt a) t) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
    rw [charpoly_toLin', Polynomial.IsRoot, Polynomial.eval_eq_sum_range]; exact h2))
  have aux_sym_6612 : 0 ≤ ρ := r a ▸ norm_nonneg _
  have nR : (n : ℝ) ≤ R := Nat.cast_le.2 s.1
  have aux_sym_10448 : ∀ (f : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ i, f i ≤ B) → ∑ i, f i ≤ R * B := fun f B b c =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => c i).trans (by simpa using mul_le_mul_of_nonneg_right nR b)
  refine (norm_le_of_mem_closedBall e).trans ((Finset.add_sum_erase _ (‖ad H.L ℂ y k ·‖) (Finset.mem_univ k)).le.trans
    ((aux_sym_10448 _ (R * (ρ * R)) (by positivity) fun j => ?_).trans_eq (by ring)))
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (aux_sym_10448 _ _ (by positivity) fun i => ?_)
  rw [Matrix.smul_apply, norm_smul, r, map_apply, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.2 i k j) aux_sym_6612
theorem mvpoly_coeff_le_of_complex_lem (b : aux_sym_6058 R) {Ψ : MvPolynomial (Option (Fin l)) (MvPolynomial (Fin n) ℤ)} (ex : ∀ y : aux_sym_3583 n ℂ, ∃ t, aux_sym_96 H y t)
    (key : ∀ (y : aux_sym_3583 n ℂ) t, aux_sym_96 H y t → MvPolynomial.map (eval₂Hom (Int.castRingHom ℂ) y) Ψ = aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset t) :
    ∀ Q ∈ Ψ.coeffs, Q.totalDegree ≤ aux_sym_4191 R 3 ∧ ∀ m, |Q.coeff m| ≤ aux_sym_4191 R 3 := fun Q u => by
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
  have h := aux_le_lem_8616 b
  have c := ((card_le_lem_175 σ).trans (aux_lem_19178 b s).2.2.2.2.1).trans (aux_le_lem_616 h)
  have w := fun ω (u : ω ∈ (σ.aux_lem_12791 (Λ := ⊤)).toFinset) k => (σ.aux_mem_lem_99 (σ.aux_lem_12791.mem_toFinset.1 u)).1 _ (σ.base.1 k)
  generalize (σ.aux_lem_12791 (Λ := ⊤)).toFinset = S at *
  have aux_sym_6736 : (99 : ℝ) ≤ R := by exact_mod_cast h
  have lR : (l : ℝ) ≤ R := Nat.cast_le.2 ((aux_le_lem_36 σ).trans s.1)
  obtain ⟨p, q⟩ := aux_sym_6938 (Q := MvPolynomial.map (Int.castRingHom ℂ) (Ψ.coeff m)) (C := (R ^ 5) ^ S.card) (d := S.card) fun ρ r y e => by
    obtain ⟨t, f⟩ := ex y
    rw [eval_map, ← coe_eval₂Hom, ← coeff_map, key y t f, ← mul_pow]
    by_cases z : m ∈ (aux_sym_3475 S t).support
    swap
    · rw [notMem_support_iff.1 z, norm_zero]; positivity
    refine le_trans (by simp) (coeff_le_lem_34 zero_le_one (fun x a => ?_) z)
    rw [aux_sym_3475, map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω u => ?_
    rw [map_sub, map_sum, eval_X]
    refine (norm_sub_le _ _).trans ((add_le_add (a _).le ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (R ^ 3 * ρ) fun k _ => ?_))).trans ?_)
    · obtain ⟨i, v⟩ := w ω u k
      simpa [a, ← v] using aux_le_lem_6607 σ s f e i
    have : (1 : ℝ) ≤ R ^ 3 * ρ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) r
    rw [Finset.card_fin, nsmul_eq_mul, show (R : ℝ) ^ 5 * ρ = R * R * (R ^ 3 * ρ) by ring]
    nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ R * R by nlinarith) (zero_le_one.trans this)]
  rw [totalDegree, support_map_of_injective _ Int.cast_injective] at p
  rw [support_map_of_injective _ Int.cast_injective] at q
  refine ⟨p.trans (c.trans (aux_lem_25700 (by omega) R)), fun k => (em (k ∈ (Ψ.coeff m).support)).elim (fun z => ?_) fun z => by simp [notMem_support_iff.1 z]⟩
  have := q k z
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
  exact le_trans (b := (((R ^ 5) ^ S.card : ℕ) : ℤ)) (by exact_mod_cast this) (Nat.cast_le.2 ((aux_sym_32 (((aux_sym_32 (a := R) (b := 5) le_self_add (by omega)).trans (aux_sym_2354 1)).trans
    le_self_add) (c.trans le_self_add)).trans (aux_eq_lem_5832 2).le))
theorem aux_decl_913 (h : 99 ≤ R) : ∃ S : Finset (aux_sym_5046 n ℚ), (∀ δ ∈ S, ∀ i j, aux_sym_1701 (aux_sym_4191 R 6) (δ i j)) ∧
    ∀ g, Lie.AuxNs120 H.L g → ∃ δ ∈ S, ∃ k ∈ G H ⊤ ⊤, g = k * AuxNs6498.aux_decl_38 δ := by
  classical
  choose D δ a1 a2 a3 using den σ s s h
  have r : 2 ≤ aux_sym_4191 R 2 := le_trans (by omega) (aux_sym_2349 2 R)
  have k : ∀ {z}, aux_sym_7419 R (R ^ 5) z → aux_sym_1701 (aux_sym_4191 R 2) (z : ℚ) := fun a =>
    aux_lem_17504 (by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 (le_trans a (aux_le_lem_616 h (k := 5)))) (one_le_two.trans r)
  refine ⟨Finset.univ.image fun r => of fun i j => (D r : ℚ)⁻¹ * δ r i j, fun _ u i j => ?_, fun g u => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 u
    exact aux_eq_lem_6144 4 2 ▸ aux_lem_24486 (K.AuxNs6209.aux_lem_4805 (k (a1 t))) (k (a2 t i j)) r
  obtain ⟨γ, γ', μ⟩ := aux_lem_24504 σ s h le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', e⟩ := u.1.exists_right_inv
  obtain ⟨w, d, t, t', q, m⟩ := γ.aux_decl_795 γ' μ (L.aux_sym_10576.aux_decl_130 u.2 e) (mul_eq_one_comm.1 e)
  choose r hr using d.1
  obtain ⟨c1, c2⟩ := a3 r ℂ t' (aux_lem_27244 σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (aux_lem_17033 σ d.2.2 q) γ' fun a => by
    rw [hr, w.symm_apply_apply])
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_10.aux_lem_3476 γ.toAuxStruct77 m
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r), x, x1, ?_⟩
  rw [show AuxNs6498.aux_decl_38 (of fun i j => (D r : ℚ)⁻¹ * δ r i j) = t' from Matrix.ext fun i j => by
    simp [AuxNs6498.aux_decl_38, show (δ r i j : ℂ) = D r * t' i j from congrFun₂ c2 i j, c1], ← mul_one (x * t'), ← mul_eq_one_comm.1 e, ← mul_assoc,
    mul_assoc x, mul_eq_one_comm.1 aux_sym_9368, one_mul]

end aux_sym_4729.aux_sym_5566
