import Proofs.WittVector.WittDerivationMvpoly4

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs339
open MvPolynomial
open aux_sym_5167.D (aux_decl_983 aux_sym_10939 mvpolyAlgHomDef_11)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {ω : Fin 3 → ℕ}

def AuxNs3917 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ω : Fin 3 → ℕ) (e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map aux_decl_983 f).IsWeightedHomogeneous ω e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous ω (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) f).coeff 0 = mvpolyAlgHomDef_11 K (MvPolynomial.map aux_decl_983 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) f).coeff 1 =
      ∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f) ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map aux_decl_983 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f)

omit [CharP K p] in
theorem aux_lem_2102 (e : ℕ) : AuxNs3917 p K ω e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem of_witt_lem_45 (c : WittVector p K) : AuxNs3917 p K ω 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, mvpolyAlgHomDef_11, rename_C]
    rfl
  · simp [mvpolyAlgHomDef_11, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem aux_lem_33119 (i : Fin 3) : AuxNs3917 p K ω (ω i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [aux_sym_10939, mvpolyAlgHomDef_11]
  · fin_cases i <;> simp [aux_sym_10939, mvpolyAlgHomDef_11, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

theorem AuxNs3917.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : AuxNs3917 p K ω e g)
    (hh : AuxNs3917 p K ω e h) : AuxNs3917 p K ω e (g + h) := by
  obtain ⟨hg0, C1, aux_sym_9197, hg1, hg2, hg3⟩ := hg
  obtain ⟨aux_sym_8602, aux_sym_2246, aux_sym_2752, h_step_23650, h_step_269, h_step_18574⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add aux_sym_8602,
    C1 + aux_sym_2246 + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map aux_decl_983 g, MvPolynomial.map aux_decl_983 h]
      (D.wittMvpolyAevalDef p), ?_, ?_, ?_, ?_⟩
  · exact (aux_sym_9197.add aux_sym_2752).add (D.eval_of_mvpoly_lem_3 (D.aux_lem_10737 p) hg0 aux_sym_8602)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h_step_23650, map_add, map_add]
  · rw [eval₂_add, D.coeff_eq_of_witt_lem_5, hg1, h_step_23650, hg2, h_step_269, map_add (MvPolynomial.map aux_decl_983), ← D.eval_of_mvpoly_lem_19]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map aux_decl_983), map_add, map_add, hg3, h_step_18574, D.mvpoly_eval_lem_16,
      D.mvpoly_eq_lem_159, D.mvpoly_eq_lem_13]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_pow_char]
    ring

theorem AuxNs3917.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : AuxNs3917 p K ω e₁ g)
    (hh : AuxNs3917 p K ω e₂ h) : AuxNs3917 p K ω (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, aux_sym_9197, hg1, hg2, hg3⟩ := hg
  obtain ⟨aux_sym_8602, aux_sym_2246, aux_sym_2752, h_step_23650, h_step_269, h_step_18574⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul aux_sym_8602,
    MvPolynomial.map aux_decl_983 g ^ p * aux_sym_2246 + MvPolynomial.map aux_decl_983 h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have aux_sym_5336 := (hg0.pow p).mul aux_sym_2752
    have aux_sym_5555 := (aux_sym_8602.pow p).mul aux_sym_9197
    have aux_sym_3055 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have aux_sym_2416 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [aux_sym_3055] at aux_sym_5336
    rw [aux_sym_2416] at aux_sym_5555
    exact aux_sym_5336.add aux_sym_5555
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h_step_23650, map_mul, map_mul]
  · rw [eval₂_mul, D.coeff_lem_2, hg1, h_step_23650, hg2, h_step_269]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map aux_decl_983)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, h_step_18574, mul_zero, add_zero]
    rw [add_pow_char]
    have aux_sym_5406 : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [aux_sym_5406]
    ring

theorem AuxNs3917.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : AuxNs3917 p K ω e g) (n : ℕ) :
    AuxNs3917 p K ω (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using of_witt_lem_45 (p := p) (K := K) (ω := ω) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem finsupp_of_witt_lem_2 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    AuxNs3917 p K ω (Finsupp.weight ω m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight ω m = 0 + (m 0 * ω 0 + m 1 * ω 1 + m 2 * ω 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (of_witt_lem_45 c).mul ((((aux_lem_33119 0).pow _).mul ((aux_lem_33119 1).pow _)).mul ((aux_lem_33119 2).pow _))

theorem of_witt_mvpoly_lem_7 {e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous ω e) : AuxNs3917 p K ω e f := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (AuxNs3917 p K ω e) (fun _ _ h1 h2 => h1.add h2) (aux_lem_2102 e) ?_
  intro m hm
  have hm' := finsupp_of_witt_lem_2 (ω := ω) m (f.coeff m)
  rwa [hf (mem_support_iff.mp hm)] at hm'

end aux_sym_5167.AuxNs4750.AuxNs339
