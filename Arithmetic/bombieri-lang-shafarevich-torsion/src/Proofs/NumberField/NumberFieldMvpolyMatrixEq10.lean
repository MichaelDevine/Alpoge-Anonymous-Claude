import Proofs.MvPolynomial.MvpolyMatrixLinearMap4
import Proofs.Derivation.DerivationMvpolyMatrix36
import Proofs.MvPolynomial.MvpolyMatrixDetIff

namespace AuxNs4304

open AuxNs2092.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open AuxNs2092.K.aux_sym_6445 in
private theorem eq_of_complex_lem_319 {N : ℕ} (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : aux_sym_1156 M Ω = κ • aux_sym_1156 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_296 N Ω (aux_decl_185 M l) = κ • aux_sym_296 N Ω' (aux_decl_185 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : AuxNs2092.K.aux_sym_317 M W 0 = aux_sym_1156 M W :=
    funext fun b => by simp [AuxNs2092.K.aux_sym_317, aux_sym_79, sym, aux_eq_lem_5043, aux_sym_1156]
  have key := (h.aux_lem_211 h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, aux_sym_283 b = (M : ℝ)⁻¹ • aux_sym_5846 u := ⟨(j : ℤ) • up b, by
    rw [aux_sym_10726, aux_eq_lem_10001, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : aux_decl_185 M l + aux_sym_283 b = (M : ℝ)⁻¹ • aux_sym_5846 (l + u) := by rw [aux_decl_185, hu, ← smul_add, ← aux_lem_8507]
  rw [Pi.smul_apply, aux_eq_lem_13289 h, aux_eq_lem_13289 h', aux_sym_79, aux_sym_79, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem aux_ne_zero_lem_225 {N n : ℕ} (h : aux_sym_4990 Ω) (hN : Even N) (M₀ : M ≠ 0) (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (aux_sym_6119 (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (aux_sym_296 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (aux_sym_296 N Ω (aux_decl_185 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := aux_lem_4284 g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem eval_eq_zero_of_mvpoly_complex_lem_4 (h : aux_sym_4990 Ω) {n : ℕ} {Q : MvPolynomial (aux_sym_6119 (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (aux_sym_296 2 Ω a) Q = 0) (w : Fin g → ℂ) : eval (aux_sym_7047 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := complex_ne_zero_lem_67 h a
  simpa [hc, eval_eq_lem_43 hQ, c₀] using k ((2 : ℝ) • a)

theorem linear_map_complex_iff_of_number_field_lem_2 {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (M₀ : M ≠ 0) (hM : auxDef_8533 g ∣ M)
    (h : aux_sym_4990 Ω') {κ : ℂ} (k : aux_sym_1156 M z.Ω = κ • aux_sym_1156 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ auxDef_170 Ω' ↔ v ∈ auxDef_170 z.Ω) ∧
      ∀ w, ∃ a : ℂ, aux_sym_7047 2 z.Ω w = a • aux_sym_7047 2 Ω' (T w) := by
  have h_step_54887 := z.aux_sym_5808
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * auxDef_10764 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have aux_sym_1626 := eq_of_complex_lem_319 h_step_54887 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have aux_sym_6518 : κ ≠ 0 := fun q => aux_ne_zero_lem_1156 h_step_54887 even_two two_ne_zero _ (by rw [aux_sym_1626 0, q, zero_smul])
  have aux_sym_8482 (l) : ∃ a, (2 : ℝ) • a = aux_decl_185 M l ∧ ∃ c : ℂ, aux_sym_7047 2 z.Ω (aux_sym_5201 z.Ω a) = c • aux_sym_7047 2 Ω' (aux_sym_5201 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := complex_ne_zero_lem_67 h_step_54887 ((2 : ℝ)⁻¹ • aux_decl_185 M l)
    obtain ⟨c', -, hc'⟩ := complex_ne_zero_lem_67 h ((2 : ℝ)⁻¹ • aux_decl_185 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by simp [q, aux_decl_185, aux_sym_6445.aux_eq_zero_lem_1117]⟩
    rw [mul_smul, mul_smul, ← hc', ← aux_sym_1626, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ := aux_lem_12973 aux_lem_20555 aux_lem_23505 aux_lem_4284 g 2 M L z even_two
    (aux_lem_5712 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : aux_sym_6119 (Fin g) 2) : MvPolynomial (aux_sym_6119 (Fin g) 2) ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := aux_ne_zero_lem_225 (n := d - 1) h_step_54887 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := aux_sym_8482 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := aux_sym_8482 0
  have aux_sym_3679 := (aux_lem_6342 h_step_54887).complex_eventually_eq_of_mvpoly_lem_2 (aux_lem_6342 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, eval_eq_zero_of_mvpoly_complex_lem_4 h_step_54887 (hom b) (hρ b hb).1, eval_eq_zero_of_mvpoly_complex_lem_4 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := AuxNs401.sum_prod_eq_zero_of_complex_lem aux_lem_4284 h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o => o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (aux_decl_185 M l)
          rw [aux_sym_1626, eval_eq_lem_43 (hom b), mul_eq_zero_iff_left (pow_ne_zero _ aux_sym_6518)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := complex_ne_zero_lem_67 h_step_54887 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_eq_lem_43 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (aux_lem_6342 h_step_54887).aux_lem_8023 (aux_lem_6342 h)
    ((aux_lem_6342 h_step_54887).aux_sym_10355 (aux_lem_6342 h) aux_sym_3679) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : aux_sym_5201 W 0 = 0 := by
        funext i
        simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem aux_lem_21714 {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (M₀ : M ≠ 0) (hM : auxDef_8533 g ∣ M)
    (h : aux_sym_4990 Ω') {κ : ℂ} (k : aux_sym_1156 M z.Ω = κ • aux_sym_1156 M Ω') : linearMapComplexDef_27 (auxDef_170 z.Ω) (auxDef_170 Ω') :=
  (linear_map_complex_iff_of_number_field_lem_2 z M₀ hM h k).imp fun _ hT => hT.1

end AuxNs4304
