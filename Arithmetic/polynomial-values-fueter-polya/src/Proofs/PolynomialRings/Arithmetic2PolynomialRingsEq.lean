module
public import Proofs.WittSubspace.Arithmetic2PolyFinrankStruct

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

namespace PolynomialRingsNs290

theorem polynomial_rings_eq_zero_lem_516 : artinGaloisDef 0 = 0 := by simp [artinGaloisDef]

theorem log_abs_le_lem_66 (x y : ℤ) : artinGaloisDef (x * y) ≤ artinGaloisDef x + artinGaloisDef y := by
  unfold artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem log_abs_le_lem_106 {x y : ℤ} (h : |x| ≤ |y|) : artinGaloisDef x ≤ artinGaloisDef y := by
  unfold artinGaloisDef
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem abs_le_lem_1210 (x : ℤ) : artinGaloisDef |x| = artinGaloisDef x := by
  unfold artinGaloisDef
  rw [Int.cast_abs, abs_abs]

theorem abs_le_lem_678 (x : ℤ) (n : ℕ) : artinGaloisDef (x ^ n) ≤ n * artinGaloisDef x := by
  induction n with
  | zero => simp [artinGaloisDef]
  | succ n ih =>
    rw [pow_succ]
    have := log_abs_le_lem_66 (x ^ n) x
    push_cast
    linarith

theorem polynomial_rings_le_lem_260 (b : Prop) [Decidable b] (r : ℤ) : artinGaloisDef ((if b then 1 else -1) * r) = artinGaloisDef r := by
  split_ifs
  · rw [one_mul]
  · unfold artinGaloisDef
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem polynomial_rings_le_lem_350 (k : ℕ) : 1 ≤ primitiveElementConstant k := Nat.succ_le_of_lt (by unfold primitiveElementConstant; positivity)

theorem polynomial_rings_le_lem_718 {d k : ℕ} (h : d ≤ k) : primitiveElementConstant d ≤ primitiveElementConstant k := by
  unfold primitiveElementConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem polynomial_rings_le_lem_1316 {d k : ℕ} (h : d ≤ k) : normFormConstant d ≤ normFormConstant k := by
  unfold normFormConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem polynomial_rings_le_lem_1642 {d k : ℕ} (h : d ≤ k) : cRel d k ≤ cRel k k := by
  unfold cRel
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem polynomial_rings_le_lem_218 (k : ℕ) : 32 * (k + 1) ^ 2 * primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  exact Nat.mul_le_mul_left _ (by omega)

theorem polynomial_rings_le_lem_656 (k : ℕ) : cRel k k + primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc cRel k k + primitiveElementConstant k ≤ 1 * (cRel k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul_right _ h1

theorem polynomial_rings_le_lem_1354 (k : ℕ) : normFormConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc normFormConstant k ≤ 1 * (cRel k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)    := Nat.mul_le_mul_right _ h1

theorem polynomial_rings_le_lem_1132 {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * primitiveElementConstant d ≤ blockSize k ∧ cRel d k + 1 ≤ blockSize k ∧ normFormConstant d ≤ blockSize k ∧ 20 * d * primitiveElementConstant d ≤ blockSize k ∧
      2 * k + 2 ≤ blockSize k ∧ primitiveElementConstant d ≤ blockSize k := by
  have b := polynomial_rings_le_lem_218 k
  have c1 := polynomial_rings_le_lem_718 hdk
  have t1 := polynomial_rings_le_lem_350 k
  have IsCoreArithmeticLePred110 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * primitiveElementConstant d ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (polynomial_rings_le_lem_1316 hdk).trans (polynomial_rings_le_lem_1354 k), ?_, ?_, ?_⟩
  · have := polynomial_rings_le_lem_1642 (k := k) hdk
    have := polynomial_rings_le_lem_656 k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans IsCoreArithmeticLePred110))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k := Nat.mul_le_mul_left _ t1
    have matrix_linear_eq_lem_9940 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : primitiveElementConstant d ≤ 20 * k ^ 2 * primitiveElementConstant d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem matrix_linear_eq_of_mvpoly_poly_lem_434 {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem convex_measure_eq_of_mvpoly_poly_lem_8 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1354 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (IsMvpolyPolySuppLePred16 Δ e P) = Δ ^ e * eval x P := by
  unfold IsMvpolyPolySuppLePred16
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel IsPolyCoeffNatDegLePred6]
  rw [this]
  ring

theorem finrank_eq_lem_34 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end PolynomialRingsNs290

open PolynomialRingsNs290 in
theorem polynomial_rings_le_lem_1104 : MvpolyPolyCardStruct54 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk core_arithmetic_le_lem_1142 hnk _ h_nat_deg_le_hyp_108 h_step_hyp_4680 h_step_hyp_60142 h_step_hyp_51958 h_step_hyp_45288 h_step_hyp_34488 hC hJ₀ matrix_eq_zero_lem_168 hz hρ hst hM h_matrix_hyp_10
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14⟩ := polynomial_rings_le_lem_1132 hdk hk
  have hD : 1 ≤ discrLogAbsDef_16 F := discr_abs_le_lem_20 F
  have hD0 : 0 ≤ discrLogAbsDef_16 F := by linarith only [hD]
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (blockSize k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (witt_subspace_le_lem_776 k)
  have h_eq_hyp_5796 : (((Q + 1) * blockSize k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (blockSize k : ℝ) := by push_cast; ring
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_le_hyp_4372 : (((Q + 1) * blockSize k : ℕ) : ℝ) * discrLogAbsDef_16 F ≤ J := matrix_eq_zero_lem_168
  have h_step_hyp_56438 : (blockSize k : ℝ) * discrLogAbsDef_16 F ≤ J := by
    have : (blockSize k : ℝ) ≤ (((Q + 1) * blockSize k : ℕ) : ℝ) := by
      rw [h_eq_hyp_5796]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [h_ne_zero_hyp_604])
    exact (mul_le_mul_of_nonneg_right this hD0).trans h_le_hyp_4372
  have h_lt_hyp_1466 : 0 < J := by nlinarith only [h_step_hyp_56438, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ blockSize k → (c : ℝ) * discrLogAbsDef_16 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans h_step_hyp_56438
  have hQ : ∀ y : ℝ, y ≤ (blockSize k : ℝ) * discrLogAbsDef_16 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((blockSize k : ℝ) * discrLogAbsDef_16 F) := mul_le_mul_of_nonneg_left hy h_ne_zero_hyp_604
    have h2 : 0 ≤ (blockSize k : ℝ) * discrLogAbsDef_16 F := mul_nonneg (by positivity) hD0
    rw [h_eq_hyp_5796] at h_le_hyp_4372
    linarith only [h1, h2, h_le_hyp_4372]
  generalize h_nat_deg_le_hyp_114 : (((Q + 1) * blockSize k : ℕ) : ℝ) = W at h_eq_hyp_5796 h_le_hyp_4372 h_step_hyp_45288
  have h_step_hyp_58820 : IsWittSubspaceLePred76 k * J = J / (20 * (k : ℝ) ^ 2) := by unfold IsWittSubspaceLePred76; ring
  have h_le_hyp_1220 : IsWittSubspaceLePred76 k ≤ 1 / 20 := by
    unfold IsWittSubspaceLePred76
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h_le_hyp_14672]
  have h_le_hyp_3718 : 0 ≤ IsWittSubspaceLePred76 k := by unfold IsWittSubspaceLePred76; positivity
  have hzC : ∀ q : ι × Fin d, artinGaloisDef (co (z q.1) q.2) ≤ (τ q.1 + IsWittSubspaceLePred76 k) * J ∧ τ q.1 + IsWittSubspaceLePred76 k ≤ 1 / 4 := by
    intro q
    have h1 := hT.prop_fld_682 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (primitiveElementConstant d : ℝ) * discrLogAbsDef_16 F ≤ IsWittSubspaceLePred76 k * J := by
      rw [h_step_hyp_58820, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, h_le_hyp_1220]⟩
  have h_step_hyp_47754 : ∀ q : κ × Fin d, ArtinGaloisNs60 (blockSize k) Q J (ρ' q) := by
    intro q
    refine ⟨(h_step_hyp_51958 q).trans (by omega), fun m => ?_⟩
    have h1 := h_step_hyp_45288 q m
    have h_eq_hyp_5340 : 0 < W := by rw [h_eq_hyp_5796]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg h_lt_hyp_1466.le h_eq_hyp_5340.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J h_eq_hyp_5340.ne'
    have h_coeff_ne_zero_hyp_14 : discrLogAbsDef_16 F ≤ J / W := by rw [le_div_iff₀ h_eq_hyp_5340]; linarith only [h_le_hyp_4372]
    have c2 : (1 : ℝ) + cRel d k ≤ blockSize k := by exact_mod_cast (by omega : 1 + cRel d k ≤ blockSize k)
    have h2 : (cRel d k : ℝ) * discrLogAbsDef_16 F ≤ cRel d k * (J / W) :=
      mul_le_mul_of_nonneg_left h_coeff_ne_zero_hyp_14 (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + cRel d k) * (J / W) ≤ blockSize k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : artinGaloisDef ((ρ' q).coeff m) ≤ blockSize k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * artinGaloisDef ((ρ' q).coeff m) ≤ Q * (blockSize k * (J / W)) := mul_le_mul_of_nonneg_left h4 h_ne_zero_hyp_604
    have h_eq_hyp_3306 : ((Q : ℝ) + 1) * blockSize k * (J / W) = J := by rw [← h_eq_hyp_5796]; exact hxW
    have core_arithmetic_eq_lem_23628 : 0 ≤ (blockSize k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, h_eq_hyp_3306, core_arithmetic_eq_lem_23628]
  have witt_subspace_eq_zero_lem_174 : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (h_step_hyp_34488 i)
    rw [convex_measure_eq_of_mvpoly_poly_lem_8] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, polynomial_rings_eq_of_mvpoly_poly_lem_1354 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, matrix_linear_eq_of_mvpoly_poly_lem_434]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [h_step_hyp_60142, ← hT.coord x, map_mul, finrank_eq_lem_34, hT.rank]
  have h_mem_hyp_922 : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (mvpolyPolyMvpolyDef_436 co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold mvpolyPolyMvpolyDef_436
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have h_lt_hyp_1386 : ∀ j < s, (∀ _f : Unit, ArtinGaloisNs60 (blockSize k) Q J (mvpolyPolyMvpolyDef_436 co Nf z u j) ∧ g j ≤ blockSize k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (mvpolyPolyMvpolyDef_436 co Nf z u j) ∧
        artinGaloisDef (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvpolyPolyMvpolyDef_436 co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvpolyPolyMvpolyDef_436 co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvpolyPolyMvpolyDef_436 co Nf z u j))) ∧
      0 ≤ γ j + IsWittSubspaceLePred76 k * k ∧
      γ j + IsWittSubspaceLePred76 k * k + 1 / (blockSize k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (artinGaloisDef (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvpolyPolyMvpolyDef_436 co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, h_le_hyp_5224, h_le_hyp_8336, val_fld_2332⟩ := hst j hj
    have val_fld_4070 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, polynomial_rings_eq_zero_lem_516, zero_div, mul_zero] at val_fld_2332
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [val_fld_2332, h_le_hyp_8336, this]
    have abs_sum_le_lem_246 : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) val_fld_4070
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : artinGaloisDef (Algebra.norm ℤ (z (u j))) ≤ artinGaloisDef (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply log_abs_le_lem_106
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have mvpoly_poly_ideal_exists_lem_42 : artinGaloisDef (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := log_abs_le_lem_66 (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := abs_le_lem_678 Δ d
      have matrix_linear_eq_lem_9940 : (d : ℝ) * artinGaloisDef Δ ≤ d * (primitiveElementConstant d * discrLogAbsDef_16 F) :=
        mul_le_mul_of_nonneg_left hT.prop_fld_2086 (Nat.cast_nonneg _)
      have matrix_linear_eq_lem_662 := hA _ linear_recurrence_eq_lem_836
      push_cast at matrix_linear_eq_lem_662
      linarith only [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h_le_hyp_5224]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg h_le_hyp_8336 (mul_nonneg h_le_hyp_3718 (Nat.cast_nonneg _)), ?_⟩
    · unfold mvpolyPolyMvpolyDef_436
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold mvpolyPolyMvpolyDef_436
      rw [coeff_C_mul, polynomial_rings_le_lem_260]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : artinGaloisDef ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ normFormConstant d * discrLogAbsDef_16 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_step_hyp_4680 b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), polynomial_rings_eq_zero_lem_516]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (normFormConstant d : ℝ) ≤ blockSize k := by exact_mod_cast linear_recurrence_eq_lem_228
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [h_mem_hyp_922]
      exact abs_pos.mpr abs_sum_le_lem_246
    · rw [h_mem_hyp_922, abs_le_lem_1210]
      exact mvpoly_poly_ideal_exists_lem_42
    · rw [Fintype.sum_unique, h_mem_hyp_922, abs_le_lem_1210]
      have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := by positivity
      have e1 : IsWittSubspaceLePred76 k * k = 1 / 20 * (1 / k) := by
        unfold IsWittSubspaceLePred76
        field_simp
      have h_le_hyp_2840 : (2 * k : ℝ) ≤ blockSize k := by exact_mod_cast (by omega : 2 * k ≤ blockSize k)
      have e2 : 1 / (blockSize k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) h_le_hyp_2840
      have matrix_linear_eq_lem_9940 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (artinGaloisDef (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right polynomial_rings_le_of_mvpoly_poly_lem_152 h_lt_hyp_1466.le) (Nat.cast_nonneg _)
      have schemes_curves_mem_lem_272 : (0 : ℝ) < 1 / k := by positivity
      linarith only [val_fld_2332, e1, e2, matrix_linear_eq_lem_9940, hmono, schemes_curves_mem_lem_272]
  have h_le_hyp_88 : artinGaloisDef (M * Δ) ≤ (blockSize k : ℝ) * J := by
    have e1 := log_abs_le_lem_66 M Δ
    have e2 := hT.prop_fld_2086
    have matrix_linear_eq_lem_9940 := hA _ linear_recurrence_iff_lem_14
    have matrix_linear_eq_lem_662 : ((k : ℝ) + 1) * J ≤ blockSize k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ blockSize k)) h_lt_hyp_1466.le
    linarith only [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h_matrix_hyp_10]
  obtain ⟨p, hp, h_not_hyp_164, hpk, core_arithmetic_eq_lem_15176⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => mvpolyPolyMvpolyDef_436 co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + IsWittSubspaceLePred76 k) (fun j => γ j + IsWittSubspaceLePred76 k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨h_step_hyp_47754 q, witt_subspace_eq_zero_lem_174 q⟩) h_lt_hyp_1386 (mul_ne_zero hM hT.ne) h_le_hyp_88
  exact ⟨p, hp, h_not_hyp_164, hpk, fun G hG => core_arithmetic_eq_lem_15176 G hG⟩

end Arithmetic2
