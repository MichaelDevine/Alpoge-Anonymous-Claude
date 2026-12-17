import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Matrix.MatrixDetSubgroup6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {y : aux_sym_3583 D.n ℝ}

theorem det_norm_eq_lem_7 (k : aux_sym_8323) (h : aux_sym_8690 D l r τ B q) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) {p b : ℕ} (e : (2 * q : ℝ) * b = p) :
    ∃ 𝒥, D.aux_sym_8435 𝒥 ∧ ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 x‖ ^ 2 * aux_decl_156 D x ^ p = ((τ x).map im).det ^ b := by
  obtain ⟨f, f1, f2⟩ := aux_sym_5181 h k (aux_sym_2528 (τ y))
  have aux_sym_5270 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(aux_decl_156 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.aux_sym_9256 (aux_sym_6806 D y) x ^ p,
    aux_sym_10665.P.aux_lem_2751 ((AuxStruct23.aux_sym_5811 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((AuxStruct23.aux_sym_5811 D).pow_mem f1 b)) (aux_sym_4852 _) aux_sym_5270 p, fun x hx => ?_⟩
  obtain ⟨ρ, aux_sym_9724, -, n1, aux_sym_6544⟩ := det_norm_le_lem_2 h hx hy
  have aux_sym_3129 := (aux_sym_178 h hy).2.det_pos
  have aux_sym_6713 := aux_decl_187 hy.1
  have aux_sym_5336 := norm_pos_iff.2 (aux_sym_5270 x hx.1)
  replace aux_sym_6544 := congrArg (· ^ b) aux_sym_6544
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast aux_sym_9724.le, e, Real.rpow_natCast] at n1 aux_sym_6544
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ ^ 2) ^ p * aux_sym_6544 - (‖(τ x - aux_sym_2528 (τ y)).det‖ ^ 2) ^ b * n1
theorem aux_sym_8074 (sp : submoduleRingHomComplexDef_3) {ι : Type} [Fintype ι] [DecidableEq ι] {Q A : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℤ)} (hQ : Q.PosDef)
    (hA : A ^ 3 = -A) (hs : A ∈ Submodule.span ℝ (matrixDef_73 '' U))
    (hU : ∀ u ∈ U, (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixDef_73 u)ᵀ * Q = -(Q * matrixDef_73 u)) : aux_sym_10343 aux_decl_411.toSubring (I • aux_sym_267 A) := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixDef_73 '' U)
  choose V v1 v2 using f1
  obtain ⟨T, hT⟩ := (Set.finite_range fun p : _ × ι × ι => |(V p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ((aux_lem_7917 sp _).choose_spec ι Q A (Set.range V) 1 1 (max T 2) le_rfl (le_max_right _ _) (mul_one _) hQ hA (by
    rwa [← Set.range_comp, show matrixDef_73 ∘ V = f from funext v2, f2]) ?_).1
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i j => by rw [one_mul, mul_one]; exact le_max_of_le_left (hT ⟨(k, i, j), rfl⟩),
    Set.forall_mem_range.2 fun k' => (hU _ (v1 k)).1 _ (v1 k'), (hU _ (v1 k)).2⟩
theorem aux_sym_7605 (k : aux_sym_8323) (sp : submoduleRingHomComplexDef_3) : aux_sym_4729.B.auxDef_7491 := fun D g r τ B q y u h ⟨hy, u1, aux_sym_8753⟩ => by
  have fx : ∀ v : aux_sym_3583 D.n ℝ, aux_sym_1372 1 *ᵥ v = v := fun v => by rw [show aux_sym_1372 1 = 1 from aux_eq_lem_4667, one_mulVec]
  replace hy : y ∈ aux_sym_4831 D (aux_sym_1372 1) := ⟨hy, fx y⟩
  obtain ⟨𝒥, a, e⟩ := det_norm_eq_lem_7 k h hy (p := 2 * q) (b := 1) (by simp)
  replace e := fun x hx => (e x hx).trans (one_mul _).symm
  refine ⟨𝒥, ⟨a, aux_sym_5811 h k⟩, ⟨1, one_pos, e⟩, fun γ m δ c1 c2 aux_sym_10146 x hx => ?_⟩
  obtain ⟨B₀, hB⟩ := aux_sym_10665.P.aux_sym_288 (D := D)
  obtain ⟨C', P⟩ := exists_of_det_norm_lem h hB k a one_pos e
  obtain ⟨A, hA⟩ := T.clear (α := of u) fun i j => Finset.dvd_prod_of_mem (fun p : Fin D.n × Fin D.n => (u p.1 p.2).den)
    (Finset.mem_univ (i, j))
  have aux_sym_3759 : ((∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Rat.den_pos _).ne'
  generalize ∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den = N at hA aux_sym_3759
  have z : ∀ k, aux_sym_3459 (A k) = (N : ℝ) • aux_sym_8218 (u k) := fun k => funext fun i => by
    simpa [aux_sym_3459, aux_sym_8218, aux_sym_7755] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hA k) i)
  have aux_sym_7014 : ∀ k l, ad D.L ℝ (aux_sym_3459 (A k)) *ᵥ aux_sym_3459 (A l) = 0 := fun k l => by
    rw [z, z, aux_sym_8511, smul_mulVec, mulVec_smul, aux_eq_lem_7051, u1]; ext; simp [aux_sym_8218]
  have aux_sym_619 : y ∈ Submodule.span ℝ (aux_sym_3459 '' Set.range A) := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact (Submodule.smul_mem_iff _ aux_sym_3759).1 (Submodule.subset_span ⟨_, ⟨k, rfl⟩, z k⟩)) aux_sym_8753
  have aux_sym_2634 : ∀ k, ad D.L ℝ y *ᵥ aux_sym_3459 (A k) = 0 := fun k => by
    rw [aux_eq_lem_10312, neg_eq_zero]
    exact LinearMap.mem_ker (f := (ad D.L ℝ (aux_sym_3459 (A k))).mulVecLin).1 (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact aux_sym_7014 k l) aux_sym_619)
  obtain ⟨m', V, R, aux_sym_1289, -⟩ := aux_sym_1289 h
  obtain ⟨T, hT⟩ := (Set.finite_range fun k => aux_sym_8639 D y (aux_sym_3459 (A k))).bddAbove
  obtain ⟨U', aux_sym_3055, aux_sym_2416⟩ := submodule_le_lem_12 h aux_sym_1289 hy (T := max (max T 2) (max m' (B + ((q : ℚ) : ℝ)))) (k := 1) (U := Set.range A) ⟨aux_sym_619, by
    rintro _ ⟨k, rfl⟩
    exact ⟨fx _, aux_sym_2634 k, (hT ⟨k, rfl⟩).trans (by simp), Set.forall_mem_range.2 (aux_sym_7014 k)⟩⟩ (by simp) (by simp) (by simp)
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 _ (aux_sym_178 h hy)
  refine aux_decl_23 h hB P hy ?_ (aux_sym_8074 sp aux_sym_4350 (by rw [pow_three, aux_sym_7167, mul_neg_one]) aux_sym_3055 fun A a => ⟨(aux_sym_2416 A a).2.2.2, ?_⟩) ⟨(γ, δ), m, c1, c2, aux_sym_10146⟩ hx
  · rw [aux_decl_427, complex_eq_lem_106]
    refine aux_sym_8074 sp (U := ad D.L ℤ '' Set.range A) (aux_lem_13689 (aux_sym_10142 hy.1)) (aux_sym_10142 hy.1).1
      (Submodule.mem_comap (f := aux_sym_5248 D.L ℝ).1 (Submodule.span_le.2 ?_ aux_sym_619)) ?_
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (aux_eq_lem_3001 a).symm⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact eq_of_matrix_lem_735 (by rw [aux_eq_lem_13430, aux_eq_lem_13430, ← aux_eq_lem_3001, ← aux_eq_lem_3001, ← sub_eq_zero, ← aux_eq_lem_5927, aux_sym_7014, aux_eq_zero_lem_1359])
    · have := aux_eq_lem_5927 (L := D.L) y (aux_sym_3459 (A k))
      rw [aux_sym_2634, aux_eq_zero_lem_1359] at this
      rw [← aux_eq_lem_3001, aux_sym_6671.L.aux_sym_9137, aux_sym_2332]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (aux_sym_9261 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        aux_eq_lem_351 (L := D.L) (aux_sym_3459 (A k)) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have : _ = _ := (aux_sym_2416 A a).1
    rw [aux_sym_9078.aux_sym_9137]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * aux_sym_822 (τ y) - J (Fin g) ℝ * (aux_sym_2416 A a).2.1

end aux_sym_6671.aux_sym_10278.R
