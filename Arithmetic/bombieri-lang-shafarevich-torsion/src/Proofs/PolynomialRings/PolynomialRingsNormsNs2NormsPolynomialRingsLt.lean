module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.PolynomialRings.PolynomialRingsSubstitutSubstitutionPolynomialRingsE

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNormsNs2
open MvPolynomial Arithmetic2.V.WittSubspaceNs60 Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs

section h_step_hyp_53808

variable {G : ℕ → ℕ}

theorem polynomial_rings_lt_lem_234 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (polynomial_rings_lt_lem_234 hG b).le) h b

theorem core_arithmetic_le_lem_262 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (polynomial_rings_lt_lem_234 hG _))

theorem abelian_heights_le_lem_4 (hG : CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_1586 hG h b)

theorem polynomial_rings_le_lem_36 (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem log_le_lem_14 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (polynomial_rings_le_lem_36 hG (abelian_heights_le_lem_4 hG hx (le_max_left i j))
    (abelian_heights_le_lem_4 hG hy (le_max_right i j))).1

theorem tensor_liouville_le_lem_8 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (polynomial_rings_le_lem_36 hG (abelian_heights_le_lem_4 hG hx (le_max_left i j))
    (abelian_heights_le_lem_4 hG hy (le_max_right i j))).2.1

theorem artin_galois_le_of_nat_deg_lem (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (polynomial_rings_le_lem_36 hG (abelian_heights_le_lem_4 hG hx (le_max_left i j))
    (abelian_heights_le_lem_4 hG hy (le_max_right i j))).2.2

theorem core_arithmetic_le_lem_62 (hG : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (polynomial_rings_le_lem_36 hG hx hx).2.2

theorem abelian_heights_le_lem_2 (hG : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem core_arithmetic_le_lem_3712 (hG : CoreArithmeticNs3170 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ jump G b :=
  combinatorics_graph_le_lem_1586 hG (hi.trans (core_arithmetic_le_lem_262 hG 99 b)) b

end h_step_hyp_53808

section Norms

variable {σ τ : Type*}

def IsMvpolyPolySuppLePred22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_mem_of_mvpoly_poly_lem_2 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : IsMvpolyPolySuppLePred22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem mvpoly_poly_supp_le_lem_70 (P : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (-P) = IsMvpolyPolySuppLePred22 P := by
  simp [IsMvpolyPolySuppLePred22, support_neg]

theorem polynomial_rings_le_of_mvpoly_poly_lem_148 (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P - Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_le_lem_70 Q]
  exact combinatorics_graph_le_of_mvpoly_poly_lem_62 P (-Q)

theorem sum_le_of_mvpoly_poly_lem_34 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) :=
  Finset.le_sum_of_subadditive IsMvpolyPolySuppLePred22 (by simp [IsMvpolyPolySuppLePred22]) combinatorics_graph_le_of_mvpoly_poly_lem_62 s f

theorem abs_le_lem_2406 (a : σ →₀ ℕ) (c : ℤ) : IsMvpolyPolySuppLePred22 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 support_monomial_subset]
  simp [coeff_monomial]

theorem polynomial_rings_le_of_mvpoly_poly_lem_16 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (monomial a c * Q) ≤ c.natAbs * IsMvpolyPolySuppLePred22 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact abs_le_lem_2406 _ _

theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (sum_le_of_mvpoly_poly_lem_34 _ _).trans ((Finset.sum_le_sum fun a _ =>
    polynomial_rings_le_of_mvpoly_poly_lem_16 _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem combinatorics_graph_le_of_mvpoly_poly_lem_30 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (rename f P) ≤ IsMvpolyPolySuppLePred22 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact abs_le_lem_2406 _ _

theorem mvpoly_poly_le_lem_266 (i : σ) (m : ℕ) : IsMvpolyPolySuppLePred22 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact abs_le_lem_2406 _ _

theorem mvpoly_poly_deg_le_lem_8 (i : σ) : IsMvpolyPolySuppLePred22 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using mvpoly_poly_le_lem_266 i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_688 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_mem_hyp_4078 : a + E ≤ g)
    (hκ : κ ≤ g) (h_step_hyp_18768 : ∀ i, (mon i).degree = κ) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    Bounded2 (g + 1) (mvpolyPolyAbsDef_70 den num e u a E mon q) := by
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h_mem_hyp_2866 : ∀ v, (X v : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have h_le_hyp_13642 : ∀ v, IsMvpolyPolySuppLePred22 (X v : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) ≤ 1 := mvpoly_poly_deg_le_lem_8
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, Bounded2 g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ MvpolyPolyAbsStruct α β μ) P).totalDegree ≤ g ∧
      IsMvpolyPolySuppLePred22 (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ MvpolyPolyAbsStruct α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (combinatorics_graph_le_of_mvpoly_poly_lem_30 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ MvpolyPolyAbsStruct α β μ, (X v : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ).totalDegree = 1 ∧
      IsMvpolyPolySuppLePred22 (X v : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) ≤ 1 := fun v => ⟨h_mem_hyp_2866 v, h_le_hyp_13642 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70]
    obtain ⟨d2, polynomial_rings_not_lem_24⟩ := hrd (num l) (hnum l)
    obtain ⟨derivDef_58, IsCombinatoricsGraphLePred60⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (polynomial_rings_le_of_mvpoly_poly_lem_148 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ)
      omega
    · have h1 := (combinatorics_graph_le_of_mvpoly_poly_lem_26 (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 IsCombinatoricsGraphLePred60)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨h_deriv_hyp_4, h_le_hyp_5534⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, polynomial_rings_not_lem_24⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [mvpolyPolyAbsDef_70]
      refine ⟨(totalDegree_sub _ _).trans ?_, (polynomial_rings_le_of_mvpoly_poly_lem_148 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (combinatorics_graph_le_of_mvpoly_poly_lem_26
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [mvpolyPolyAbsDef_70]
      refine ⟨(totalDegree_sub _ _).trans ?_, (polynomial_rings_le_of_mvpoly_poly_lem_148 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ MvpolyPolyAbsStruct α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ MvpolyPolyAbsStruct α β μ) E
        omega
      · have h1 := (combinatorics_graph_le_of_mvpoly_poly_lem_26
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (mvpoly_poly_le_lem_266 _ a) (mvpoly_poly_le_lem_266 _ E))
        omega
  · simp only [mvpolyPolyAbsDef_70]
    set mvpolyPolyDef_182 : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have matrixLinearDef_510 : mvpolyPolyDef_182.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (h_step_hyp_18768 i).le
    have nm : IsMvpolyPolySuppLePred22 mvpolyPolyDef_182 ≤ 1 := (combinatorics_graph_le_of_mvpoly_poly_lem_30 _ _).trans (abs_le_lem_2406 _ _)
    set x₁ : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := h_mem_hyp_2866 _
    have e2 : x₂.totalDegree = 1 := h_mem_hyp_2866 _
    have matrix_linear_eq_lem_9940 : x₃.totalDegree = 1 := h_mem_hyp_2866 _
    have matrix_linear_eq_lem_662 : x₄.totalDegree = 1 := h_mem_hyp_2866 _
    have f1 : IsMvpolyPolySuppLePred22 x₁ ≤ 1 := h_le_hyp_13642 _
    have f2 : IsMvpolyPolySuppLePred22 x₂ ≤ 1 := h_le_hyp_13642 _
    have linear_recurrence_eq_lem_228 : IsMvpolyPolySuppLePred22 x₃ ≤ 1 := h_le_hyp_13642 _
    have linear_recurrence_eq_lem_836 : IsMvpolyPolySuppLePred22 x₄ ≤ 1 := h_le_hyp_13642 _
    refine ⟨(totalDegree_sub x₁ (x₂ * mvpolyPolyDef_182 + x₃ * x₄)).trans ?_,
      (polynomial_rings_le_of_mvpoly_poly_lem_148 x₁ (x₂ * mvpolyPolyDef_182 + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * mvpolyPolyDef_182) (x₃ * x₄)
      have := totalDegree_mul x₂ mvpolyPolyDef_182
      have := totalDegree_mul x₃ x₄
      omega
    · have := combinatorics_graph_le_of_mvpoly_poly_lem_62 (x₂ * mvpolyPolyDef_182) (x₃ * x₄)
      have h1 := (combinatorics_graph_le_of_mvpoly_poly_lem_26 x₂ mvpolyPolyDef_182).trans (Nat.mul_le_mul f2 nm)
      have h2 := (combinatorics_graph_le_of_mvpoly_poly_lem_26 x₃ x₄).trans (Nat.mul_le_mul linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836)
      omega

end Relations

abbrev CardDegStruct (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_deg_le_lem_6 (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem sum_le_lem_1278 (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have h_nat_deg_eq_hyp : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have h_eq_hyp_9550 : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, h_eq_hyp_9550]
        ring

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNormsNs2
