import Proofs.PolynomialRings.PolynomialRingsSubstitutSubstitutionPolynomialRingsEPart2
import Proofs.WittSubspace.WittSubspaceNs60LogLe1324
import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170Part2
import Proofs.CombinatoricsGraph.ExplicitBoundsMono

namespace ExplicitBounds.WittSubspaceNs86.PolynomialRingsNormsNs2

open Arithmetic2 Arithmetic2.V
open MvPolynomial Arithmetic2.V.WittSubspaceNs60 Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs

section h_step_hyp_53808

variable {G : ℕ → ℕ}

theorem polynomial_rings_lt_lem_234 (hG : EffectiveForm.CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem combinatorics_graph_le_lem_1586 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (polynomial_rings_lt_lem_234 hG b).le) h b

theorem core_arithmetic_le_lem_262 (hG : EffectiveForm.CoreArithmeticNs3170 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (polynomial_rings_lt_lem_234 hG _))

theorem abelian_heights_le_lem_4 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_1586 hG h b)

theorem polynomial_rings_le_lem_36 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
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

theorem log_le_lem_14 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (polynomial_rings_le_lem_36 hG (abelian_heights_le_lem_4 hG hx (le_max_left i j))
    (abelian_heights_le_lem_4 hG hy (le_max_right i j))).1

theorem tensor_liouville_le_lem_8 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (polynomial_rings_le_lem_36 hG (abelian_heights_le_lem_4 hG hx (le_max_left i j))
    (abelian_heights_le_lem_4 hG hy (le_max_right i j))).2.1

theorem artin_galois_le_of_nat_deg_lem (hG : EffectiveForm.CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (polynomial_rings_le_lem_36 hG (abelian_heights_le_lem_4 hG hx (le_max_left i j))
    (abelian_heights_le_lem_4 hG hy (le_max_right i j))).2.2

theorem core_arithmetic_le_lem_62 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (polynomial_rings_le_lem_36 hG hx hx).2.2

theorem abelian_heights_le_lem_2 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem core_arithmetic_le_lem_3712 (hG : EffectiveForm.CoreArithmeticNs3170 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ EffectiveForm.jump G b :=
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

section ConvexMeasureNs2232

variable {ν : Type*}

private theorem tot_deg_le_of_mvpoly_poly_lem_346 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ IsMvpolyPolySuppLePred22 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ IsMvpolyPolySuppLePred22 Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ IsMvpolyPolySuppLePred22 (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (combinatorics_graph_le_of_mvpoly_poly_lem_26 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem tot_deg_le_of_mvpoly_poly_lem_32 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ IsMvpolyPolySuppLePred22 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ IsMvpolyPolySuppLePred22 Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ IsMvpolyPolySuppLePred22 (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (combinatorics_graph_le_of_mvpoly_poly_lem_62 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem tot_deg_le_of_mvpoly_poly_lem_282 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ IsMvpolyPolySuppLePred22 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ IsMvpolyPolySuppLePred22 Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ IsMvpolyPolySuppLePred22 (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (polynomial_rings_le_of_mvpoly_poly_lem_148 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem mvpoly_poly_tot_deg_le_lem_98 (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ IsMvpolyPolySuppLePred22 (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, mvpoly_poly_le_lem_266 i m⟩

private theorem mvpoly_poly_tot_deg_le_lem_22 (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ IsMvpolyPolySuppLePred22 (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using mvpoly_poly_tot_deg_le_lem_98 i 1

private theorem tot_deg_le_of_mvpoly_poly_lem_250 {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ IsMvpolyPolySuppLePred22 P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ IsMvpolyPolySuppLePred22 (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (combinatorics_graph_le_of_mvpoly_poly_lem_30 f P).trans hP.2⟩

end ConvexMeasureNs2232

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_362 {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ IsMvpolyPolySuppLePred22 P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : EffectiveForm.Bounded2 g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_688 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_mem_hyp_4078 : a + E ≤ g)
    (hκ : κ ≤ g) (h_step_hyp_18768 : ∀ i, (mon i).degree = κ) (hden : EffectiveForm.Bounded2 g den)
    (hnum : ∀ l, EffectiveForm.Bounded2 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    EffectiveForm.Bounded2 (g + 1) (mvpolyPolyAbsDef_70 den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      IsMvpolyPolySuppLePred22 (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (h_step_hyp_18768 i).le, abs_le_lem_2406 _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact witt_subspace_prop_of_mvpoly_poly_lem_362 (tot_deg_le_of_mvpoly_poly_lem_282 (tot_deg_le_of_mvpoly_poly_lem_346 (tot_deg_le_of_mvpoly_poly_lem_250 _ hden) (mvpoly_poly_tot_deg_le_lem_22 _))
      (tot_deg_le_of_mvpoly_poly_lem_250 _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact witt_subspace_prop_of_mvpoly_poly_lem_362 (tot_deg_le_of_mvpoly_poly_lem_282 (mvpoly_poly_tot_deg_le_lem_22 _) (tot_deg_le_of_mvpoly_poly_lem_346 (mvpoly_poly_tot_deg_le_lem_22 _)
        (tot_deg_le_of_mvpoly_poly_lem_250 _ hden))) (by omega) (by omega)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_362 (tot_deg_le_of_mvpoly_poly_lem_282 (mvpoly_poly_tot_deg_le_lem_22 _) (tot_deg_le_of_mvpoly_poly_lem_346 (mvpoly_poly_tot_deg_le_lem_98 _ a)
        (mvpoly_poly_tot_deg_le_lem_98 _ E))) (by omega) (by omega)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_362 (tot_deg_le_of_mvpoly_poly_lem_282 (mvpoly_poly_tot_deg_le_lem_22 _) (tot_deg_le_of_mvpoly_poly_lem_32
      (tot_deg_le_of_mvpoly_poly_lem_346 (mvpoly_poly_tot_deg_le_lem_22 _) (tot_deg_le_of_mvpoly_poly_lem_250 _ (hmo i))) (tot_deg_le_of_mvpoly_poly_lem_346 (mvpoly_poly_tot_deg_le_lem_22 _) (mvpoly_poly_tot_deg_le_lem_22 _))))
      (by omega) (by omega)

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

section Balancing

open _root_.NumberField Module

theorem core_arithmetic_exists_lem_1188 (finrank_lt_lem_48 : WittSubspaceNs612.WittSubspaceNs60.InfPlaceIdealNormIdealStruct20) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      WittSubspaceNs70.logHeightFinrankDef_2 (ζ * D) ≤ WittSubspaceNs70.logHeightFinrankDef_2 D + 2 * finrank ℚ F * WittSubspaceNs70.discrLogAbsDef_6 F ∧
      finrank ℚ F * (WittSubspaceNs70.logHeightFinrankDef_2 D - 2 * finrank ℚ F * WittSubspaceNs70.discrLogAbsDef_6 F) ≤
        Arithmetic2.artinGaloisDef (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [h_abs_hyp_130, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => WittSubspaceNs70.logHeightFinrankDef_2 D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248,
      ← WittSubspaceNs612.WittSubspaceNs60.inf_place_log_prop_of_sum_lem_2 D hD]
    have := WittSubspaceNs612.WittSubspaceNs60.finrank_le_lem_26 D
    linarith
  obtain ⟨ζ, -, prop_fld_972, hζ⟩ := finrank_lt_lem_48 F ⊤ top_ne_bot t hsum
  have h_le_hyp_15032 : 1 ≤ WittSubspaceNs70.discrLogAbsDef_6 F := combinatorics_graph_le_lem_1950 F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast prop_fld_972
  have diff_on_diff_exists_lem_8 : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      WittSubspaceNs70.logHeightFinrankDef_2 D - 2 * d * WittSubspaceNs70.discrLogAbsDef_6 F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ WittSubspaceNs70.logHeightFinrankDef_2 D + 2 * d * WittSubspaceNs70.discrLogAbsDef_6 F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [diff_on_diff_exists_lem_8]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h_step_hyp_47382 : ζ * D ≠ 0 := mul_ne_zero prop_fld_972 hD
  refine ⟨ζ, prop_fld_972, ?_, ?_⟩
  · have hL : 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 D + 2 * d * WittSubspaceNs70.discrLogAbsDef_6 F := by
      have := log_le_lem_1108 D
      positivity
    refine (WittSubspaceNs612.WittSubspaceNs60.inf_place_exp_le_lem_8 _ hL).mpr fun w => ?_
    have h_ne_zero_hyp_364 : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_step_hyp_47382
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr h_ne_zero_hyp_364)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [WittSubspaceNs612.WittSubspaceNs60.inf_place_log_prop_of_sum_lem_2 _ h_step_hyp_47382]
    calc d * (WittSubspaceNs70.logHeightFinrankDef_2 D - 2 * d * WittSubspaceNs70.discrLogAbsDef_6 F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (WittSubspaceNs70.logHeightFinrankDef_2 D - 2 * d * WittSubspaceNs70.discrLogAbsDef_6 F) := by
          rw [← Finset.sum_mul, h_step_hyp_6248]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem log_le_lem_866 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end ExplicitBounds.WittSubspaceNs86.PolynomialRingsNormsNs2
