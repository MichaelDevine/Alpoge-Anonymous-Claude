module
public import Proofs.WittSubspace.RothSubmoduleCoeffExists
public import Proofs.PolynomialRings.RothWittSubspaceMem

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section val_fld_2136
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]

private theorem coeff_eq_lem_394 {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : ConvexMeasureNs106 fun _ : ι => n) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos h]
  rfl

private theorem coeff_eq_lem_924 {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : ArtinGaloisNs1088 p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : ConvexMeasureNs106 fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _

private theorem mvpoly_poly_supp_mem_lem_18 {dep : ι → ℕ} (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 (val_iff_lem_160 p v) := by
  refine supp_iff_lem_32.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), deg_ne_lem, Finsupp.weight_single]
  simp

private theorem sum_prod_mem_lem_224 {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → CoreArithmeticNs16 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine supp_iff_lem_50.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [deg_ne_lem]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_190 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem sum_prod_mem_lem_84 {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → CoreArithmeticNs16 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleAbsDef_16 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ submoduleAbsDef_16 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine supp_iff_lem_32.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [deg_ne_lem]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_150 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem witt_subspace_mem_lem_182 {dep : ι → ℕ} {Q : CoreArithmeticNs16 K dep} {γ γ' : ℝ} (h : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p dep K 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

private def wittSubspaceDef_890 (n : ℕ) (l : ι) : {v : ConvexMeasureNs106 (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl

private theorem witt_subspace_eq_of_prod_lem_2 [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : ConvexMeasureNs106 (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : ConvexMeasureNs106 (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : ConvexMeasureNs106 (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (wittSubspaceDef_890 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem witt_subspace_eq_of_sum_lem_12 [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : ConvexMeasureNs106 (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : ConvexMeasureNs106 (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : ConvexMeasureNs106 (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (wittSubspaceDef_890 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sum_eq_lem_1330 [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]

private theorem mvpoly_poly_prod_eq_lem_32 [Fintype ι] {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    (monomial a (1 : K) : CoreArithmeticNs16 K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem witt_subspace_eq_of_coeff_prod_lem [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    (monomial a (1 : K) : CoreArithmeticNs16 K fun _ : ι => n) =
      (∏ j : Fin n, (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : ConvexMeasureNs106 (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [mvpoly_poly_prod_eq_lem_32, witt_subspace_eq_of_prod_lem_2 n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [coeff_eq_lem_394 l j.2]
  exact rfl

private theorem witt_subspace_prop_lem_942 {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    val_iff_lem_160 p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

end val_fld_2136

private theorem witt_subspace_eq_of_prime_lem_150 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

private theorem mvpoly_poly_submodule_mem_lem_14 (hW : IsIdealPrimeCoeffLePred) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (h_exp_eq_hyp_8 : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct234 R => n) (h_mem_hyp_4078 : deg_ne_lem p 1 a ≤ E) (h_le_hyp_8424 : (g : ℝ) + 1 ≤ deg_ne_lem p (matrixLinearDef_618 R) a) :
    (monomial a (1 : MatrixLinearNs370.AlgClosureLoc6 p) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (PolynomialRingsStruct234 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F)) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inr (e, 1)) with h_eq_hyp_5796
  set ρ := threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl 2) - W with h_step_hyp_49854
  have hrel : mvpolyPolyDef_1302 p n R F (Sum.inr e) = ρ := by
    rw [h_step_hyp_49854, h_eq_hyp_5796]
    simp [mvpolyPolyDef_1302, mvpolyPolyAbsDef_42]
  have h_lt_hyp_2096 : W + ρ = threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl 2) := by
    rw [h_step_hyp_49854]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with h_step_hyp_57466
  set derivDef_48 : ℝ := ∑ v : {v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * val_iff_lem_160 p v.1
    with h_step_hyp_15006
  have h_supp_mem_hyp_60 : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * val_iff_lem_160 p (dep := fun _ : PolynomialRingsStruct234 R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [h_step_hyp_57466]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [witt_subspace_prop_lem_942 hn]; ring
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + derivDef_48 := by
    rw [sum_eq_lem_1330, witt_subspace_eq_of_sum_lem_12 n (Sum.inl 2), ← h_supp_mem_hyp_60, h_step_hyp_15006]
    simp
  have h_deg_hyp_10 : deg_ne_lem p (matrixLinearDef_618 R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [sum_eq_lem_1330, witt_subspace_eq_of_sum_lem_12 n (Sum.inl 2), ← h_supp_mem_hyp_60]
    have h2 : ∑ v : {v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (matrixLinearDef_618 R v.1.1.1 * val_iff_lem_160 p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [matrixLinearDef_618, v.2]
    rw [h2, add_zero]
    simp [matrixLinearDef_618]
  have hdR : 0 ≤ derivDef_48 := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (witt_subspace_le_lem_354 (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + derivDef_48 ≤ E := IsPolyCoeffNatDegLePred6 ▸ h_mem_hyp_4078
  have h_le_hyp_7400 : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := h_deg_hyp_10 ▸ h_le_hyp_8424
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have h_step_hyp_4904 : 0 ≤ E := by linarith
  have h_le_hyp_464 : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + derivDef_48) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans h_exp_eq_hyp_8
  have h_le_hyp_12204 : E ≤ k := by nlinarith
  have h_ne_zero_hyp_1574 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 h_le_hyp_7400
    exact_mod_cast h1
  have h_step_hyp_38020 : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => abs_mem_lem_232 (coeff_mem_of_prime_lem_6 n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, witt_subspace_eq_of_prime_lem_150 hn]
    ring
  have h_step_hyp_57404 : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => abs_mem_lem_232 (coeff_mem_of_prime_lem_4 n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, witt_subspace_eq_of_prime_lem_150 hn]
    ring
  set submoduleAbsDef_18 := ∏ v : {v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) ^ a v.1 with h_step_hyp_41818
  have h_step_hyp_38272 : submoduleAbsDef_18 ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 derivDef_48 :=
    sum_prod_mem_lem_224 _ _ _ fun v _ => abs_mem_lem_232 (supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 (mvpoly_poly_supp_mem_lem_18 v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : MatrixLinearNs370.AlgClosureLoc6 p) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * submoduleAbsDef_18 := by
    rw [h_lt_hyp_2096, h_step_hyp_41818]
    exact witt_subspace_eq_of_coeff_prod_lem n (Sum.inl 2) a
  have h_mem_hyp_2074 := submodule_coeff_exists_of_witt_prime_lem (K := MatrixLinearNs370.AlgClosureLoc6 p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have abs_sum_le_lem_246 : 0 < n := by omega
  have h_step_hyp_40868 : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (PolynomialRingsStruct234 R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), abs_sum_le_lem_246⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct234 R => n) ^ p ^ (n - 1) := by
    simp only [IsPolynomialRingsExistsPred102, map_X, aeval_X]
    rw [coeff_eq_lem_394 (Sum.inr (e, 0)) abs_sum_le_lem_246] <;> exact rfl
  rw [h_step_hyp_40868, hmono]
  revert h_mem_hyp_2074
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [h_step_hyp_57466, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleAbsDef_18 =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * submoduleAbsDef_18) := by
      rw [Finset.prod_mul_distrib]; ring
    have h_nat_deg_lt_hyp_22 : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleAbsDef_18 ∈
        IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
      rw [hsplit]
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (h_step_hyp_57404 c) (witt_subspace_mem_lem_190 (h_step_hyp_38020 b) h_step_hyp_38272)) ?_
      refine le_trans ?_ h_le_hyp_464
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + derivDef_48) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + derivDef_48 := by
        rw [← hN', add_div]; ring
      have h3 : derivDef_48 ≤ ((e : ℕ) + 1 : ℝ) * derivDef_48 := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set coeffProdDef := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct322 R => n) :
          CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct322 R => n) ^ c i with h_step_hyp_25612
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct322 R => n) (mvpolyPolyDef_1302 p n R F) coeffProdDef =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [h_step_hyp_25612, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, coeff_eq_lem_924, hrel]
        have hrm := sum_prod_mem_lem_84 (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          ConvexMeasureNs106 fun _ : PolynomialRingsStruct322 R => n) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct322 R => n) ^ c i)
          (fun i => (c i : ℝ) * val_iff_lem_160 p (dep := fun _ : PolynomialRingsStruct322 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => supp_abs_exists_lem_4 (mvpoly_poly_supp_mem_lem_18 _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * val_iff_lem_160 p (dep := fun _ : PolynomialRingsStruct322 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [witt_subspace_prop_lem_942 hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have h_le_hyp_2026 : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have IsSumExistsPred28 : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right h_le_hyp_2026 hs0.le
          linarith
        rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
        refine Submodule.mem_map_of_mem (f := (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct322 R => n)
          (mvpolyPolyDef_1302 p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact supp_iff_lem_72.2 fun x hx => by rw [supp_iff_lem_32.1 hrm x hx, hγ]; exact IsSumExistsPred28
        · exact supp_iff_lem_50.2 fun x hx => by rw [supp_iff_lem_32.1 hrm x hx, hγ]; exact hle
      · refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (h_step_hyp_38020 b) h_step_hyp_38272) ?_
        refine le_trans ?_ h_le_hyp_464
        have h_le_hyp_5800 : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right h_le_hyp_5800 hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : derivDef_48 ≤ ((e : ℕ) + 1 : ℝ) * derivDef_48 := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n) := ⟨(Sum.inr (e, 0), 0), abs_sum_le_lem_246⟩ with h_step_hyp_61912
      have hdvd : (X v0 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (PolynomialRingsStruct234 R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleAbsDef_18 =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * submoduleAbsDef_18) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine polynomial_rings_mem_of_prime_lem_14 (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact h_nat_deg_lt_hyp_22

theorem witt_subspace_eq_lem_1424 (hW : IsIdealPrimeCoeffLePred) : IsMvpolyPolySubmoduleLePred2 := by
  intro p _ n k R F g e E P hn h_exp_eq_hyp_8 hP
  classical
  obtain ⟨h_ne_zero_hyp_1314, h_tot_deg_le_hyp_60⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : MatrixLinearNs370.AlgClosureLoc6 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (mvpoly_poly_submodule_mem_lem_14 hW F g e E hn h_exp_eq_hyp_8 a (supp_iff_lem_50.1 h_ne_zero_hyp_1314 a ha) (supp_iff_lem_72.1 h_tot_deg_le_hyp_60 a ha))

end Arithmetic2.Roth
