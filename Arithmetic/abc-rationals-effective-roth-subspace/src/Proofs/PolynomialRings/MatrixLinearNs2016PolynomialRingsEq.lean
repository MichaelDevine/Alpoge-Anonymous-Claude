import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

private theorem polynomial_rings_eq_zero_lem_516 : Arithmetic2.artinGaloisDef 0 = 0 := by simp [Arithmetic2.artinGaloisDef]

private theorem log_abs_le_lem_66 (x y : ℤ) : Arithmetic2.artinGaloisDef (x * y) ≤ Arithmetic2.artinGaloisDef x + Arithmetic2.artinGaloisDef y := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem log_abs_le_lem_106 {x y : ℤ} (h : |x| ≤ |y|) : Arithmetic2.artinGaloisDef x ≤ Arithmetic2.artinGaloisDef y := by
  unfold Arithmetic2.artinGaloisDef
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem abs_le_lem_678 (x : ℤ) (n : ℕ) : Arithmetic2.artinGaloisDef (x ^ n) ≤ n * Arithmetic2.artinGaloisDef x := by
  induction n with
  | zero => simp [Arithmetic2.artinGaloisDef]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [log_abs_le_lem_66 (x ^ n) x]

private theorem abs_le_lem_1210 (x : ℤ) : Arithmetic2.artinGaloisDef |x| = Arithmetic2.artinGaloisDef x := by simp [Arithmetic2.artinGaloisDef]

private theorem polynomial_rings_le_lem_260 (b : Prop) [Decidable b] (x : ℤ) :
    Arithmetic2.artinGaloisDef ((if b then 1 else -1) * x) = Arithmetic2.artinGaloisDef x := by
  split_ifs <;> simp [Arithmetic2.artinGaloisDef]

private theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
  linarith [Real.log_nonneg h]

private theorem polynomial_rings_le_lem_1318 {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * wittSubspaceDef_212 d ≤ wittSubspaceDef_782 k ∧
      wittSubspaceDef_344 d k + 1 ≤ wittSubspaceDef_782 k ∧
      wittSubspaceDef_982 d ≤ wittSubspaceDef_782 k ∧
      20 * d * wittSubspaceDef_212 d ≤ wittSubspaceDef_782 k ∧
      2 * k + 2 ≤ wittSubspaceDef_782 k ∧
      wittSubspaceDef_212 d ≤ wittSubspaceDef_782 k := by
  have hP : wittSubspaceDef_212 d ≤ wittSubspaceDef_212 k := by
    unfold wittSubspaceDef_212; gcongr
  have hN : wittSubspaceDef_982 d ≤ wittSubspaceDef_982 k := by unfold wittSubspaceDef_982; gcongr
  have hB : wittSubspaceDef_344 d k ≤ wittSubspaceDef_344 k k := by
    unfold wittSubspaceDef_344; gcongr
  have h1 : 0 < wittSubspaceDef_212 k := by unfold wittSubspaceDef_212; positivity
  have hS : wittSubspaceDef_344 k k + wittSubspaceDef_982 k + wittSubspaceDef_212 k ≤
      wittSubspaceDef_782 k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * wittSubspaceDef_212 d ≤ wittSubspaceDef_782 k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * wittSubspaceDef_212 d ≤ 20 * k ^ 2 * wittSubspaceDef_212 d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ wittSubspaceDef_782 k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem matrix_linear_eq_of_mvpoly_poly_lem_434 {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_526 {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_12 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (mvpolyPolyDef_10 Δ e P) = Δ ^ e * eval x P := by
  unfold mvpolyPolyDef_10
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel IsPolyCoeffNatDegLePred6]
  rw [this]
  ring

private theorem finrank_eq_lem {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_566 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : PolyStruct4 F d θ f Δ co) (hdk : d ≤ k) (core_arithmetic_le_lem_1142 : 0 < n) (hnk : n ≤ k)
    (h_nat_deg_le_hyp_108 : Nf.totalDegree ≤ d) (h_step_hyp_29664 : ∀ a, Arithmetic2.artinGaloisDef (Nf.coeff a) ≤ wittSubspaceDef_982 d *
        Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)
    (h_step_hyp_60142 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (h_step_hyp_51958 : ∀ q, (ρ' q).totalDegree ≤ k)
    (h_step_hyp_16712 : ∀ q a, Arithmetic2.artinGaloisDef ((ρ' q).coeff a) ≤
      J / (((Q + 1) * wittSubspaceDef_782 k : ℕ) : ℝ) + wittSubspaceDef_344 d k *
          Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)
    (h_sum_hyp_162 : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (mvpolyPolyDef_10 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : Arithmetic2.PolynomialRingsNs32 (ι × Fin d) (κ × Fin d) Unit n s (wittSubspaceDef_782 k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (matrix_eq_zero_lem_168 : (((Q + 1) * wittSubspaceDef_782 k : ℕ) : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * wittSubspaceDef_782 k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (h_matrix_hyp_10 : Arithmetic2.artinGaloisDef M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ wittSubspaceDef_782 k < p ∧
      IsMvpolyPolyPropPred214 p n s (wittSubspaceDef_782 k) ρ' (fun q => τ q.1 + IsWittSubspaceLePred76 k)
        (fun j => γ j + IsWittSubspaceLePred76 k * k) (mvpolyPolyMvpolyDef_238 co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_hyp_59608, hrel, submodule_le_lem_172, h_ne_zero_hyp_1590, h_le_hyp_2840, hpe⟩ := polynomial_rings_le_lem_1318 hdk
  set B := wittSubspaceDef_782 k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := discr_abs_le_lem_18 F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have h_coeff_ne_zero_hyp_14 : Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have h_ne_zero_hyp_916 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have h_le_hyp_1828 : (Q : ℝ) * (B * x) ≤ J := by linarith
  have h_ne_zero_hyp_872 : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg h_ne_zero_hyp_916]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) h_coeff_ne_zero_hyp_14 (by linarith) (by positivity)
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans h_le_hyp_1828
  have hws : IsWittSubspaceLePred76 k * (20 * k ^ 2) = 1 := by unfold IsWittSubspaceLePred76; field_simp
  have h_le_hyp_1882 : 0 ≤ IsWittSubspaceLePred76 k := by unfold IsWittSubspaceLePred76; positivity
  have h_le_hyp_12974 : IsWittSubspaceLePred76 k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have h_step_hyp_60622 : Arithmetic2.artinGaloisDef (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have h_zmod_hyp_30 : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) h_lt_hyp_1466
    linarith [log_abs_le_lem_66 M Δ, hT.prop_fld_2354]
  have h_step_hyp_14294 : ∀ j, eval z' (mvpolyPolyMvpolyDef_238 co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have h_step_hyp_42508 : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [h_step_hyp_60142, ← hT.supp_sum_mem_lem_2, map_mul, finrank_eq_lem, hT.finrank_eq]
    rw [mvpolyPolyMvpolyDef_238, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [h_step_hyp_42508]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => mvpolyPolyMvpolyDef_238 co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + IsWittSubspaceLePred76 k) (fun j => γ j + IsWittSubspaceLePred76 k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) h_step_hyp_60622
  ·
    intro q
    have h1 : (wittSubspaceDef_212 d : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ IsWittSubspaceLePred76 k * J := by
      have := hc _ h_step_hyp_59608
      push_cast at this
      have e : (wittSubspaceDef_212 d : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F =
          IsWittSubspaceLePred76 k * (20 * k ^ 2 * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by
        linear_combination (-(wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans h_ne_zero_hyp_872) h_le_hyp_1882
    exact ⟨by linarith [hT.matrix_linear_prop_of_poly_finrank_lem (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(h_step_hyp_51958 q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (wittSubspaceDef_344 d k : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ wittSubspaceDef_344 d k *
        x := by
        gcongr
      have h2 : ((wittSubspaceDef_344 d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [h_step_hyp_16712 q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (h_sum_hyp_162 i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.supp_sum_mem_lem_2, mul_comm]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_526, hl, polynomial_rings_eq_of_mvpoly_poly_lem_12 _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, matrix_linear_eq_of_mvpoly_poly_lem_434, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, h_le_hyp_5224, h_le_hyp_8336, val_fld_2332⟩ := hu j hj
    have val_fld_4070 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, polynomial_rings_eq_zero_lem_516, zero_div, mul_zero] at val_fld_2332
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) ≤ Arithmetic2.artinGaloisDef (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply log_abs_le_lem_106
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have mvpoly_poly_ideal_exists_lem_42 : Arithmetic2.artinGaloisDef (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * Arithmetic2.artinGaloisDef Δ ≤ d * (wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by
        gcongr; exact hT.prop_fld_2354
      have e2 := hc _ h_ne_zero_hyp_1590
      push_cast at e2
      linarith [log_abs_le_lem_66 (Δ ^ d) (Algebra.norm ℤ (z (u j))), abs_le_lem_678 Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold mvpolyPolyMvpolyDef_238
      rw [coeff_C_mul, polynomial_rings_le_lem_260]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : Arithmetic2.artinGaloisDef ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ wittSubspaceDef_982 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_step_hyp_29664 b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, polynomial_rings_eq_zero_lem_516]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ submodule_le_lem_172)
    · rw [h_step_hyp_14294]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) val_fld_4070)
    · rw [h_step_hyp_14294, abs_le_lem_1210]
      exact mvpoly_poly_ideal_exists_lem_42
    · rw [Fintype.sum_unique, h_step_hyp_14294, abs_le_lem_1210]
      have e1 : IsWittSubspaceLePred76 k * k = 1 / 20 * (1 / k) := by unfold IsWittSubspaceLePred76; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have matrix_linear_eq_lem_9940 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (Arithmetic2.artinGaloisDef (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end ExplicitBounds.MatrixLinearNs2016
