import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
set_option autoImplicit false

namespace AuxNs6005.IntermediateFieldMvpolyNs43
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 Height
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem alg_hom_eq_of_intermediate_field_lem_5 (K : IntermediateField ℚ aux_sym_7787) (a : ℚ) : ((algebraMap ℚ K a : K) : aux_sym_7787) = (a : aux_sym_7787) :=
  (IsScalarTower.algebraMap_apply ℚ K aux_sym_7787 a).symm.trans (eq_ratCast _ a)

theorem aux_eq_lem_10051 {ι : Type} [Fintype ι] (q : ι → ℚ) : aux_decl_372 (fun i => (q i : aux_sym_7787)) = logHeight q := by
  let K := aux_sym_349.gen (fun i => (q i : aux_sym_7787))
  have h1 := aux_eq_lem_7967 K (fun i => algebraMap ℚ K.F (q i))
  have h2 := finrank_alg_hom_eq_of_number_field_lem_11 (K := ℚ) (L := K.F) q
  have e : (fun i => ((algebraMap ℚ K.F (q i) : K.F) : aux_sym_7787)) = fun i => (q i : aux_sym_7787) :=
    funext fun i => alg_hom_eq_of_intermediate_field_lem_5 K.F (q i)
  rw [e] at h1
  rw [h1, h2]
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

def finsetDef_311 (u : ℕ) : Finset ℚ :=
  (Finset.Icc (1 : ℕ) (3 ^ u) ×ˢ Finset.Icc (-((3 ^ u : ℕ) : ℤ)) ((3 ^ u : ℕ) : ℤ)).image fun p => (p.2 : ℚ) / p.1

theorem aux_mem_lem_2060 (u : ℕ) (r : ℚ) (h : logHeight₁ r ≤ u) : r ∈ finsetDef_311 u := by
  have hH : mulHeight₁ r ≤ (3 : ℝ) ^ u := by
    have e : mulHeight₁ r = Real.exp (logHeight₁ r) := by
      rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos r)]
    rw [e]
    calc Real.exp (logHeight₁ r) ≤ Real.exp u := Real.exp_le_exp.mpr h
      _ = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ u := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) u
  rw [Rat.mulHeight₁_eq_max] at hH
  have h1 : (r.num.natAbs : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_left r.num.natAbs r.den) hH
  have h2 : (r.den : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_right r.num.natAbs r.den) hH
  have h_step_48525 : r.num.natAbs ≤ 3 ^ u := by exact_mod_cast h1
  have h2' : r.den ≤ 3 ^ u := by exact_mod_cast h2
  have h3 : |r.num| ≤ ((3 ^ u : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h_step_48525
  exact Finset.mem_image.mpr ⟨(r.den, r.num), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, h2'⟩,
    Finset.mem_Icc.mpr ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Rat.num_div_den r⟩

theorem card_le_lem_412 (u : ℕ) : (finsetDef_311 u).card ≤ 4 ^ (2 * u + 1) := by
  unfold finsetDef_311
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  have h3 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by norm_num) u
  have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ u = B at h3 h1 ⊢
  have e : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  calc B * (2 * B + 1) ≤ 4 ^ u * (4 * 4 ^ u) := Nat.mul_le_mul h3 (by linarith)
    _ = 4 ^ (2 * u + 1) := by ring

theorem eval_eq_zero_lem_4 {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) (s : auxDef_7064 M) :
    ∃ l : AuxStruct153 M aux_sym_7787, l.IsHomogeneous 1 ∧ l ∉ D.I ∧ ∀ c : aux_sym_7787, eval (c • s) l = 0 := by
  by_contra hno
  have key : ∀ l : AuxStruct153 M aux_sym_7787, l.IsHomogeneous 1 → (∀ c : aux_sym_7787, eval (c • s) l = 0) → l ∈ D.I :=
    fun l hl aux_sym_6589 => by_contra fun hn => hno ⟨l, hl, hn, aux_sym_6589⟩
  obtain ⟨i0, a, ha⟩ : ∃ (i0 : Fin (M + 1)) (a : Fin (M + 1) → aux_sym_7787), ∀ j (c : aux_sym_7787),
      eval (c • s) (X j - MvPolynomial.C (a j) * X i0 : AuxStruct153 M aux_sym_7787) = 0 := by
    by_cases hs : s = 0
    · exact ⟨0, 0, fun j c => by simp [hs]⟩
    · obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.mp hs
      have h_step_3861 : s i0 ≠ 0 := aux_sym_8999
      refine ⟨i0, fun j => s j / s i0, fun j c => ?_⟩
      have e : s j / s i0 * (c * s i0) = c * s j := by
        rw [mul_comm c (s i0), ← mul_assoc, div_mul_cancel₀ _ h_step_3861, mul_comm]
      simp only [map_sub, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
      rw [e, sub_self]
  have hh : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : AuxStruct153 M aux_sym_7787).IsHomogeneous 1 := fun j => by
    rw [← mem_homogeneousSubmodule, C_mul']
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := aux_sym_7787) (i := j)))
      (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := aux_sym_7787) (i := i0))))
  have hI : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : AuxStruct153 M aux_sym_7787) ∈ D.I := fun j => key _ (hh j) (ha j)
  let mk := Ideal.Quotient.mkₐ aux_sym_7787 D.I
  have hx : ∀ j, mk (X j) = a j • mk (X i0) := fun j => by
    have h0 : mk (X j - MvPolynomial.C (a j) * X i0) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI j)
    have hc : mk (MvPolynomial.C (a j)) = algebraMap aux_sym_7787 _ (a j) := mk.commutes (a j)
    rw [map_sub, map_mul, hc, ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  let φ : Polynomial aux_sym_7787 →ₐ[aux_sym_7787] (AuxStruct153 M aux_sym_7787 ⧸ D.I) := Polynomial.aeval (mk (X i0))
  let ψ : AuxStruct153 M aux_sym_7787 →ₐ[aux_sym_7787] Polynomial aux_sym_7787 := aeval fun j => Polynomial.C (a j) * Polynomial.X
  have hc : φ.comp ψ = mk := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hx j, Algebra.smul_def]
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective aux_sym_7787 D.I z
    exact ⟨ψ P, by rw [← AlgHom.comp_apply, hc]⟩
  have h1 := trdeg_le_of_surjective φ hs
  rw [Polynomial.trdeg_of_isDomain, D.dim] at h1
  have h2 : κ + 1 ≤ 1 := by exact_mod_cast h1
  have := D.pos
  omega

theorem aux_lem_19827 {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) (k G : ℕ) (ok : D.AuxNs149 k G) (u : ℕ) (hu : AuxNs3482.T 6 (k + u) ≤ G)
    (hl : D.AuxNs1402 1 u) : False := by
  classical
  let S : Finset (auxDef_7064 M) := (Fintype.piFinset fun _ : Fin (M + 1) => finsetDef_311 u).image fun r j => (r j : aux_sym_7787)
  choose l aux_sym_2961 aux_sym_7560 h_step_27671 using eval_eq_zero_lem_4 D
  have hH : (∏ s ∈ S, l s).IsHomogeneous S.card := by
    rw [Finset.card_eq_sum_ones]; exact IsHomogeneous.prod S l _ fun s _ => aux_sym_2961 s
  have h_step_29385 : (∏ s ∈ S, l s) ∉ D.I := fun h => by
    obtain ⟨s, _, hs⟩ := (Ideal.IsPrime.prod_mem_iff (hp := D.prime)).mp h
    exact aux_sym_7560 s hs
  have hk : M + 1 ≤ k := by have := ok.le; have := D.two; omega
  have hR : k + u ≤ AuxNs3482.T 0 (k + u) := AuxNs3482.aux_le_lem_4708 0 (k + u)
  have hT : 4 ^ ((2 * u + 1) * (M + 1)) ≤ AuxNs3482.T 6 (k + u) := by
    refine AuxNs3482.aux_decl_769 4 0 ?_
    refine AuxNs3482.Le.pow AuxNs3482.Le.aux_sym_373 ?_
    refine AuxNs3482.Le.aux_sym_224 (b := (4 * AuxNs3482.T 0 (k + u)) * AuxNs3482.T 0 (k + u)) ?_
      ((AuxNs3482.Le.mul AuxNs3482.Le.aux_sym_373 (AuxNs3482.Le.aux_decl_256 le_rfl)).mul (AuxNs3482.Le.mono (k := 1) (AuxNs3482.Le.aux_decl_256 (j := 0) le_rfl) (by norm_num)))
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcard : S.card ≤ G := by
    calc S.card ≤ (finsetDef_311 u).card ^ (M + 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 ^ (2 * u + 1)) ^ (M + 1) := Nat.pow_le_pow_left (card_le_lem_412 u) _
      _ = 4 ^ ((2 * u + 1) * (M + 1)) := (pow_mul _ _ _).symm
      _ ≤ AuxNs3482.T 6 (k + u) := hT
      _ ≤ G := hu
  obtain ⟨x, hxP, hx⟩ := ok.dense _ ⟨h_step_29385, S.card, hcard, hH⟩
  apply hx
  choose q hq using hxP.2.2.1
  have hxq : x = fun j => (q j : aux_sym_7787) := funext hq
  have aux_sym_2439 : q ≠ 0 := fun h => hxP.1 (by rw [hxq, h]; funext j; simp)
  obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.mp aux_sym_2439
  have h_step_3861 : q i0 ≠ 0 := aux_sym_8999
  set r : Fin (M + 1) → ℚ := (q i0)⁻¹ • q with h_step_19755
  have hr0 : r i0 = 1 := by simp [h_step_19755, h_step_3861]
  have hgr : logHeight r ≤ u := by
    rw [h_step_19755, logHeight_smul_eq_logHeight q (inv_ne_zero h_step_3861), ← aux_eq_lem_10051, ← hxq]
    simpa [Matrix.one_mulVec] using hl x (D.aux_sym_19 (le_trans (le_trans (by norm_num) (AuxNs3482.aux_lem_30024 _ _)) hu) hxP)
  have hrR : ∀ j, r j ∈ finsetDef_311 u := fun j => aux_mem_lem_2060 u (r j) (by
    rw [logHeight₁_eq_logHeight]
    have e : ![r j, 1] = r ∘ ![j, i0] := by funext i; fin_cases i <;> simp [hr0]
    rw [e]; exact (logHeight_comp_le _ _).trans hgr)
  have hsS : (fun j => (r j : aux_sym_7787)) ∈ S := Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr hrR, rfl⟩
  have hc : (q i0 : aux_sym_7787) ≠ 0 := by exact_mod_cast h_step_3861
  have hxs : x = (q i0 : aux_sym_7787) • fun j => (r j : aux_sym_7787) := by
    rw [hxq]; funext j; simp [h_step_19755, hc]
  rw [map_prod]
  exact Finset.prod_eq_zero hsS (by rw [hxs]; exact h_step_27671 _ _)

theorem mvpoly_alg_hom_eq_of_intermediate_field_lem {σ : Type} (K : IntermediateField ℚ aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (h : ∀ d, P.coeff d ∈ K) :
    ∃ P' : MvPolynomial σ K, map (algebraMap K aux_sym_7787) P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, monomial d ⟨P.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl

theorem of_intermediate_field_mvpoly_lem_6 {σ : Type} (K : IntermediateField ℚ aux_sym_7787) {P : MvPolynomial σ K} {n : ℕ}
    (h : (map (algebraMap K aux_sym_7787) P).IsHomogeneous n) : P.IsHomogeneous n := fun d hd =>
  h (by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K aux_sym_7787).injective])

theorem alg_hom_aeval_eq_of_intermediate_field_lem {σ : Type} (K : IntermediateField ℚ aux_sym_7787) (P : MvPolynomial σ K) (y : σ → K) :
    aeval (fun i => (y i : aux_sym_7787)) (map (algebraMap K aux_sym_7787) P) = ((eval y P : K) : aux_sym_7787) := by
  apply MvPolynomial.induction_on P
  · intro a; rw [map_C, aeval_C, eval_C]; rfl
  · intro p q hp hq; simp only [map_add, hp, hq] <;> rfl
  · intro p i hp; simp only [map_mul, map_X, aeval_X, eval_X, hp] <;> rfl

theorem aux_le_lem_5791 {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) {z : auxDef_7064 M} (h : D.I ≤ aux_sym_407 aux_sym_7787 z) : D.I ≤ aux_sym_407 aux_sym_7787 (aux_sym_387 D.F z) :=
  fun P hP => by
    have := h (D.maps P hP)
    rw [aux_sym_407, RingHom.mem_ker] at this ⊢
    rw [aeval_bind₁] at this; exact this

theorem aux_exists_lem_565 (aux_sym_2907 : auxDef_12123) {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) (k G : ℕ) (ok : D.AuxNs149 k G) : ∃ U : ℝ, D.AuxNs1402 1 U := by
  classical
  obtain ⟨t, -, aux_sym_1905, hG⟩ := aux_sym_2907 M κ δ D k G ok
  let poly : Fin (M + 1) ⊕ (Fin (M + 1) × Fin (M + 1)) → AuxStruct153 M aux_sym_7787 := Sum.elim D.F fun p => aux_sym_1905 p.1 p.2
  let c : (Σ o, (poly o).support) → aux_sym_7787 := fun z => (poly z.1).coeff z.2.1
  have hcf : ∀ o d, (poly o).coeff d ∈ (aux_sym_349.gen c).F := fun o d => by
    by_cases h : d ∈ (poly o).support
    · exact aux_sym_349.aux_sym_6336 c ⟨o, d, h⟩
    · have : (poly o).coeff d = 0 := by by_contra h'; exact h (mem_support_iff.mpr h')
      rw [this]; exact zero_mem _
  set K := aux_sym_349.gen c with h_step_23840
  choose F' hF' using fun j => mvpoly_alg_hom_eq_of_intermediate_field_lem K.F (D.F j) (hcf (Sum.inl j))
  choose G' hG' using fun i j => mvpoly_alg_hom_eq_of_intermediate_field_lem K.F (aux_sym_1905 i j) (hcf (Sum.inr (i, j)))
  have h_step_52989 : ∀ i j, (G' i j).IsHomogeneous t := fun i j => of_intermediate_field_mvpoly_lem_6 K.F (by rw [hG' i j]; exact (hG i).2 j)
  have aux_sym_398 : ∀ (P : AuxStruct153 M K.F) (y : Fin (M + 1) → K.F),
      aeval (fun i => (y i : aux_sym_7787)) (map (algebraMap K.F aux_sym_7787) P) = ((eval y P : K.F) : aux_sym_7787) :=
    fun P y => alg_hom_aeval_eq_of_intermediate_field_lem K.F P y
  have happ : ∀ y : Fin (M + 1) → K.F, aux_sym_387 D.F (fun i => (y i : aux_sym_7787)) = fun j => ((eval y (F' j) : K.F) : aux_sym_7787) :=
    fun y => by funext j; simp only [aux_sym_387]; rw [← hF' j, aux_sym_398]
  have aux_sym_8526 : ∀ y : Fin (M + 1) → K.F, D.I ≤ aux_sym_407 aux_sym_7787 (fun i => (y i : aux_sym_7787)) →
      ∀ i, ∑ j, eval y (G' i j) * eval y (F' j) = y i ^ (t + δ) := fun y hy i => by
    have hm := hy (hG i).1
    rw [aux_sym_407, RingHom.mem_ker, map_sub, map_pow, aeval_X, map_sum] at hm
    simp only [map_mul, ← hG', ← hF', aux_sym_398] at hm
    rw [sub_eq_zero] at hm
    apply Subtype.ext
    push_cast
    exact hm.symm
  obtain ⟨C0, aux_sym_9176⟩ := logHeight_eval_ge' (K := K.F) (ι := Fin (M + 1)) (ι' := Fin (M + 1)) (M := t) (N := δ)
    (q := fun p => G' p.1 p.2) fun p => h_step_52989 p.1 p.2
  have hd : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C1, aux_sym_9197⟩ : ∃ C1 : ℝ, ∀ y : Fin (M + 1) → K.F, D.I ≤ aux_sym_407 aux_sym_7787 (fun i => (y i : aux_sym_7787)) →
      C1 + δ * aux_decl_372 (fun i => (y i : aux_sym_7787)) ≤ aux_decl_372 (aux_sym_387 D.F fun i => (y i : aux_sym_7787)) := by
    refine ⟨C0 / Module.finrank ℚ K.F, fun y hy => ?_⟩
    have h1 := aux_sym_9176 F' (x := y) (aux_sym_8526 y hy)
    rw [happ y, aux_eq_lem_7967 K, aux_eq_lem_7967 K]
    calc _ = (C0 + δ * logHeight y) / (Module.finrank ℚ K.F : ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨2 + |C1|, fun x hxP => ?_⟩
  rw [Matrix.one_mulVec]
  choose q hq using hxP.2.2.1
  have hx0 : x = fun i => ((algebraMap ℚ K.F (q i) : K.F) : aux_sym_7787) := funext fun i => by rw [hq i, alg_hom_eq_of_intermediate_field_lem_5]
  have h_step_9405 : ∀ n, ∃ y : Fin (M + 1) → K.F, (aux_sym_387 D.F)^[n] x = (fun i => (y i : aux_sym_7787)) ∧
      D.I ≤ aux_sym_407 aux_sym_7787 (fun i => (y i : aux_sym_7787)) ∧ (fun i => (y i : aux_sym_7787)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨_, hx0, by rw [← hx0]; exact hxP.2.1, by rw [← hx0]; exact hxP.1⟩
    | succ n ih =>
      obtain ⟨y, hy, hyI, hy0⟩ := ih
      refine ⟨fun j => eval y (F' j), ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy, happ]
      · rw [← happ y]; exact aux_le_lem_5791 D hyI
      · rw [← happ y]; exact fun h => hy0 (D.nd _ hyI h)
  have aux_sym_5024 : ∀ n, C1 + δ * aux_decl_372 ((aux_sym_387 D.F)^[n] x) ≤ aux_decl_372 ((aux_sym_387 D.F)^[n + 1] x) := fun n => by
    obtain ⟨y, hy, hyI, -⟩ := h_step_9405 n
    rw [Function.iterate_succ_apply', hy]; exact aux_sym_9197 y hyI
  obtain ⟨n, h⟩ := hxP.2.2.2.aux_sym_1032 D.two aux_decl_372 (C := 0) fun _ => (add_zero _).ge
  have h1 := aux_sym_5024 n
  rw [Function.iterate_succ_apply'] at h1
  rcases h with h | h <;> linarith [abs_nonneg C1, neg_abs_le C1]

theorem aux_sym_4440 (aux_sym_2907 : auxDef_12123) : auxDef_9806 := fun M κ δ D k G ok => ⟨aux_exists_lem_565 aux_sym_2907 D k G ok, fun u hu hl => aux_lem_19827 D k G ok u hu hl⟩

end
end AuxNs6005.IntermediateFieldMvpolyNs43
