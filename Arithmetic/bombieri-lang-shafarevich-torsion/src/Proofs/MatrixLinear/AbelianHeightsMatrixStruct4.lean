module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Module

variable {g M : ℕ}

private abbrev MatrixStruct4 (g : ℕ) : Type := {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}

private def mvpolyPolyDef_974 (M : ℕ) (p : ℂ × MatrixStruct4 g) : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => p.1 * matrixDef_668 M p.2.1 c)
    (fun f => p.1 ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M p.2.1 f)

private def mvpolyPolyDef_80 (g M : ℕ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ →ₗ[ℂ] (ℂ × MatrixStruct4 g → ℂ) :=
  LinearMap.pi fun p => (aeval (mvpolyPolyDef_974 M p)).toLinearMap

private def mvpolyPolyDef_656 (g M : ℕ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ →ₗ[ℂ] (MatrixStruct4 g → ℂ) :=
  LinearMap.pi fun τ => (aeval (matrixDef_196 M τ.1)).toLinearMap

private def matrixLinearDef_454 (g k : ℕ) : (MatrixStruct4 g → ℂ) →ₗ[ℂ] (ℂ × MatrixStruct4 g → ℂ) :=
  LinearMap.pi fun p => p.1 ^ k • LinearMap.proj p.2

private def IsMvpolyPolyWeightedHomogLePred2 (g M : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ),
    (∀ G ∈ s, G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
      aeval (matrixDef_196 M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

private lemma matrix_linear_eq_lem_14082 (M : ℕ) (p : ℂ × MatrixStruct4 g) :
    mvpolyPolyDef_974 M p = fun x => p.1 ^ polynomialRingsDef_156 g M x * matrixDef_196 M p.2.1 x := by
  funext x
  cases x <;> simp [mvpolyPolyDef_974, polynomialRingsDef_156, matrixDef_196]

private lemma matrix_linear_ne_zero_lem_402 (x : CoreArithmeticNs3768 g M ⊕ Frame g M) :
    polynomialRingsDef_156 g M x ≠ 0 := by
  cases x <;> simp [polynomialRingsDef_156, abelianHeightsDef_282]

private lemma matrix_linear_le_lem_2148 (x : CoreArithmeticNs3768 g M ⊕ Frame g M) :
    polynomialRingsDef_156 g M x ≤ abelianHeightsDef_282 g := by
  rcases x with x | x
  · simp only [polynomialRingsDef_156, Sum.elim_inl, abelianHeightsDef_282]
    omega
  · simp [polynomialRingsDef_156]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_328 {σ : Type*} {w : σ → ℕ}
    {G : MvPolynomial σ ℂ} {k : ℕ} (hG : G.IsWeightedHomogeneous w k) (s : ℂ) (v : σ → ℂ) :
    aeval (fun i => s ^ w i * v i) G = s ^ k * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.1 hd)
  calc G.coeff d * ∏ i ∈ d.support, (s ^ w i * v i) ^ d i
      = G.coeff d * ((∏ i ∈ d.support, s ^ (d i * w i)) * ∏ i ∈ d.support, v i ^ d i) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (w i)]
    _ = s ^ k * (G.coeff d * ∏ i ∈ d.support, v i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum, ← hw, Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]
        ring

private lemma matrix_linear_eq_of_mvpoly_poly_lem_508 {G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) k) :
    mvpolyPolyDef_80 g M G = matrixLinearDef_454 g k (mvpolyPolyDef_656 g M G) := by
  funext p
  change aeval (mvpolyPolyDef_974 M p) G = p.1 ^ k * aeval (matrixDef_196 M p.2.1) G
  rw [matrix_linear_eq_lem_14082]
  exact matrix_linear_eq_of_mvpoly_poly_lem_328 hG _ _

private lemma card_le_of_mvpoly_poly_lem_40 {K : ℝ} (hK : IsMvpolyPolyWeightedHomogLePred2 g M K) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] (G : ι → MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ)
    (hG : ∀ i, (G i).IsWeightedHomogeneous (polynomialRingsDef_156 g M) k)
    (hli : LinearIndependent ℂ (mvpolyPolyDef_656 g M ∘ G)) :
    (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  have hinj : Function.Injective G := hli.injective.of_comp
  have hcard : (Finset.univ.image G).card = Fintype.card ι :=
    Finset.card_image_of_injective _ hinj
  have hon : LinearIndepOn ℂ (mvpolyPolyDef_656 g M) (Set.range G) := by
    have h := (linearIndepOn_univ_iff.2 hli).image_of_comp G (mvpolyPolyDef_656 g M)
    rwa [Set.image_univ] at h
  have h_closed_hyp_32 : ((Finset.univ.image G : Finset _) : Set _) = Set.range G := by simp
  rw [← h_closed_hyp_32] at hon
  rw [← hcard]
  refine hK k hk _ ?_ hon
  intro G' hG'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hG'
  exact hG i

private def IsSubmoduleLePred12 (g M k : ℕ) : Submodule ℂ (ℂ × MatrixStruct4 g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (polynomialRingsDef_156 g M) k).map (mvpolyPolyDef_80 g M)

private lemma matrix_linear_le_lem_2426 : Module.rank ℂ (IsSubmoduleLePred12 g M 0) ≤ (1 : ℕ) := by
  have hle : IsSubmoduleLePred12 g M 0 ≤ ℂ ∙ (fun _ => 1 : ℂ × MatrixStruct4 g → ℂ) := by
    rintro _ ⟨G, hG, rfl⟩
    have hG' : G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) 0 :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).1 hG
    have hC := hG'.weightedHomogeneousComponent_same
    rw [weightedHomogeneousComponent_zero (hw := matrix_linear_ne_zero_lem_402)] at hC
    refine Submodule.mem_span_singleton.2 ⟨G.coeff 0, ?_⟩
    rw [← hC]
    funext p
    simp [mvpolyPolyDef_80]
  calc Module.rank ℂ (IsSubmoduleLePred12 g M 0)
      ≤ Module.rank ℂ (ℂ ∙ (fun _ => 1 : ℂ × MatrixStruct4 g → ℂ)) := Submodule.rank_mono hle
    _ ≤ (1 : ℕ) := by simpa using rank_span_le ({fun _ => 1} : Set (ℂ × MatrixStruct4 g → ℂ))

private lemma matrix_linear_le_lem_1344 {K : ℝ} (hK : IsMvpolyPolyWeightedHomogLePred2 g M K) {k : ℕ} (hk : 1 ≤ k) :
    Module.rank ℂ (IsSubmoduleLePred12 g M k) ≤ (⌊K * (k : ℝ) ^ (g * (g + 1) / 2)⌋₊ : ℕ) := by
  refine rank_le fun s hs => ?_
  have hmem : ∀ v : s, ∃ G, G ∈ weightedHomogeneousSubmodule ℂ (polynomialRingsDef_156 g M) k ∧
      mvpolyPolyDef_80 g M G = ((v : IsSubmoduleLePred12 g M k) : ℂ × MatrixStruct4 g → ℂ) :=
    fun v => Submodule.mem_map.1 (v : IsSubmoduleLePred12 g M k).2
  choose G h_le_hyp_10348 h_step_hyp_25874 using hmem
  have hhom : ∀ v, (G v).IsWeightedHomogeneous (polynomialRingsDef_156 g M) k :=
    fun v => (mem_weightedHomogeneousSubmodule _ _ _ _).1 (h_le_hyp_10348 v)
  have hli : LinearIndependent ℂ (mvpolyPolyDef_656 g M ∘ G) := by
    refine LinearIndependent.of_comp (matrixLinearDef_454 g k) ?_
    have hcomp : (matrixLinearDef_454 g k ∘ mvpolyPolyDef_656 g M ∘ G) =
        (IsSubmoduleLePred12 g M k).subtype ∘ fun v : s => (v : IsSubmoduleLePred12 g M k) := by
      funext v
      simp only [Function.comp_apply, Submodule.subtype_apply]
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_508 (hhom v), h_step_hyp_25874 v]
    rw [hcomp]
    exact hs.map' _ (Submodule.ker_subtype _)
  have h := card_le_of_mvpoly_poly_lem_40 hK hk G hhom hli
  simp only [Fintype.card_coe] at h
  exact Nat.le_floor h

private lemma finrank_le_of_submodule_lem_8 {V : Submodule ℂ (ℂ × MatrixStruct4 g → ℂ)} {b : ℕ}
    (h : Module.rank ℂ V ≤ b) : FiniteDimensional ℂ V ∧ finrank ℂ V ≤ b :=
  ⟨Module.rank_lt_aleph0_iff.1 (h.trans_lt (Cardinal.natCast_lt_aleph0)),
    Module.finrank_le_of_rank_le h⟩

private def IsSubmoduleAbsLePred10 (g M : ℕ) : ℕ → Submodule ℂ (ℂ × MatrixStruct4 g → ℂ)
  | 0 => IsSubmoduleLePred12 g M 0
  | L + 1 => IsSubmoduleAbsLePred10 g M L ⊔ IsSubmoduleLePred12 g M (L + 1)

private lemma abs_eq_zero_lem_228 {k L : ℕ} (h : k ≤ L) : IsSubmoduleLePred12 g M k ≤ IsSubmoduleAbsLePred10 g M L := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ L ih =>
    rcases Nat.lt_or_ge k (L + 1) with hk | hk
    · exact (ih (by omega)).trans le_sup_left
    · obtain rfl : k = L + 1 := by omega
      exact le_sup_right

private lemma finrank_le_lem_322 {K : ℝ} (hK : IsMvpolyPolyWeightedHomogLePred2 g M K) (hK0 : 0 ≤ K) (L : ℕ) :
    FiniteDimensional ℂ (IsSubmoduleAbsLePred10 g M L) ∧
      (finrank ℂ (IsSubmoduleAbsLePred10 g M L) : ℝ) ≤ 1 + K * (L : ℝ) ^ (g * (g + 1) / 2 + 1) := by
  set n := g * (g + 1) / 2
  induction L with
  | zero =>
    obtain ⟨h1, h2⟩ := finrank_le_of_submodule_lem_8 (matrix_linear_le_lem_2426 (g := g) (M := M))
    refine ⟨h1, ?_⟩
    change (finrank ℂ (IsSubmoduleLePred12 g M 0) : ℝ) ≤ 1 + K * ((0 : ℕ) : ℝ) ^ (n + 1)
    have h3 : (finrank ℂ (IsSubmoduleLePred12 g M 0) : ℝ) ≤ 1 := by exact_mod_cast h2
    simpa using h3
  | succ L ih =>
    obtain ⟨hf, hb⟩ := ih
    obtain ⟨hf', hb'⟩ := finrank_le_of_submodule_lem_8 (matrix_linear_le_lem_1344 hK (k := L + 1) (by omega))
    have hfl := Nat.floor_le (a := K * ((L + 1 : ℕ) : ℝ) ^ n) (by positivity)
    have hsum := Submodule.finrank_add_le_finrank_add_finrank (IsSubmoduleAbsLePred10 g M L)
      (IsSubmoduleLePred12 g M (L + 1))
    refine ⟨Submodule.finiteDimensional_sup _ _, ?_⟩
    change (finrank ℂ ↥(IsSubmoduleAbsLePred10 g M L ⊔ IsSubmoduleLePred12 g M (L + 1)) : ℝ) ≤ _
    have hcast : (finrank ℂ ↥(IsSubmoduleAbsLePred10 g M L ⊔ IsSubmoduleLePred12 g M (L + 1)) : ℝ) ≤
        (finrank ℂ (IsSubmoduleAbsLePred10 g M L) : ℝ) + (finrank ℂ (IsSubmoduleLePred12 g M (L + 1)) : ℝ) := by
      exact_mod_cast hsum
    have h_eq_hyp_4430 : (finrank ℂ (IsSubmoduleLePred12 g M (L + 1)) : ℝ) ≤ K * ((L : ℝ) + 1) ^ n := by
      have h4 : (finrank ℂ (IsSubmoduleLePred12 g M (L + 1)) : ℝ) ≤
          (⌊K * ((L + 1 : ℕ) : ℝ) ^ n⌋₊ : ℝ) := by exact_mod_cast hb'
      push_cast at h4 hfl
      linarith
    have deriv_coeff_nat_deg_le_lem_6 : (L : ℝ) ^ n ≤ ((L : ℝ) + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h5 : K * (L : ℝ) ^ (n + 1) ≤ K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (by positivity)) hK0
    have core_arithmetic_eq_lem_23628 : K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) + K * ((L : ℝ) + 1) ^ n =
        K * ((L : ℝ) + 1) ^ (n + 1) := by ring
    push_cast
    linarith

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_78 {σ : Type*} {w : σ → ℕ}
    {W k : ℕ} (hw : ∀ i, w i ≤ W) (G : MvPolynomial σ ℂ) (hk : W * G.totalDegree < k) :
    weightedHomogeneousComponent w k G = 0 := by
  refine weightedHomogeneousComponent_eq_zero' k G fun d hd => ?_
  have h1 : Finsupp.weight w d ≤ W * d.sum (fun _ e => e) := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_right _ (hw i)
  exact ((h1.trans (Nat.mul_le_mul_left W (le_totalDegree hd))).trans_lt hk).ne

private lemma matrix_linear_mem_of_mvpoly_poly_lem_74 {G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ}
    {L : ℕ} (hL : abelianHeightsDef_282 g * G.totalDegree ≤ L) : mvpolyPolyDef_80 g M G ∈ IsSubmoduleAbsLePred10 g M L := by
  classical
  have hsupp : (Function.support fun k => weightedHomogeneousComponent (polynomialRingsDef_156 g M) k G)
      ⊆ (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h_lt_hyp_880
    exact hk (matrix_linear_eq_zero_of_mvpoly_poly_lem_78 matrix_linear_le_lem_2148 G
      (hL.trans_lt (by omega)))
  have hG := sum_weightedHomogeneousComponent (polynomialRingsDef_156 g M) G
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hG
  rw [← hG, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact abs_eq_zero_lem_228 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    (Submodule.mem_map_of_mem (weightedHomogeneousComponent_mem _ _ _))

theorem matrix_linear_eq_lem_6942 : IsPolynomialRingsEqPred222 := by
  classical
  intro hS g M
  obtain ⟨K₀, hK₀⟩ := hS g M
  set n := g * (g + 1) / 2
  intro q
  by_contra coeff_ne_zero_of_val_lem
  set K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : IsMvpolyPolyWeightedHomogLePred2 g M K := fun k hk s hs hli =>
    (hK₀ k hk s hs hli).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have det_exists_lem_30 : LinearMap.ker ((mvpolyPolyDef_80 g M).comp (aeval q).toLinearMap) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun R hR => ?_
    by_contra h_step_hyp_14068
    refine coeff_ne_zero_of_val_lem ⟨R, h_step_hyp_14068, ?_⟩
    rw [mvpolyPolyIdealDef_92, mem_vanishingIdeal_iff]
    rintro x ⟨τ, hτ, s, rfl⟩
    simpa [mvpolyPolyDef_80, mvpolyPolyDef_974] using congr_fun hR (s, ⟨τ, hτ⟩)
  set D := ∑ j, (q j).totalDegree
  set c := abelianHeightsDef_282 g * ((n + 2) * D) with hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * (c : ℝ) ^ (n + 1) < m :=
    ⟨⌈K * (c : ℝ) ^ (n + 1)⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (K * (c : ℝ) ^ (n + 1))]⟩
  let polynomialRingsDef_1234 : (Fin (n + 2) → Fin (m + 1)) → (Fin (n + 2) →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have h_inj_hyp_258 : Function.Injective polynomialRingsDef_1234 := by
    intro a b hab
    have h := Finsupp.equivFunOnFinite.symm.injective hab
    funext i
    exact Fin.ext (congr_fun h i)
  have hmono : ∀ a, aeval q (monomial (polynomialRingsDef_1234 a) (1 : ℂ)) = ∏ i, q i ^ (a i : ℕ) := by
    intro a
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [polynomialRingsDef_1234]
  have IsPolyCoeffNatDegLePred6 : ∀ a, abelianHeightsDef_282 g * (aeval q (monomial (polynomialRingsDef_1234 a) (1 : ℂ))).totalDegree ≤ c * m := by
    intro a
    rw [hmono]
    have h : (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ (n + 2) * (m * D) := by
      calc (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ ∑ i, (q i ^ (a i : ℕ)).totalDegree :=
            totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin (n + 2), m * D := Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (a i).2)
              (Finset.single_le_sum (fun j _ => Nat.zero_le ((q j).totalDegree))
                (Finset.mem_univ i)))
        _ = (n + 2) * (m * D) := by simp
    calc abelianHeightsDef_282 g * (∏ i, q i ^ (a i : ℕ)).totalDegree
        ≤ abelianHeightsDef_282 g * ((n + 2) * (m * D)) := Nat.mul_le_mul_left _ h
      _ = c * m := by rw [hc]; ring
  obtain ⟨hfin, hbound⟩ := finrank_le_lem_322 hK hK0 (c * m)
  let f : (Fin (n + 2) → Fin (m + 1)) → IsSubmoduleAbsLePred10 g M (c * m) :=
    fun a => ⟨mvpolyPolyDef_80 g M (aeval q (monomial (polynomialRingsDef_1234 a) 1)), matrix_linear_mem_of_mvpoly_poly_lem_74 (IsPolyCoeffNatDegLePred6 a)⟩
  have hli : LinearIndependent ℂ f := by
    refine LinearIndependent.of_comp (IsSubmoduleAbsLePred10 g M (c * m)).subtype ?_
    have h := ((basisMonomials (Fin (n + 2)) ℂ).linearIndependent.comp polynomialRingsDef_1234 h_inj_hyp_258).map' _ det_exists_lem_30
    convert h using 1
    funext a
    simp [f, coe_basisMonomials]
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have h_eq_hyp_6764 : ((m : ℝ) + 1) ^ (n + 2) ≤ 1 + K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at h hbound
    have h' : K * ((c : ℝ) * m) ^ (n + 1) = K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by ring
    linarith
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 : K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right hm (by positivity)
  have h2 : (m : ℝ) ^ (n + 1) ≤ ((m : ℝ) + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h4 : ((m : ℝ) + 1) ^ (n + 2) = (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) + ((m : ℝ) + 1) ^ (n + 1) :=
    by ring
  have h5 : (m : ℝ) * (m : ℝ) ^ (n + 1) ≤ (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left h2 hm0.le
  linarith

end Arithmetic2.AbelianHeights
