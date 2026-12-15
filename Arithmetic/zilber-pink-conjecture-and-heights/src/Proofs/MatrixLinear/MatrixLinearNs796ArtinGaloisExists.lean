import Proofs.ArtinGalois.MatrixLinearNs796CoreArithmeticEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

theorem artin_galois_exists_of_val_lem_6 {k : Type} [Field k] (v : AbsoluteValue k ℝ) {ρ : ℕ} {P : ℝ} {A : (Fin ρ → k) → ℝ → Prop}
    (H : ∀ (r : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, A (r j) (b j)) → v (Matrix.of r).det ≤ P * ∏ j, b j) (h1 : ∀ j, A (fun i => if j = i then 1 else 0) 1)
    (z : Fin ρ) {r : Fin ρ → k} {b : ℝ} (h : A r b) : v (r z) ≤ P * b := by
  have := H (Function.update (fun j i => if j = i then 1 else 0) z r) (Function.update (fun _ => 1) z b) fun j => by
    by_cases e : j = z
    · rw [e, Function.update_self, Function.update_self]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h1 j
  rw [Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_const_one, mul_one] at this
  have e : ((1 : Matrix (Fin ρ) (Fin ρ) k).updateRow z r).det = r z := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  exact e ▸ this
theorem witt_subspace_le_lem_932 {E P a b f : ℝ} {n n' : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P * 1) (hf : f ≤ P * 1) (ha : a ≤ P * max 1 f ^ 2)
    (hb : b ≤ E ^ n) (hn : n ≤ n') : a ≤ E ^ n' * P ^ 3 ∧ b ≤ E ^ n' * P ^ 3 ∧ 1 ≤ E ^ (n' + 1) * P ^ 3 := by
  rw [mul_one] at hP hf
  have core_arithmetic_ne_zero_lem_70 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  refine ⟨ha.trans (le_trans ?_ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hE))),
    (hb.trans (pow_le_pow_right₀ hE hn)).trans (le_mul_of_one_le_right (by positivity) core_arithmetic_ne_zero_lem_70),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) core_arithmetic_ne_zero_lem_70⟩
  rw [pow_succ' P 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hP hf) 2) (by linarith)

namespace ArtinGaloisNs2300
variable {S : ArtinGaloisNs1188} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] {D : ArtinGaloisNs2300 S O C X}
theorem ConvexMeasureSitesNs2.sum_eq_lem_2008 (hD : D.ConvexMeasureSitesNs2) (δ : D.PolynomialRingsNs448) (h : ∀ o b, δ (D.towerBound δ o b) = 0) (χ : X) {c : O → C}
    (hc : ∀ o, D.x o (c o) 0 ≠ 0) : D.absDef_14 δ χ = δ (D.matrixDef_2 δ (D.artin_galois_eq_lem_88 χ c)) - ∑ o, D.e χ o * D.MatrixLinearNs258 δ o (c o) := by
  rw [hD.sum_eq_lem_874 δ χ hc, map_add, map_sum, absDef_14]
  simp only [sumDef_530, hD.core_arithmetic_eq_lem_9840 δ h _ _ (hc _), mul_sub, Finset.sum_sub_distrib]
  ring

theorem ConvexMeasureSitesNs2.convexMeasureDef_712 (hD : D.ConvexMeasureSitesNs2) [Nonempty C] (h0 : CardStruct) (h_step_hyp_46592 : IsArtinGaloisMemPred42) {ρ : ℕ} (matrix_linear_mem_lem_1702 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.PolynomialRingsNs448) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) (J : Fin ρ → O × C) (z : Fin ρ)
    (matrix_eq_zero_lem_168 : ∀ i j, D.towerBound (δ i) (J j).1 (J j).2 = if j = i then 1 else 0) (h_step_hyp_61992 : ∀ o b, D.towerBound (δ z) o b ∈ D.k₀) (χ : X) :
    D.absDef_14 (δ z) χ ∈ D.k₀ := by
  classical
  have lm : ∀ c, matrixLinearDef_1192 S (D.artin_galois_eq_lem_88 χ c) ∈ D.K := fun c => deg_mem_of_nat_deg_lem (φ := Empty.elim) (fun f => f.elim) (.inr (.inl (χ, c)))
  have matrixLinearDef_510 : ∀ c, D.matrixDef_2 (δ z) (D.artin_galois_eq_lem_88 χ c) ∈ D.K := fun c => mul_mem (inv_mem (lm c)) (hK _ _ (lm c))
  choose φ hφ using fun c => hD.rep (matrixLinearDef_510 c)
  have hφ' : ∀ c, matrixLinearDef_1192 S (φ c) ∈ D.K := fun c => (hφ c).symm ▸ matrixLinearDef_510 c
  obtain ⟨d, ω, hd, hω⟩ := hD.abelian_heights_eq_lem_8 δ hK hφ'
  obtain ⟨P, hP⟩ : ∃ P : (O → C) → MvPolynomial (O × Option (Fin 4 × C)) ℚ, ∀ c,
    P c = -∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c o)) := ⟨_, fun _ => rfl⟩
  choose n Q hn using fun c => artin_galois_exists_of_mvpoly_poly_lem_16 (P c)
  let absDef_186 : (O → C) → PolynomialRingsNs1248 S := fun c => d z (.inr (.inr c)) +
    aeval (fun p : O × _ => core_arithmetic_eq_lem_13294 D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2) (P c)
  have hy : ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → matrixLinearDef_1192 S (absDef_186 c) = D.absDef_14 (δ z) χ := fun c hc => by
    rw [hD.sum_eq_lem_2008 _ (fun o b => IsNormNormLePred _ (h_step_hyp_61992 o b)) χ hc, map_add, hd, witt_subspace_eq_of_mvpoly_poly_lem_66, hP, map_neg, map_sum, ← hφ, sub_eq_add_neg]
    refine congrArg (fun y => _ + -y) (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename, MatrixLinearNs258, ← funext (hω z o), ← artin_galois_eq_lem_7654 (matrixLinearDef_1192 S) artin_galois_eq_lem_9798]
    rfl
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have key := hD.use h0 h_step_hyp_46592 matrix_linear_mem_lem_1702 δ hφ' hd hω
    (Sum.elim (fun p : O × _ => core_arithmetic_eq_lem_13294 D.ζ D.u (ω z p.1) D.u p.2) fun q : Finset.univ.biUnion Q => algebraMap ℚ _ q.1) (by
      rintro (⟨o, i⟩ | q)
      · exact artin_galois_prop_lem_2140 (fun z => matrixLinearDef_1192 S z ∈ D.k₀) hD.IsAbelianHeightsLePred24.1 (fun c => ⟨hD.IsAbelianHeightsLePred24.2 c, inv_mem (hD.IsAbelianHeightsLePred24.2 c)⟩)
          (fun b => (hω z o b).symm ▸ h_step_hyp_61992 o b) hD.IsAbelianHeightsLePred24.2 i
      · exact ((matrixLinearDef_1192 S).map_rat_algebraMap q.1).symm ▸ matrix_linear_mem_lem_1694 q.1) 3 (Finset.univ.sup n + 1) (by norm_num) (absDef_186 D.c₀) 1 ?_
  · rwa [map_one, div_one, hy _ c0] at key
  have e1 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → absDef_186 D.c₀ m = absDef_186 c m :=
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => artin_galois_iff_lem_380.1 ((hy _ c0).trans (hy c hc).symm)
  have e2 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, φ c m = ((D.artin_galois_eq_lem_88 χ c)⁻¹ * d z (.inr (.inl (χ, c)))) m :=
    eventually_all.2 fun c => artin_galois_iff_lem_380.1 (by rw [hφ, map_mul, artin_galois_eq_lem_9798, hd]; rfl)
  have matrix_linear_eq_lem_9940 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ j i, ω i (J j).1 (J j).2 m = (if j = i then 1 else 0 : PolynomialRingsNs1248 S) m :=
    eventually_all.2 fun j => eventually_all.2 fun i => artin_galois_iff_lem_380.1 (by rw [hω, matrix_eq_zero_lem_168, apply_ite (matrixLinearDef_1192 S), map_one, map_zero])
  filter_upwards [e1, e2, matrix_linear_eq_lem_9940] with m e1 e2 matrix_linear_eq_lem_9940
  refine ⟨one_ne_zero, fun v c E R hc hE ht H => ?_⟩
  have h1 : ∀ j, MatrixLinearNs2008 v (fun i o e => ω i o e m) (D.lin_indep_exists_lem φ · m) (fun i j => d i j m) c (fun i => if j = i then 1 else 0) 1 :=
    fun j => ⟨le_rfl, .inl ⟨(J j).1, (J j).2, funext fun i => ((matrix_linear_eq_lem_9940 j i).trans (ite_apply _ _ _ _)).symm⟩⟩
  have a1 := artin_galois_exists_of_val_lem_6 v H h1 z (h1 z)
  have a2 := artin_galois_exists_of_val_lem_6 v H h1 z ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := artin_galois_exists_of_val_lem_6 v H h1 z ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨c, rfl, le_rfl⟩)⟩
  have polynomial_rings_le_lem_1128 := hn c (S.k m) v E
    (fun p : O × _ => core_arithmetic_eq_lem_13294 D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2 m) hE
    (fun p => artin_galois_prop_lem_2140 (fun z : PolynomialRingsNs1248 S => v (z m) ≤ E) (ht (.inl (p.1, none)))
      (fun e => ⟨ht (.inl (p.1, some (0, e))), ht (.inl (p.1, some (1, e)))⟩) (fun e => ht (.inl (p.1, some (2, e))))
      (fun c' => ((hc p.1).2 c').trans hE.1) p.2)
    fun q hq => ht (.inr ⟨q, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hq⟩⟩)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := witt_subspace_le_lem_932 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1))
    ((congrArg v (e2 c)).le.trans a2) a3 polynomial_rings_le_lem_1128 (Finset.le_sup (Finset.mem_univ c))
  refine ⟨?_, (map_one v).le.trans polynomial_rings_eq_lem_3516⟩
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, pow_succ', mul_assoc]
  exact hE.add mvpoly_poly_eq_lem_1986 ((congrArg v (witt_subspace_eq_of_mvpoly_poly_lem_66 (Pi.evalRingHom (fun m => S.k m) m) _ _)).le.trans polynomial_rings_eq_lem_4406)

theorem ConvexMeasureSitesNs2.polynomial_rings_prop_lem_452 (hD : D.ConvexMeasureSitesNs2) [Nonempty C] (h0 : CardStruct) (h_step_hyp_46592 : IsArtinGaloisMemPred42) {ρ : ℕ} (matrix_linear_mem_lem_1702 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.PolynomialRingsNs448) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Ω : O × C → Fin ρ → S.G} {L : X → Fin ρ → S.G}
    (h_step_hyp_61992 : ∀ p i, Ω p i = D.towerBound (δ i) p.1 p.2) (hL : ∀ χ i, L χ i = D.matrixDef_2 (δ i) (D.l χ)) (I I' : Fin ρ → (O × C) ⊕ X)
    (h : ∀ j, ((I j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank)) :
    (Matrix.of fun j => Sum.elim Ω L (I j)).det / (Matrix.of fun j => Sum.elim Ω L (I' j)).det ∈ D.k₀ := by
  classical
  obtain ⟨d, ω, hd, hω⟩ := hD.abelian_heights_eq_lem_8 δ hK (φ := Empty.elim) fun f => f.elim
  obtain ⟨𝒟, -, mvpolyPolyDef_950⟩ := hD.mvpolyPolyDef_950
  let rr : (O → C) → (O × C) ⊕ X → Fin ρ → PolynomialRingsNs1248 S := fun c =>
    Sum.elim (fun p i => ω i p.1 p.2) fun χ i => (D.artin_galois_eq_lem_88 χ c)⁻¹ * d i (.inr (.inl (χ, c)))
  have key : ∀ I : Fin ρ → (O × C) ⊕ X, (∀ j : Fin ρ, (j : ℕ) < (Matrix.of Ω).rank → (I j).isLeft = true) →
      (Matrix.of fun j => Sum.elim Ω L (I j)).det ≠ 0 → ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) →
      matrixLinearDef_1192 S (Matrix.of fun j => rr c (I j)).det = (Matrix.of fun j => Sum.elim Ω L (I j)).det := fun I hI coeff_ne_zero_of_val_lem c hc => by
    have r1 : ∀ p, (fun i => matrixLinearDef_1192 S (rr c (.inl p) i)) = Ω p := fun p => funext fun i => (hω i _ _).trans (h_step_hyp_61992 p i).symm
    refine ((matrixLinearDef_1192 S).map_det _).trans (matrix_det_eq_of_finrank_submodule_lem ((Matrix.rank_le_card_width (Matrix.of Ω)).trans (Fintype.card_fin ρ).le) (Submodule.span _ (Set.range Ω))
      (Matrix.rank_eq_finrank_span_row (Matrix.of Ω)).symm _ (fun j i => matrixLinearDef_1192 S (rr c (I j) i)) (fun j hj => ?_)
      (fun j => ?_) coeff_ne_zero_of_val_lem)
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, r1 p⟩
    · rcases I j with p | χ
      · exact (sub_eq_zero.2 (r1 p)).symm ▸ zero_mem _
      · have : (fun i => matrixLinearDef_1192 S (rr c (.inr χ) i)) - L χ =
            ∑ o, ∑ b, (D.e χ o * ((matrixLinearDef_1192 S (D.x o (c o)))⁻¹ * 𝒟 o (c o) b)) • Ω (o, b) := funext fun i => by
          have e : matrixLinearDef_1192 S (rr c (.inr χ) i) = D.matrixDef_2 (δ i) (D.artin_galois_eq_lem_88 χ c) := (map_mul _ _ _).trans (by rw [artin_galois_eq_lem_9798, hd]; rfl)
          rw [Pi.sub_apply, e, hD.sum_eq_lem_874 _ χ hc, hL, add_sub_cancel_left]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_hyp_61992, matrixDef_2, mvpolyPolyDef_950, Finset.mul_sum, mul_assoc]
        exact this.symm ▸ sum_mem fun o _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  by_cases n1 : (Matrix.of fun j => Sum.elim Ω L (I j)).det = 0
  · rw [n1, zero_div]; exact zero_mem _
  by_cases polynomial_rings_not_lem_24 : (Matrix.of fun j => Sum.elim Ω L (I' j)).det = 0
  · rw [polynomial_rings_not_lem_24, div_zero]; exact zero_mem _
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have linear_recurrence_eq_lem_486 := key I (fun j => (h j).1.2) n1
  have linear_recurrence_eq_lem_500 := key I' (fun j => (h j).2.2) polynomial_rings_not_lem_24
  rw [← linear_recurrence_eq_lem_486 _ c0, ← linear_recurrence_eq_lem_500 _ c0]
  refine hD.use h0 h_step_hyp_46592 matrix_linear_mem_lem_1702 δ (fun f => f.elim) hd hω Empty.elim (fun f => f.elim) 1 0 one_pos _ _ ?_
  filter_upwards [tendsto_iff_lem_18.1 ((linear_recurrence_eq_lem_500 _ c0).trans_ne polynomial_rings_not_lem_24),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => artin_galois_iff_lem_380.1 ((linear_recurrence_eq_lem_486 _ c0).trans (linear_recurrence_eq_lem_486 c hc).symm),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => artin_galois_iff_lem_380.1 ((linear_recurrence_eq_lem_500 _ c0).trans (linear_recurrence_eq_lem_500 c hc).symm)]
    with m e0 e1 e2
  refine ⟨e0, fun v c E P hc _ _ H => ?_⟩
  have fin : ∀ I : Fin ρ → (O × C) ⊕ X, v ((Matrix.of fun j => rr c (I j)).det m) ≤ E ^ 0 * P ^ 1 := fun I => by
    refine (congrArg v ((Pi.evalRingHom (fun m => S.k m) m).map_det _)).le.trans
      ((H (fun j i => rr c (I j) i m) (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp))
    rcases I j with p | χ
    · exact .inl ⟨p.1, p.2, rfl⟩
    · exact .inr (.inl ⟨χ, rfl⟩)
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, e2 c fun o => hD.nz _ _ _ _ (hc o).1]
  exact ⟨fin I, fin I'⟩

theorem ConvexMeasureSitesNs2.matrix_linear_prop_of_matrix_lem (hD : D.ConvexMeasureSitesNs2) [Nonempty C] (h0 : CardStruct) (h_step_hyp_46592 : IsArtinGaloisMemPred42) (matrix_linear_dvd_of_ideal_prime_lem : MatrixDetStruct24) :
    ∃ δ : D.PolynomialRingsNs448, (∃ j, δ (D.gen j) ≠ 0) ∧ (∀ o b, δ (D.towerBound δ o b) = 0) ∧ ∀ χ, δ (D.absDef_14 δ χ) = 0 := by
  classical
  obtain ⟨ρ, I, δ, tr, hI, hK, hz⟩ := matrix_linear_eq_of_mvpoly_poly_lem (F := D.k₀) D.gen
  have hρ : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    obtain ⟨p | χ, h⟩ := hD.pos
    · exact h (hD.alg _ (hz e (.inl p)))
    · exact h (hD.alg _ (hz e (.inr χ)))
  obtain ⟨𝒟, ideal_zmod_eventually_lem, mvpolyPolyDef_950⟩ := hD.mvpolyPolyDef_950
  obtain ⟨Ω, h_step_hyp_61992⟩ : ∃ Ω : O × C → Fin ρ → S.G, ∀ p i, Ω p i = D.towerBound (δ i) p.1 p.2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : X → Fin ρ → S.G, ∀ χ i, L χ i = D.matrixDef_2 (δ i) (D.l χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨IsCoreArithmeticLtPred24, hcb⟩ : ∃ IsCoreArithmeticLtPred24 : (Fin ρ → S.G) → D.PolynomialRingsNs448, ∀ x a, IsCoreArithmeticLtPred24 x a = (fun i => δ i a) ⬝ᵥ x := ⟨_, fun x => sum_eq_of_has_deriv_lem x δ⟩
  have matrix_linear_le_lem_2040 : ∀ x o b, D.towerBound (IsCoreArithmeticLtPred24 x) o b = Ω (o, b) ⬝ᵥ x := fun x o b => by
    simp only [towerBound, hcb, dotProduct, h_step_hyp_61992, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have polynomial_rings_le_lem_1078 : ∀ x χ, D.matrixDef_2 (IsCoreArithmeticLtPred24 x) (D.l χ) = L χ ⬝ᵥ x := fun x χ => by
    simp only [matrixDef_2, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have inj : ∀ x, (∀ j, IsCoreArithmeticLtPred24 x (D.gen j) = 0) → x = 0 := fun x h => funext fun j => by
    have := h (I j)
    rw [hcb] at this
    simpa [dotProduct, hI] using this
  have core_arithmetic_le_lem_1400 : ∀ δ : D.PolynomialRingsNs448, (∀ o b, D.towerBound δ o b = 0) → ∀ o c, δ (matrixLinearDef_1192 S (D.x o c)) = 0 := fun δ h o c => by
    simp only [mvpolyPolyDef_950, h, mul_zero, Finset.sum_const_zero]
  have core_arithmetic_le_lem_2942 : ∀ δ : D.PolynomialRingsNs448, (∀ o c, δ (matrixLinearDef_1192 S (D.x o c)) = 0) → ∀ o b, D.towerBound δ o b = 0 := fun δ h o b => by
    simp only [towerBound, h, mul_zero, Finset.sum_const_zero]
  have rk : (Matrix.of (Sum.elim Ω L)).rank = ρ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x ?_),
      Module.finrank_fin_fun]
    rintro (p | χ)
    · exact core_arithmetic_le_lem_1400 _ (fun o b => (matrix_linear_le_lem_2040 x o b).trans (congrFun hx (.inl (o, b)))) _ _
    · exact (mul_eq_zero.1 ((polynomial_rings_le_lem_1078 x χ).trans (congrFun hx (.inr χ)))).resolve_left
        (inv_ne_zero (tendsto_iff_lem_18.2 (.of_forall (hD.artin_galois_eq_lem_7742 χ))))
  obtain ⟨x, x0, x1, core_arithmetic_le_lem_5742⟩ | ⟨Y, J, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_dvd_of_ideal_prime_lem S.G D.k₀ ρ _ _ _ Ω L rfl rk hρ (hD.polynomial_rings_prop_lem_452 h0 h_step_hyp_46592 tr δ hK h_step_hyp_61992 hL)
  · have a1 : ∀ o b, D.towerBound (IsCoreArithmeticLtPred24 x) o b = 0 := fun o b => (matrix_linear_le_lem_2040 x o b).trans (x1 _)
    refine ⟨IsCoreArithmeticLtPred24 x, not_forall.1 fun h => x0 (inj x h), fun o b => by rw [a1, map_zero], fun χ => ?_⟩
    rw [absDef_14, polynomial_rings_le_lem_1078, IsNormNormLePred _ (core_arithmetic_le_lem_5742 χ), zero_sub, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [sumDef_530, MatrixLinearNs258, matrix_linear_eq_zero_of_det_lem _ _ (artin_galois_prop_lem_2140 (fun z => IsCoreArithmeticLtPred24 x z = 0) (IsNormNormLePred _ hD.IsAbelianHeightsLePred24.1)
      (fun c => ⟨IsNormNormLePred _ (hD.IsAbelianHeightsLePred24.2 c), IsNormNormLePred _ (inv_mem (hD.IsAbelianHeightsLePred24.2 c))⟩) (fun b => by rw [a1, map_zero]) fun c => by
        rw [artin_galois_eq_lem_10302, Derivation.leibniz_div, core_arithmetic_le_lem_1400 _ a1, core_arithmetic_le_lem_1400 _ a1, smul_zero, smul_zero, sub_zero, smul_zero])
      fun q => IsNormNormLePred _ (matrix_linear_mem_lem_1694 q), mul_zero]
  · have a1 : ∀ i o b, D.towerBound (IsCoreArithmeticLtPred24 fun j => Y j i) o b ∈ D.k₀ := fun i o b => (matrix_linear_le_lem_2040 _ o b).symm ▸ y2 (o, b) i
    have a2 : ∀ i j, D.towerBound (IsCoreArithmeticLtPred24 fun j => Y j i) (J j).1 (J j).2 = if j = i then 1 else 0 := fun i j =>
      (matrix_linear_le_lem_2040 _ _ _).trans (congrFun (congrFun core_arithmetic_le_lem_1694 j) i)
    have a3 : ∀ i j, Y j i ∈ D.K := fun i => IsSubmoduleMatrixMatrixIffPred D.K (fun (p : O × C) i => δ i (matrixLinearDef_1192 S (D.x p.1 p.2)))
      (fun p i => hK i _ (matrix_linear_eventually_of_ideal_lem (.inl p))) (fun x hx => by
        have : (Matrix.of fun j => Ω (J j)) *ᵥ x = 0 := funext fun j =>
          (matrix_linear_le_lem_2040 x _ _).symm.trans (core_arithmetic_le_lem_2942 _ (fun o c => (hcb x _).trans (hx (o, c))) _ _)
        rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.1 core_arithmetic_le_lem_1694, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero])
      (fun j => Y j i) fun p => by
        rw [← hcb, mvpolyPolyDef_950]
        exact sum_mem fun b _ => mul_mem (ideal_zmod_eventually_lem _ _ _) (D.K.algebraMap_mem ⟨_, a1 i _ b⟩)
    refine ⟨IsCoreArithmeticLtPred24 fun j => Y j ⟨0, hρ⟩, not_forall.1 fun h => ?_, fun o b => IsNormNormLePred _ (a1 _ o b), fun χ => IsNormNormLePred _
      (hD.convexMeasureDef_712 h0 h_step_hyp_46592 tr (fun i => IsCoreArithmeticLtPred24 fun j => Y j i) (fun i a ha => ?_) J ⟨0, hρ⟩ a2 (a1 _) χ)⟩
    · have := a2 ⟨0, hρ⟩ ⟨0, hρ⟩
      rw [core_arithmetic_le_lem_2942 _ fun o c => h (.inl (o, c)), if_pos rfl] at this
      exact zero_ne_one this
    · rw [hcb]
      exact sum_mem fun j _ => mul_mem (hK j a ha) (a3 i j)
end ArtinGaloisNs2300

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
