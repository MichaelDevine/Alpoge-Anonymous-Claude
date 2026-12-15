import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.WittSubspace.ArtinGaloisNs2688CoreArithmeticNs3798
import Proofs.MatrixLinear.MatrixLinearNs878DetCardMem
import Proofs.PolynomialRings.MatrixLinearNs352Mono
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm
open Fintype (card)
namespace ProjectiveVarieties.E
namespace ArtinGaloisNs2688
open MatrixLinearNs878 (idealIdealDef sumDef_8 absMeasurableDef)
attribute [local irreducible] IsMatrixSumEqPred
variable {s N d e : ℕ} (c : ℕ) (ζ : Fin e → ConvexMeasureNs106 s N → Fin (d + 1))
def sum_eq_lem_1946 (d : ℕ) : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N) → ℕ := Sum.elim (fun _ => d) fun _ => c * (d - 1)
section
variable {A B : Type} [CommRing A] [CommRing B] (F : PolynomialRingsNs1434 s N A)
def prod_eq_lem_6 : Matrix (Fin N × Fin N) (Fin e) A := .of fun r t => eval (fun q => ((ζ t q : ℕ) : A)) (absMeasurableDef F r)
def mvpoly_poly_lin_indep_le_lem := sumDef_8 c fun t => idealIdealDef F fun q => ((ζ t q : ℕ) : A)
theorem combinatorics_graph_exists_lem_4 (ψ : A →+* B) : prod_eq_lem_6 ζ (map ψ F) = (prod_eq_lem_6 ζ F).map ψ ∧ ∀ n, matrixCoeffSumDef (mvpoly_poly_lin_indep_le_lem c ζ (map ψ F)) n e = (matrixCoeffSumDef (mvpoly_poly_lin_indep_le_lem c ζ F) n e).map ψ := by
  have z : ∀ t, (ψ ∘ fun q => ((ζ t q : ℕ) : A)) = fun q => ((ζ t q : ℕ) : B) := fun t => funext fun q => map_natCast ψ _
  refine ⟨Matrix.ext fun r t => ?_, fun n => Matrix.ext fun α p => ?_⟩
  · rw [Matrix.map_apply, prod_eq_lem_6, prod_eq_lem_6, Matrix.of_apply, Matrix.of_apply, ← MatrixLinearNs878.matrix_deriv_sum_iff_lem, z]
  · simp only [Matrix.map_apply, matrixCoeffSumDef, Matrix.of_apply, mvpoly_poly_lin_indep_le_lem, ← coeff_map, map_mul, map_monomial, map_one, MatrixLinearNs878.abs_eq_lem_1280, MatrixLinearNs878.mvpoly_poly_abs_eq_lem_16, z]
variable {F}
theorem hom (o : CoreArithmeticNs14) (h : IsSuppSubsetPred d F) (j) : (mvpoly_poly_lin_indep_le_lem c ζ F j).IsHomogeneous (sum_eq_lem_1946 c d j) := by
  have a : ∀ z, (idealIdealDef F z).IsHomogeneous d := fun z => (mem_homogeneousSubmodule d _).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
    (mem_homogeneousSubmodule d _).2 (((o.mvpoly_poly_log_height_le_lem_8 s N d).2 A F h).1 β)) (MatrixLinearNs878.submodule_mem_lem_52 h z))
  obtain j | j := j
  · rw [mvpoly_poly_lin_indep_le_lem, sumDef_8, sum_eq_lem_1946, Sum.elim_inl, Sum.elim_inl]
    exact a _
  · rw [mvpoly_poly_lin_indep_le_lem, sumDef_8, sum_eq_lem_1946, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c (fun _ => a _) _ _
end
section
variable {k : Type} [Field k] {F : PolynomialRingsNs1434 s N k} (matrixLinearDef_1292 : CoreArithmeticNs2422) (mvpoly_poly_ideal_mem_lem_34 : ζ.Surjective) (linear_recurrence_eq_lem_96 : (d.factorial : k) ≠ 0) (h : IsSuppSubsetPred d F)
include matrixLinearDef_1292 mvpoly_poly_ideal_mem_lem_34 linear_recurrence_eq_lem_96 h
theorem sum_eq_zero_of_det_lem {I : _} (n : (matrixDerivCoeffDef_2 I F).det ≠ 0) (y : Fin N × Fin N → k) (z : ∀ t, ∑ r, prod_eq_lem_6 ζ F r t * y r = 0) : y = 0 := by
  have e : derivSumMatrixDef (.of fun i j => y (i, j)) F = ∑ r : Fin N × Fin N, C (y r) * absMeasurableDef F r := by
    simp only [derivSumMatrixDef, absMeasurableDef, Finset.mul_sum, ← Fintype.sum_prod_type', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have q := (matrixLinearDef_1292 s N d k _ linear_recurrence_eq_lem_96 (matrix_linear_eq_zero_lem_420 h (.of fun i j => y (i, j)))).1 (mvpoly_poly_ideal_mem_lem_34.forall.2 fun t => by
    simp only [e, map_sum, map_mul, eval_C, mul_comm (y _)]
    exact z t)
  exact Matrix.eq_zero_of_mulVec_eq_zero n (funext fun r => (SchemesCurvesNs650.co (.of fun i j => y (i, j)) F I r).symm.trans (by rw [q]; rfl))
theorem submodule_mem_lem_352 (r : ConvexMeasureNs60 c (mvpoly_poly_log_height_le_lem_8 d F)) (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K) : ¬ ArtinGaloisNs2186 (gen (mvpoly_poly_lin_indep_le_lem c ζ F)) φ x := fun o => by
  have a : ∀ β, mvpoly_poly_log_height_le_lem_8 d F β ∈ Submodule.span k (Set.range fun t => idealIdealDef F fun q => ((ζ t q : ℕ) : k)) := fun β =>
    Submodule.span_mono (Set.range_subset_iff.2 (mvpoly_poly_ideal_mem_lem_34.forall.2 fun t => Set.mem_range.2 ⟨t, by rw [artinGaloisDef_450, idealIdealDef]⟩)) ((matrixLinearDef_1292 s N d k F linear_recurrence_eq_lem_96 h).2 β)
  choose w hw using fun β => (Submodule.mem_span_range_iff_exists_fun k).1 (a β)
  have m : ∀ j, mvpoly_poly_lin_indep_le_lem c ζ F j ∈ gen (mvpoly_poly_lin_indep_le_lem c ζ F) := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ι, κ, n⟩ := r K φ x ⟨o.1, fun f hf => o.2 f ((Ideal.span_le.2 (Set.range_subset_iff.2 fun β => hw β ▸
    sum_mem fun t _ => Submodule.smul_of_tower_mem _ _ (m (.inl t))) : _ ≤ gen (mvpoly_poly_lin_indep_le_lem c ζ F)) hf)⟩
  have := MatrixLinearNs878.det_card_mem_of_submodule_matrix_lem (gen (mvpoly_poly_lin_indep_le_lem c ζ F)) (fun a t => C (w (ι a) t)) (fun t b => pderiv (κ b) (idealIdealDef F fun q => ((ζ t q : ℕ) : k))) fun ι => m (.inr (ι, κ))
  simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
  exact n (o.2 _ this)
end
theorem card_prod_le_lem_38 {K : Type} [Field K] {F : PolynomialRingsNs1434 s N K} {b u : ℕ} {T : ℝ} (t : 2 ≤ T) (h : WittSubspaceNs304 b T u F) (u1 : 1 ≤ u) (a1 : card (ConvexMeasureNs106 s N) ≤ u) (a2 : c ≤ u) (a3 : c.factorial ≤ u)
    (polynomial_rings_le_lem_1128 : d ≤ u) (polynomial_rings_le_lem_1056 : s + 1 ≤ u) (polynomial_rings_exists_lem_148 : e ≤ u) : (∀ r j, CoreArithmeticNs3798 b T (24 * u ^ 4) (prod_eq_lem_6 ζ F r j)) ∧ ∀ α p, CoreArithmeticNs3798 b T (24 * u ^ 4) (matrixCoeffSumDef (mvpoly_poly_lin_indep_le_lem c ζ F) (fun j => e - sum_eq_lem_1946 c d j) e α p) := by
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := coreArithmeticDef_72 u1 a1 a2 a3
  have z : ∀ j q, CoreArithmeticNs3798 b T u ((ζ j q : ℕ) : K) := fun j q => CoreArithmeticNs3798.polynomial_rings_eq_of_mvpoly_poly_lem_4 t ((ζ j q).is_le.trans polynomial_rings_le_lem_1128)
  have l := fun j => h.core_arithmetic_prop_lem_12 t (m := u) (G := fun q => if q.1 = 0 then X q.2 else C ((ζ j q : ℕ) : K)) fun q => by
    split_ifs
    exacts [WittSubspaceNs304.X t _ u1, WittSubspaceNs304.prod_eq_lem_2 (α := 0) (fun _ => Nat.zero_le _) (z j q)]
  have l' : ∀ j, WittSubspaceNs304 b T (11 * u ^ 4) (mvpoly_poly_lin_indep_le_lem c ζ F j) := Sum.forall.2 ⟨fun j => (l j).up t p2, fun j => (WittSubspaceNs304.det t fun i m => (l (j.1 i)).deriv_sum_eq_of_coeff_lem t (j.2 m)).up t core_arithmetic_ne_zero_lem_70⟩
  exact ⟨fun r j => ((WittSubspaceNs304.core_arithmetic_prop_lem_8 t (m := u) (((Fintype.card_fin _).trans_le polynomial_rings_le_lem_1056).trans Nat.lt_two_pow_self.le) fun i => (WittSubspaceNs304.X t _ u1).mul (h.deriv_sum_eq_of_coeff_lem t _)).ev t (z j)).up t matrix_linear_le_lem_512,
    fun α p => (((WittSubspaceNs304.prod_eq_lem_2 (k := u) (fun v => (coeff_deg_sum_le_lem p.2 v).trans ((Nat.sub_le _ _).trans polynomial_rings_exists_lem_148)) (CoreArithmeticNs3798.mvpoly_poly_eq_lem t)).mul (l' p.1)).coeff_eq_lem_6 t _).up t (by omega)⟩
theorem computable_eq_lem_48 (k : IsComputableEqPred14) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : ∃ c, Computable c ∧ ∀ σ, ∃ e u p m, e = f (σ * σ + σ) + (σ + 1) ^ (σ * σ + σ) + (σ * σ + σ) ∧
    u = e + σ.factorial ∧ p = (e + 1) ^ σ ∧ m = e + e + p + (e + p * p) * p ∧ c σ = g m * (1 + 1) + (0 + (u * (24 * u ^ 4) + 1)) + 1 + (e + e + 1 + m * m + m * m) := by
  have add := fun {f g} a b => ((k f g).2 a b).1
  have mul := fun {f g} a b => ((k f g).2 a b).2.1
  have pow := fun {f g} a b => ((k f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have n := @Computable.const ℕ ℕ _ _
  have a := add (mul i i) i
  have e := add (add (hf.comp a) (pow (add i (n 1)) a)) a
  have u := add e ((k _ _).2 i i).2.2.2
  have p := pow (add e (n 1)) i
  have m := add (add (add e e) p) (mul (add e (mul p p)) p)
  exact ⟨_, add (add (add (mul (hg.comp m) (n (1 + 1))) (add (n 0) (add (mul u (mul (n 24) (pow u (n 4)))) (n 1)))) (n 1))
    (add (add (add (add e e) (n 1)) (mul m m)) (mul m m)), fun σ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
end ArtinGaloisNs2688
open ArtinGaloisNs2688 in
theorem matrix_linear_eq_lem_7186 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisLePred66 → IsDiscrFinrankMatrixExistsPred6 → CoreArithmeticNs2422 → IsDiscrFinrankCoeffExistsPred := by
  rintro o polynomial_rings_exists_lem_684 ⟨f, hf, combinatoricsGraphDef_40⟩ ⟨g, hg, matrixLinearDef_1370⟩ matrixLinearDef_1292
  obtain ⟨C₀, hC, k⟩ := computable_eq_lem_48 polynomial_rings_exists_lem_684.val_fld_2690 hf hg
  refine ⟨C₀, hC, fun σ s N n d a b K _ _ F sz _ polynomial_rings_eq_lem_2166 M H M0 H1 sF go => ?_⟩
  obtain ⟨e, u, p, m, he, hu, hp, hm, hc⟩ := k σ
  have cN : N - (n + 1) ≤ σ := by omega
  generalize N - (n + 1) = c at go cN ⊢
  generalize C₀ σ = C' at hc ⊢
  have v1 : card (ConvexMeasureNs106 s N) ≤ σ * σ + σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← add_one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v2 : (d + 1) ^ card (ConvexMeasureNs106 s N) ≤ (σ + 1) ^ (σ * σ + σ) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) v1)
  have v3 : 0 < (σ + 1) ^ (σ * σ + σ) := by positivity
  have matrix_linear_le_lem_1238 : c.factorial ≤ σ.factorial := Nat.factorial_le cN
  have primeSpectrumIdealPrimeDef_4 : ∀ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), sum_eq_lem_1946 c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul cN (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have h_step_hyp_39770 : ∀ x ≤ e, card (CoreArithmeticNs2062 N x) ≤ p := fun x a => (mvpolyPolySuppDef_10 _ fun α h => coeff_deg_sum_le_lem ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have h_step_hyp_6034 : ∀ α ∈ F.support, ∀ v, α v ≤ d := fun α h v =>
    (Finset.single_le_sum (f := fun i => α (v.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)).trans_eq (SchemesCurvesNs650.sum_iff_lem_82.1 (polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420 h) v.1)
  have h_eq_hyp_2184 := (mvpolyPolySuppDef_10 _ h_step_hyp_6034).trans v2
  have abelianHeightsDef_260 : card (Fin N × Fin N) + card (Fin e) ≤ m := by
    have : N * N ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have complexAnalyticDef_38 : card (CoreArithmeticNs2062 N e) + card (Σ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), CoreArithmeticNs2062 N (e - sum_eq_lem_1946 c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((h_step_hyp_39770 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h_step_hyp_39770 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add le_rfl (Nat.mul_le_mul (v6 _ (by omega) _ cN) (v6 _ (by omega) _ cN))
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := ConvexMeasureNs106 s N → Fin (d + 1)) (β := Fin e) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨ζ, mvpoly_poly_ideal_mem_lem_34⟩ : ∃ ζ : Fin e → ConvexMeasureNs106 s N → Fin (d + 1), ζ.Surjective := ⟨_, Function.invFun_surjective ε.injective⟩
  obtain ⟨t, β, matrix_linear_eq_lem_4104, matrixLinearDef_164, ex⟩ := ArtinGaloisStruct12 (u := u) H1 (by omega) (by omega) (fun α h v => (h_step_hyp_6034 α h v).trans (by omega)) sF
  obtain ⟨s1, s2⟩ := card_prod_le_lem_38 c ζ t ex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have un : ∀ O : ValuationSubring K, O.valuation ((M * d.factorial : ℕ) : K) = 1 → O.valuation (M : K) = 1 ∧ (d.factorial : IsLocalRing.ResidueField O) ≠ 0 := fun O h => by
    have q : IsUnit ((M : O) * (d.factorial : O)) := (O.valuation_eq_one_iff _).2 (by simpa using h)
    exact ⟨by simpa using (O.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left q), by simpa using ((isUnit_of_mul_isUnit_right q).map (IsLocalRing.residue O)).ne_zero⟩
  have mu : ∀ (O : ValuationSubring K) (F₀ : PolynomialRingsNs1434 s N O), map O.subtype F₀ = F → IsSuppSubsetPred d (map (IsLocalRing.residue O) F₀) := fun O F₀ q =>
    (support_map_subset _ _).trans ((support_map_of_injective F₀ O.subtype_injective).ge.trans (q ▸ polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420 :))
  have T1 : 1 ≤ ((2 * H) ^ u) ^ (24 * u ^ 4) := one_le_pow₀ (by linarith)
  have MatrixLinearNs328 := Nat.mul_pos M0 d.factorial_pos
  obtain ⟨B₁, e1, r1⟩ := matrixLinearDef_1370 m _ _ K (prod_eq_lem_6 ζ F) _ _ abelianHeightsDef_260 MatrixLinearNs328 T1 (fun i j => (s1 i j).size matrix_linear_eq_lem_4104 matrixLinearDef_164) fun O h => by
    obtain ⟨F₀, q, -, I, n⟩ := go O (un O h).1
    rw [← q, (combinatorics_graph_exists_lem_4 c ζ F₀ _).1]
    refine IsTensorLiouvilleLtPred O _ ?_
    rw [← (combinatorics_graph_exists_lem_4 c ζ F₀ _).1]
    refine sum_eq_zero_of_det_lem ζ matrixLinearDef_1292 mvpoly_poly_ideal_mem_lem_34 (un O h).2 (mu O F₀ q) (I := I) ?_
    rw [((o.matrixSumMatrixDef_20 s N O F₀).2.2.2.2.2.1 _ _).2.2.1]
    exact (RingHom.map_det _ _).symm.trans_ne (n.map (IsLocalRing.residue O)).ne_zero
  obtain ⟨B₂, e2, r2⟩ := matrixLinearDef_1370 m _ _ K (matrixCoeffSumDef (mvpoly_poly_lin_indep_le_lem c ζ F) (fun j => e - sum_eq_lem_1946 c d j) e) _ _ complexAnalyticDef_38 MatrixLinearNs328 T1 (fun i j => (s2 i j).size matrix_linear_eq_lem_4104 matrixLinearDef_164) fun O h => by
    obtain ⟨F₀, q, rk, -⟩ := go O (un O h).1
    rw [← q, (combinatorics_graph_exists_lem_4 c ζ F₀ _).2]
    refine IsTensorLiouvilleLtPred O _ ?_
    rw [← (combinatorics_graph_exists_lem_4 c ζ F₀ _).2]
    have hm := hom c ζ o (mu O F₀ q)
    obtain ⟨⟨τ, -, hτ⟩, -⟩ := o.mvpoly_poly_log_height_le_lem_8 s N d
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    rw [show complexAnalyticDef_134 (IsLocalRing.residue O) (mvpoly_poly_log_height_le_lem_8 d F₀) = mvpoly_poly_log_height_le_lem_8 d (map (IsLocalRing.residue O) F₀) from funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [complexAnalyticDef_134, hτ, coeff_map, coeff_map, hτ]] at rk
    exact witt_subspace_eq_zero_of_sum_lem_4 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (combinatoricsGraphDef_40 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, primeSpectrumIdealPrimeDef_4 j⟩) (submodule_mem_lem_352 c ζ matrixLinearDef_1292 mvpoly_poly_ideal_mem_lem_34 (un O h).2 (mu O F₀ q) rk) e (by omega) _
      (isHomogeneous_monomial _ (mvpolyPolyDef_182.1 α.2))) e (isHomogeneous_monomial _ (mvpolyPolyDef_182.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_eq_zero_lem_982 (c := C') (Sum.elim (Sum.elim (fun α : F.support => F.coeff α) fun i : Fin (d + 1) => ((i : ℕ) : K))
    (Sum.elim (Function.uncurry B₁) (Function.uncurry B₂))) (by
      have x1 := Nat.mul_le_mul (le_add_self.trans abelianHeightsDef_260) (le_self_add.trans abelianHeightsDef_260)
      have core_arithmetic_le_lem_5742 := Nat.mul_le_mul (le_add_self.trans complexAnalyticDef_38) (le_self_add.trans complexAnalyticDef_38)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin (d + 1)]
      omega)
  refine ⟨e, by omega, y, ⟨fun α => or_iff_not_imp_left.2 fun q => core_arithmetic_le_lem_1694 (.inl (.inl ⟨α, mem_support_iff.2 q⟩)), fun t q => ((ζ t q : ℕ) : K), fun r t => B₁ t r,
    fun t => ⟨fun q => .inr (core_arithmetic_le_lem_1694 (.inl (.inr (ζ t q)))), fun r => .inr (core_arithmetic_le_lem_1694 (.inr (.inl (t, r))))⟩, MatrixLinearNs878.matrix_sum_iff_lem.2 fun r r' => ?_, fun l => ⟨_, fun j => ⟨(coeff_sum_mem_lem_80 _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (coeff_deg_sum_mem_lem _ γ).imp_right fun ⟨β, q⟩ => q ▸ core_arithmetic_le_lem_1694 (.inr (.inr (⟨j, β⟩, _)))⟩, X_pow_eq_monomial.trans (IsSubmoduleMatrixMatrixIffPred _ _ (fun j => ⟨hom c ζ o polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420 j,
        Nat.sub_add_cancel ((primeSpectrumIdealPrimeDef_4 j).trans (by omega))⟩) e2 ⟨.single l e, mvpolyPolyDef_182.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun i => ?_⟩
  · simpa only [Matrix.mul_apply, Matrix.one_apply, prod_eq_lem_6, Matrix.of_apply, mul_comm, eq_comm] using congrFun (congrFun e1 r') r
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  generalize |(discr K : ℝ)| = D at r1 r2 D1 ⊢
  have CoreArithmeticNs3954 := one_le_mul_of_one_le_of_one_le H1 D1
  have G2 := one_le_mul_of_one_le_of_one_le T1 D1
  have ArtinGaloisNs2546 := le_mul_of_one_le_right (zero_le_one.trans H1) D1
  have ArtinGaloisNs678 := le_mul_of_one_le_left (zero_le_one.trans D1) H1
  have R : 1 ≤ finrank ℚ K := finrank_pos
  have l1 : ((2 * H) ^ u) ^ (24 * u ^ 4) * D ≤ IsMvpolyPolyCardExistsPred10 (0 + (u * (24 * u ^ 4) + 1)) (finrank ℚ K) (H * D) := by
    refine le_trans ?_ (polynomial_rings_exists_lem_684.val_fld_5762 0 0 _ 0 _ _ 0 R CoreArithmeticNs3954).2.2.2.2.1
    rw [IsMvpolyPolyCardExistsPred10, pow_zero, pow_one, ← pow_mul, pow_succ (2 * (H * D))]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith) (by positivity)
  have sqrtNormIntegralDef := (((polynomial_rings_exists_lem_684.val_fld_5762 (g m) _ _ _ 0 _ _ R G2).2.2.1 le_rfl le_rfl l1).trans ((polynomial_rings_exists_lem_684.val_fld_5762 (g m) _ _ _ 1 _ 0 R CoreArithmeticNs3954).2.2.2.2.2.2.1 (one_mul _).ge).1).trans
    ((polynomial_rings_exists_lem_684.val_fld_5762 _ C' _ _ 0 _ _ R CoreArithmeticNs3954).2.2.1 (by omega) le_rfl le_rfl)
  have core_arithmetic_le_lem_1308 := ((le_mul_of_one_le_right (zero_le_one.trans T1) D1).trans (polynomial_rings_exists_lem_684.val_fld_5762 (g m) 0 _ 0 0 _ 0 R G2).1).trans sqrtNormIntegralDef
  have core_arithmetic_le_lem_2090 := (coreArithmeticDef_72 (u := u) (by omega) le_rfl le_rfl le_rfl).1
  have mvpoly_poly_eq_lem_1152 : ∀ j ≤ d, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 C' (finrank ℚ K) (H * D)) (j : K) ∧ MatrixLinearNs2764 (M * d.factorial) fun O : ValuationSubring K => (j : K) ∈ O := fun j h =>
    ⟨MatrixLinearNs352.mono ((CoreArithmeticNs3798.polynomial_rings_eq_of_mvpoly_poly_lem_4 t (by omega)).size matrix_linear_eq_lem_4104 matrixLinearDef_164) core_arithmetic_le_lem_1308, fun O _ => natCast_mem O j⟩
  obtain q | ⟨(α | j) | x | x, q⟩ := y2 i
  · rw [q, ← Nat.cast_zero]
    exact mvpoly_poly_eq_lem_1152 0 d.zero_le
  all_goals rw [← q]
  · exact ⟨MatrixLinearNs352.mono (sF α) (ArtinGaloisNs2546.trans (polynomial_rings_exists_lem_684.val_fld_5762 C' 0 _ 0 0 _ 0 R CoreArithmeticNs3954).1), fun O h => (go O (un O h).1).elim fun F₀ x =>
      Set.mem_of_eq_of_mem ((congrArg (·.coeff α.1) x.1).symm.trans (coeff_map _ _ _)) (F₀.coeff α.1).2⟩
  · exact mvpoly_poly_eq_lem_1152 j j.is_le
  · exact ⟨MatrixLinearNs352.mono (r1 _ _).1 sqrtNormIntegralDef, (r1 _ _).2⟩
  · exact ⟨MatrixLinearNs352.mono (r2 _ _).1 sqrtNormIntegralDef, (r2 _ _).2⟩
end ProjectiveVarieties.E
