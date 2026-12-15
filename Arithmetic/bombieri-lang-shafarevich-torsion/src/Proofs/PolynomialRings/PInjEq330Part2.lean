import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.MatrixLinear.PMatrixLinearEqPart3
import Proofs.MatrixLinear.PolynomialRingsNs596MkPlacedTensor
import Proofs.PolynomialRings.PolynomialRingsNs596CoreArithmetic12

set_option autoImplicit false
namespace MatrixLinearNs2554.P
end MatrixLinearNs2554.P
namespace CoreArithmeticNs1970.P
open MatrixLinearNs2554 MatrixLinearNs2554.P MatrixLinearNs2554.P.PolynomialRingsNs596
variable [MatrixLinearNs16]
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs Matrix MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm
open Fintype (card)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
noncomputable section
namespace PolynomialRingsNs596
variable {L τ τ' : Type} [Field L] {g : ℕ}
theorem inj_eq_lem_330 {k : Type} [Field k] [Algebra k L] {y : τ → L} {a : L} {g' : ℕ} (h : ComplexAnalyticNs58 k g y a) (l : g ≤ g') : ComplexAnalyticNs58 k g' y a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩
theorem polynomial_rings_prop_of_inj_lem_58 {k : Type} [Field k] [Algebra k L] {y : τ → L} {y' : τ' → L} {a : L} (f : τ → τ') (i : f.Injective) (e : ∀ t, y' (f t) = y t)
    (h : ComplexAnalyticNs58 k g y a) : ComplexAnalyticNs58 k g y' a :=
  let ⟨_, p, d, z⟩ := h
  (mvpoly_poly_tot_deg_ne_zero_lem_16 i e p z).imp fun _ u => ⟨u.1, u.2.1.trans d, u.2.2⟩
theorem polynomial_rings_eq_lem_2280 [CharZero L] {y : τ → L} {a : L} (h : AlgOfSize g y a) : ComplexAnalyticNs58 ℚ g y a :=
  let ⟨P, p, b, z⟩ := h
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) P, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 p,
    (Finset.sup_mono (support_map_subset _ _)).trans b.1, (MvPolynomial.aeval_map_algebraMap ℚ _ P).trans z⟩
theorem polynomial_rings_prop_of_mvpoly_poly_lem_36 (al : ArtinGaloisStruct436) [CharZero L] [Fintype τ] [Fintype τ'] {y : τ → L} {w : τ' → L} (F : MatrixLinearNs2412 ℚ g y w) (l : 1 ≤ g) {p : MvPolynomial τ' ℚ}
    (d : p.totalDegree ≤ g) : ComplexAnalyticNs58 ℚ (T 8 g) y (aeval w p) :=
  let ⟨P, a, b, c, e⟩ := mvpoly_poly_coeff_ne_zero_lem d l w
  (al ℚ L τ τ' g y w F).1 P _ a b c e

variable {M κ δ k j G m : ℕ} {U : ℝ} {D : PolynomialRingsNs2078 M κ δ} (R : MvpolyPolyIdealStruct146 D k j G U) [Algebra R.Ω L]
theorem mvpolyPolySumDef {x : τ → Fin (M + 1) → L} (h : CoreArithmeticNs146 R.I κ x) (i : τ) (n : ℕ) (H : ArtinGaloisNs1316 M R.Ω) (p : H.IsHomogeneous n) : aeval (x i) H = 0 ↔ H ∈ R.I := by
  refine ⟨fun z => ?_, fun u => (h.1 i).1 u⟩
  have : R.I.IsPrime := by
    have := R.polynomial_rings_eq_lem_2166 R.Ω
    rwa [show MvPolynomial.map (algebraMap R.Ω R.Ω) = RingHom.id (ArtinGaloisNs1316 M R.Ω) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at this
  obtain ⟨l, e⟩ := (h.1 i).2
  have t := h.2 {i}
  rw [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = x k j} = Set.range (x i) from Set.ext fun a => by
    simp [eq_comm]] at t
  have q : ∀ {n} {H : ArtinGaloisNs1316 M R.Ω}, H.IsHomogeneous n → aeval (x i) H = 0 →
      aeval ((.X : Polynomial L) • (Polynomial.CAlgHom (R := R.Ω) ∘ x i)) H = 0 := fun p z => by
    rw [MatrixLinearNs718.N.polynomial_rings_eq_of_mvpoly_poly_lem_560 p, MatrixLinearNs718.N.mvpoly_poly_supp_le_lem_98, z, map_zero, mul_zero]
  refine matrix_linear_mem_of_mvpoly_poly_lem_142 R.dim t _ (fun P u => ?_) (fun P => ?_) (j := l) (by simp [e]) (q p z)
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun d _ => q (homogeneousComponent_isHomogeneous d P) ((h.1 i).1 (R.hom P u d))
  · exact (comp_aeval_apply _ ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars R.Ω) P).trans
      (congrArg (aeval · P) (funext fun _ => by simp))
theorem val_le_lem_110 {e : ℕ} (O : ValuationSubring L) (h : ∀ i, algebraMap R.Ω L (R.β i) ∈ O) (c : (Fin (M + 1) → Fin (e + 1)) → Fin R.s)
    (x : Fin (M + 1) → L) : O.valuation (aeval x (C.matrixLinearDef_1116 (R.β ∘ c))) ≤ valDef_34 O x ^ e := (matrix_linear_eq_lem_13092 (R.β ∘ c) x).symm ▸ val_le_lem_166 O (fun _ => h _) x
omit [Algebra R.Ω L] in
def lin_indep_exists_lem : MatrixLinearNs2160.S.ConvexMeasureNs1988 ℚ R.Ω := ⟨R.s, M, κ, δ, R.β, R.top, D.two, D.pos, R.I, R.hom, R.polynomial_rings_eq_lem_2166, R.dim, fun i => C.matrixLinearDef_1116 (R.β ∘ R.f i),
  fun _ => submodule_val_le_lem_2 _, R.maps, fun L _ _ O x _ hO hx => by
    have δ0 := D.two
    refine le_antisymm (Finset.sup_le fun l _ => val_le_lem_110 R O hO _ x) ?_
    rcases eq_or_ne (valDef_34 O x) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact zero_le
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) R.t)
    rw [← pow_add]
    refine CoreArithmeticNs3364.artin_galois_le_of_val_lem_2 O x (· ^ (R.t + δ)) (zero_pow (by omega)) fun i => ?_
    have e : aeval x (X i ^ (R.t + δ) - ∑ l, C.matrixLinearDef_1116 (R.β ∘ R.c i l) * C.matrixLinearDef_1116 (R.β ∘ R.f l)) = 0 := hx (R.matrix_linear_eq_lem_3490 i)
    rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
    rw [← map_pow, e]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (val_le_lem_110 R O hO _ x) (CoreArithmeticNs3364.val_exists_lem_64 O (matrix_linear_exists_lem_20 (fun i => C.matrixLinearDef_1116 (R.β ∘ R.f i)) x) l)⟩
theorem wt (w ν : ℕ) (x : Fin m → Fin (M + 1) → L) : (fun O => max 1 (valDef_34 O (algebraMap R.Ω L ∘ R.β)) ^ ((R.s + 1) * δ ^ ν) *
    ∏ i, valDef_34 O ((matrix_linear_exists_lem_20 (lin_indep_exists_lem R).F)^[ν] (x i)) ^ w) = (valDef_34 · (matrix_linear_le_lem_32 R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry))) := funext fun O => by
  rw [prod_eq_lem_464, show matrix_linear_exists_lem_20 (lin_indep_exists_lem R).F = fun (x : Fin (M + 1) → L) l => abelianHeightsDef_16 ((algebraMap R.Ω L ∘ R.β) ∘ R.f l) x from
    funext fun x => funext fun l => matrix_linear_eq_lem_13092 _ x]
  rfl
omit [Algebra R.Ω L] in
def CoreArithmeticCalculusNs {r : ℕ} (P : Fin r → ArtinGaloisNs1316 M R.Ω) (w m ν : ℕ) : Prop := ∃ C : Matrix (Fin m → Fin r) (Fin m → Fin r) R.Ω, C.det ≠ 0 ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L] [CharZero L] n CoreArithmeticNs1746 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), SchemesCurvesNs954 ℚ CoreArithmeticNs1746 y →
    CoreArithmeticNs146 R.I κ x → (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      MatrixLinearNs2330 CoreArithmeticNs1746 (η * (C.map (algebraMap R.Ω L) *ᵥ sum_iff_lem_44 P x) J) (δ ^ ν) (valDef_34 · (matrix_linear_le_lem_32 R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
omit [Algebra R.Ω L] [Field L]
variable {r w ν : ℕ} {P Q : Fin r → ArtinGaloisNs1316 M R.Ω}
theorem polynomial_rings_prop_of_matrix_det_lem_6 {N N' : ArtinGaloisNs1316 M R.Ω} {e e' : ℕ} (n : N ∉ R.I) (n' : N' ∉ R.I) (h : N.IsHomogeneous e) (h' : N'.IsHomogeneous e')
    {B : Matrix (Fin r) (Fin r) R.Ω} (d : B.det ≠ 0) (b : ∀ u, N' * P u - N * ∑ l, B u l • Q l ∈ R.I) (f : CoreArithmeticCalculusNs R P w m ν) : CoreArithmeticCalculusNs R Q w m ν := by
  obtain ⟨C, discrDef_14, f⟩ := f
  refine ⟨C * mkPlacedTensor m B, by rw [det_mul]; exact mul_ne_zero discrDef_14 (det_ne_zero_of_matrix_lem_16 d), fun L _ _ _ _ n₀ CoreArithmeticNs1746 y x c i u => ?_⟩
  obtain ⟨η, a, z, f⟩ := f L n₀ CoreArithmeticNs1746 y x c i u
  have wittSubspaceDef_836 : ∀ s H, aeval (x s) H ∈ adjoin R.Ω (Set.range x.uncurry) := fun s => MatrixLinearNs1854.artin_galois_mem_of_mvpoly_poly_lem_90 _ fun l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  have z' := fun s => mt (mvpolyPolySumDef R i s _ _ h').1 n'
  refine ⟨η * ∏ s, aeval (x s) N / aeval (x s) N', mul_mem a (prod_mem fun s _ => div_mem (wittSubspaceDef_836 s N) (wittSubspaceDef_836 s N')),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun s _ => div_ne_zero (mt (mvpolyPolySumDef R i s _ _ h).1 n) (z' s)), fun J => ?_⟩
  have := prod_eq_of_matrix_sum_lem (p := fun s u => aeval (x s) (P u)) (q := fun s u => aeval (x s) (Q u)) (N := fun s => aeval (x s) N) (B := B) z' (fun s u => by
    have : aeval (x s) _ = 0 := (i.1 s).1 (b u)
    simpa only [map_sub, map_mul, map_sum, map_smul, sub_eq_zero] using this) C η J
  exact (congrArg (MatrixLinearNs2330 CoreArithmeticNs1746 · _ _) this).mpr (f J)
theorem mvpoly_poly_eq_lem (al : ArtinGaloisStruct436) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) (l1 : M + δ ≤ k) (sqrtNormIntegralDef : k ≤ j) (lw : w ≤ (M + 1) * (R.t + δ + 3)) (f : CoreArithmeticCalculusNs R P w 1 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.Ω L) (x : Fin 1 → Fin (M + 1) → L) (h : L) (C : Matrix (Fin r) (Fin r) R.Ω) (P' : Fin r → ArtinGaloisNs1316 M R.Ω),
      CoreArithmeticNs146 R.I κ x ∧ h ≠ 0 ∧ C.det ≠ 0 ∧ ∀ u, (P' u).IsHomogeneous (T 43 j + 1) ∧ (∀ α, ∃ q : MvPolynomial (Fin R.s) ℚ,
        q.totalDegree ≤ T 43 j + 1 ∧ (P' u).coeff α = aeval R.β q) ∧ aeval (x 0) (P' u) = h * ∑ l, C u l • aeval (x 0) (P l) := by
  classical
  obtain ⟨C, discrDef_14, f⟩ := f
  obtain ⟨L, _, _, _, _, x, i, x1, tb, as, -⟩ := R.matrix_linear_nonempty_lem_12 1
  obtain ⟨n, hn⟩ : ∃ n, R.q + κ = n + 1 := ⟨R.q + κ - 1, by have := D.pos; omega⟩
  have ε : Fin (n + 1) ≃ Fin R.q ⊕ Fin κ := Fintype.equivOfCardEq (by simp [hn])
  have t1 := (isTranscendenceBasis_equiv ε).2 (matrix_linear_eq_of_mvpoly_poly_lem R.top R.lin_indep_exists_lem.1 (fun l => (polynomial_rings_eq_lem_2280 (R.lin_indep_exists_lem.2.2 l)).imp fun _ u => ⟨u.1, u.2.2⟩) tb)
  obtain ⟨y, t1, core_arithmetic_le_lem_1694⟩ : ∃ y : Fin (n + 1) → L, IsTranscendenceBasis ℚ y ∧ ∀ t, y (ε.symm t) =
      Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) (fun p : Fin κ => x 0 (R.e p.succ)) t := ⟨_, t1, fun t => congrArg _ (ε.apply_symm_apply t)⟩
  have h_val_hyp_172 : ∀ p : L → Prop, (∀ l, p (x 0 l)) → (∀ l, p (algebraMap R.Ω L (R.β l))) → ∀ a, p (y a) := fun p u v a => by
    rw [← ε.symm_apply_apply a, core_arithmetic_le_lem_1694]
    cases ε a
    exacts [v _, u _]
  have wittSubspaceDef_836 : ∀ s l, x s l ∈ adjoin R.Ω (Set.range x.uncurry) := fun s l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  choose CoreArithmeticNs1746 hD using fun a => MatrixLinearNs1854.polynomial_rings_eq_lem_6832 t1 fun b => if a = b then 1 else 0
  obtain ⟨η, a, z, f⟩ := f L n CoreArithmeticNs1746 y x ⟨t1, hD⟩ i (h_val_hyp_172 (· ∈ adjoin R.Ω (Set.range x.uncurry)) (wittSubspaceDef_836 0) fun _ => IntermediateField.algebraMap_mem _ _)
  have s1 := R.le
  have s2 : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have witt_subspace_eq_lem_2272 : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding R.e
  have u : ∀ i, ∀ a ≤ j + 9, a ≤ T i j := fun i a _ => CoreArithmeticNs1970.P.absDef_12
  have n1 : card (Fin (n + 1)) ≤ T 2 j := ((Fintype.card_fin _).trans hn.symm).trans_le (polynomial_rings_le_lem_990 (u 1 _ (by omega)) (u 1 _ (by omega)))
  have polynomial_rings_not_lem_24 : card (Fin R.s ⊕ Fin (M + 1)) ≤ T 2 j := card_sum_eq_lem_42 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562
  have convexMeasureDef_106 : card (Option (Fin R.s) × (Fin 1 → Fin (M + 1))) ≤ T 2 j := card_le_lem_316 (card_le_lem_306 abelian_heights_eq_lem_562) (u 1 _ (by simp; omega))
  have polynomial_rings_le_lem_1608 : (R.s + 1) * δ ^ 0 + w ≤ T 3 j := polynomial_rings_le_lem_990 (u 2 _ (by rw [pow_zero]; omega)) (lw.trans (polynomial_rings_le_lem_4 (u 1 _ (by omega))
    ((add_assoc _ _ _).trans_le (polynomial_rings_le_lem_990 (u 0 _ (by omega)) (u 0 _ (by omega))))))
  have F : ∀ g, T 3 j ≤ g → MatrixLinearNs2412 ℚ g y (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0)) := fun g l => by
    have l' := (core_arithmetic_le_lem_3080 3 j).trans l
    refine ⟨t1.1, (polynomial_rings_le_lem_990 n1 polynomial_rings_not_lem_24).trans l, fun b => polynomial_rings_prop_of_inj_lem_58 ε.symm ε.symm.injective core_arithmetic_le_lem_1694 ?_⟩
    rcases b with b | b
    · obtain ⟨p, n, d, e⟩ := polynomial_rings_eq_lem_2280 (R.lin_indep_exists_lem.2.2 b)
      obtain ⟨q, n', d', e'⟩ := MatrixLinearNs2554.PolynomialRingsNs596.shift (y' := algebraMap R.Ω L ∘ R.β ∘ R.S) (algebraMap R.Ω L).toRatAlgHom (fun _ => ⟨0, by simp⟩) n e
      exact polynomial_rings_prop_of_inj_lem_58 (y := algebraMap R.Ω L ∘ R.β ∘ R.S) .inl Sum.inl_injective (fun _ => rfl) ⟨q, n', d'.trans (d.trans l'), e'⟩
    · exact inj_eq_lem_330 (polynomial_rings_eq_lem_2280 (as 0 b)) l'
  have ρ := (Fintype.equivFin (Option (Fin R.s) × (Fin 1 → Fin (M + 1)))).symm
  have F' : MatrixLinearNs2412 ℚ (T 8 (T 3 j)) y (matrix_linear_le_lem_32 R w 0 (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry) ∘ ρ) := by
    refine ⟨t1.1, (polynomial_rings_le_lem_990 n1 ((Fintype.card_fin _).trans_le convexMeasureDef_106)).trans (core_arithmetic_le_lem_3080 _ _), fun l => ?_⟩
    obtain ⟨p, d, e⟩ := mvpoly_poly_tot_deg_le_lem_236 (Ω := ℚ) (ρ l).1 ((ρ l).2 0) ((R.s + 1) * δ ^ 0) w (algebraMap R.Ω L ∘ R.β) (x 0)
    have := polynomial_rings_prop_of_mvpoly_poly_lem_36 al (F _ le_rfl) (u 3 1 (by omega)) (d.trans polynomial_rings_le_lem_1608)
    rw [e] at this
    rw [Function.comp_apply, matrix_linear_le_lem_32, Fin.prod_univ_one]
    exact this
  obtain ⟨q, -, q0, k⟩ := polynomial_rings_eq_lem_3886 ℚ L n CoreArithmeticNs1746 y ⟨t1, hD⟩ _ _ _ _ _ (F _ (core_arithmetic_le_lem_3080 _ _)) F' (Set.range_subset_iff.2
    (h_val_hyp_172 (· ∈ Set.range (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0))) (fun l => ⟨.inr l, rfl⟩) fun l => ⟨.inl l, rfl⟩))
  simp only [MatrixLinearNs1854.artin_galois_eq_lem_7490] at k
  have mm : ∀ J, η * (C.map (algebraMap R.Ω L) *ᵥ sum_iff_lem_44 P x) J ∈ adjoin R.Ω (Set.range x.uncurry) := fun J => mul_mem a (sum_mem fun T _ =>
    mul_mem (IntermediateField.algebraMap_mem _ (C J T)) (prod_mem fun s _ => MatrixLinearNs1854.artin_galois_mem_of_mvpoly_poly_lem_90 _ (wittSubspaceDef_836 s) (P (T s))))
  choose p dp tensor_liouville_eq_lem using fun u => k _ (matrix_linear_mem_lem_1976 R.top x (mm fun _ => u)) (δ ^ 0) Nat.one_pos (f _)
  have polynomial_rings_le_lem_1756 : T 30 (T 8 (T 3 j)) ≤ T 43 j + 1 := (core_arithmetic_le_lem_6424 (k := 12) (core_arithmetic_le_lem_6424 (k := 3) le_rfl)).trans (Nat.le_succ _)
  choose P' h1 h2 h3 using fun u => ideal_iff_lem_88 R.β (x1 0) ((dp u).trans polynomial_rings_le_lem_1756)
  obtain ⟨C', h_step_hyp_29628, e⟩ := subsetEqualIndicator discrDef_14 fun s l => aeval (x s) (P l)
  refine ⟨L, _, _, x, _, C', P', i, mul_ne_zero q0 z, h_step_hyp_29628, fun u => ⟨h1 u, h2 u, ?_⟩⟩
  rw [h3, ← tensor_liouville_eq_lem, mul_assoc, ← e]
  rfl
end PolynomialRingsNs596
open PolynomialRingsNs596

theorem polynomial_rings_exists_lem_648 (ne : MatrixDetSumStruct18) (al : ArtinGaloisStruct436) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) : IsArtinGaloisEqPred1066 := fun M κ δ k j G U D R l1 sqrtNormIntegralDef => by
  classical
  obtain ⟨A, w, lw, f⟩ : ∃ (A : MatrixLinearNs42 R.I) (w : Fin 2 → ℕ), (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧ ∀ a m ν, CoreArithmeticCalculusNs R (A.P a) (w a) m ν := by
    obtain ⟨A, w, lw, f⟩ := ne R.Ω (lin_indep_exists_lem R) R.t (fun i l => C.matrixLinearDef_1116 (R.β ∘ R.c i l)) fun i => ⟨R.matrix_linear_eq_lem_3490 i, fun _ => submodule_val_le_lem_2 _⟩
    refine ⟨A, w, lw, fun a m ν => (f a m ν).imp fun C h => ⟨h.1, fun L _ _ _ _ n CoreArithmeticNs1746 y x c i u => ?_⟩⟩
    rw [← PolynomialRingsNs596.wt]
    exact h.2 L n CoreArithmeticNs1746 y x c i u
  obtain ⟨L, _, _, x, h, C, P', i, h0, discrDef_14, p⟩ := mvpoly_poly_eq_lem R al polynomial_rings_eq_lem_3886 l1 sqrtNormIntegralDef (lw 0) (f 0 1 0)
  obtain ⟨Q, hom, ind, mul, rfl, IsCoreArithmeticExistsPred526, N, n, N', n', hN, hN', b⟩ := swap (mvpolyPolySumDef R i 0) A.hom A.ind A.mul A.ne (fun u => (p u).1) h0 discrDef_14
    fun u => (p u).2.2
  have c : ∀ a, A.r a ≤ T 46 j := fun a => ((Fintype.card_fin _).ge.trans (card_le_of_mvpoly_poly_lem_20 (hom a) (ind a))).trans (polynomial_rings_le_lem_446 (j := 44)
    ((show _ ≤ T 43 j + 3 by have := a.2; omega).trans (polynomial_rings_le_lem_990 le_rfl CoreArithmeticNs1970.P.absDef_12)) abelian_heights_eq_lem_562)
  have d : T 43 j + 1 ≤ T 50 j := core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_990 le_rfl CoreArithmeticNs1970.P.absDef_12)
  have q := fun l α => ((p l).2.1 α).imp fun _ u => And.intro (u.1.trans d) u.2
  refine ⟨⟨T 43 j, A.r, Q, hom, ind, mul, A.ne⟩, w, core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_990 (polynomial_rings_le_lem_990 (core_arithmetic_le_lem_1264 le_rfl) (c 0)) (core_arithmetic_le_lem_1264 (c 1))), lw, Fin.forall_fin_two.2 ⟨q, fun l α => ?_⟩,
    IsCoreArithmeticExistsPred526, fun a m ν => let ⟨_, d, e⟩ := b a; polynomial_rings_prop_of_matrix_det_lem_6 R n n' hN hN' d e (f a m ν)⟩
  obtain ⟨s, l', e⟩ := IsCoreArithmeticExistsPred526 l
  change ∃ p : MvPolynomial (Fin R.s) ℚ, _ ∧ (Q 1 l).coeff α = _
  rw [e, coeff_X_mul']
  split_ifs
  exacts [q _ _, ⟨0, Nat.zero_le _, (map_zero _).symm⟩]

end
end CoreArithmeticNs1970.P
