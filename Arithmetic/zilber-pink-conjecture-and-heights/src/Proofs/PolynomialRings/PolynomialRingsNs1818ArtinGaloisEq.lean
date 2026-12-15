import Proofs.PolynomialRings.PolynomialRingsNs1818MatrixLinearEq

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1818
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 AlgebraicNumbers)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 IsMatrixLinearEqPred1538)
variable {F : ℕ → ℕ} {T : CombinatoricsGraphNs618} {ξ x : T.X}
theorem artin_galois_eq_lem_2930 {f c c'} (v : Val ⊥ ξ f c') {g h : T.R} (e : T.φ f * T.ι g = T.ι h) (n : T.ev x g ≠ 0) (k : c * T.ev x g = T.ev x h) :
    Val ⊥ x f c := by
  obtain ⟨j, A, -, B, -, a, b, constantZero, e1, -⟩ := v
  have fx : ∀ f, f ∈ T.polynomial_rings_exists_lem ⊥ := fun f γ q => by rw [Subgroup.mem_bot.1 q, map_one]; rfl
  have e2 : ∀ d, T.φ f * T.ι ((T.artinGaloisDef_1432 g).coeff d) = T.ι ((T.artinGaloisDef_1432 h).coeff d) := fun d => by
    have := congrArg (fun r => T.ι ((T.artinGaloisDef_1432 r).coeff (d + j))) (show g * A = h * B from inj_eq_lem_352 (by rw [map_mul, map_mul, ← e, ← e1]; ring))
    simp only [map_mul, CombinatoricsGraphNs618.artin_galois_eq_lem_9866 a, CombinatoricsGraphNs618.artin_galois_eq_lem_9866 b, Polynomial.coeff_mul_monomial, ← e1] at this
    exact mul_right_cancel₀ ((map_ne_zero_iff _ inj_eq_lem_352).2 fun z => constantZero (by rw [z, map_zero])) (Eq.trans (by ring) this)
  obtain ⟨d, -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Polynomial.eval₂_eq_sum_range _ _).symm.trans
    ((CombinatoricsGraphNs618.artin_galois_eq_lem_920 g x 1).trans (by rw [one_smul]))).trans_ne n)
  refine ⟨d, _, fx _, _, fx _, CombinatoricsGraphNs618.coeff_eq_lem_306 h d, CombinatoricsGraphNs618.coeff_eq_lem_306 g d, left_ne_zero_of_mul q, e2 d, mul_right_cancel₀ n ?_⟩
  rw [mul_right_comm, k, ← map_mul, ← map_mul]
  exact congrArg _ (inj_eq_lem_352 (by rw [map_mul, map_mul, ← e, ← e2]; ring))
variable (g : PolynomialRingsNs712 F) (r1 : IsMatrixLinearEqPred1538 F)
include g r1

theorem polynomial_rings_eq_lem_3392 (va : IsFinrankLogAbsExistsPred) (IsConvexMeasureLePred102 : M.IsAnalyticDerivExistsPred F) : IsMvpolyPolyTotDegExistsPred8 (IsCombinatoricsGraphLePred60 F) := by
  intro T m R m0 ξ ε gp n a i f polynomial_rings_eq_lem_3548 h
  obtain rfl := a.hn
  obtain ⟨e, he, hε⟩ := polynomial_rings_eq_lem_1476 gp
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g m0.1) T.k 0 := ⟨m0.2.2.2.2.1⟩
  have t : ∀ b, ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g m0.1).convex_measure_le_lem_54 10) (polynomial_rings_eq_lem_4492 m ξ) (e (T.φ (a.t b))) := fun b => by
    rw [(a.ht b).1, map_div₀, he, he]; exact abs_eq_lem_586 (s := coreArithmeticDef_1832 g m0.1) r1 (matrix_linear_eq_lem_13836 _) (matrix_linear_eq_lem_13836 _)
  have v0 : T.convex_measure_eq_lem_7024 a.t ≠ 0 := right_ne_zero_of_mul ((m.jac a.I a.t fun b => (a.ht b).1).symm.trans_ne
    ((map_ne_zero_iff _ inj_eq_lem_352).2 fun z => polynomial_rings_eq_lem_3548 (by rw [z, mul_zero, map_zero])))
  have v1 : T.convex_measure_eq_lem_7024 (Function.update a.t i f) = T.convex_measure_eq_lem_7024 a.t * T.φ (a.d i f) ^ T.k := by
    have : (of fun p b => T.d p (Function.update a.t i f b)) = (of fun p b => T.d p (a.t b)) * updateCol 1 i fun j => a.d j f :=
      Matrix.ext fun p b => ((((va T).2.2 m _).2 a).1 _ _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans (by
        rw [Function.update_apply]; split_ifs; exacts [rfl, (a.ht b).2 j]) updateCol_apply.symm))
    simp only [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, this, det_mul, ← cramer_apply, cramer_one, Module.End.one_apply, mul_pow, map_mul, map_pow, mul_assoc]
  have := IsConvexMeasureLePred102 T m _ (polynomial_rings_le_lem_500 m0 ((coreArithmeticDef_1832 g m0.1).up (i := 0) (j := 10))) ξ e a.t (Function.update a.t i f) gp.1 he (polynomial_rings_eq_lem_1738 fun b => polynomial_rings_eq_lem_4326 (t b) (by
    rw [Function.update_apply]; split_ifs; exacts [hε f ▸ matrix_linear_eq_lem_7370 h ((coreArithmeticDef_1832 g m0.1).up (i := 0)), t b]))
  rw [v1, mul_div_cancel_left₀ _ v0, map_pow, hε] at this
  exact matrix_linear_eq_lem_7370 (polynomial_rings_le_lem_1944 (s := coreArithmeticDef_1832 g m0.1) (k := 11) r1 T.kpos (matrix_linear_eq_lem_7370 this ((coreArithmeticDef_1832 g m0.1).computable_eq_lem_30 10).ge)) ((coreArithmeticDef_1832 g m0.1).up (j := 99))

theorem polynomial_rings_eq_lem_3158 (en : M.IsMatrixLinearExistsPred330 F) (convexMeasureDef_320 : M.IsMatrixExistsPred116 F) : IsCardExistsPred112 (IsCombinatoricsGraphLePred60 F) := by
  intro T m R m0 ξ ε gp ι _ f c h
  classical
  obtain ⟨e, he, hε⟩ := polynomial_rings_eq_lem_1476 gp
  replace h : ∀ i, ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (ε (f i)) := fun i _ => h (i, ())
  choose P p1 p2 u core_arithmetic_ne_zero_lem_70 using fun i => lead (m := m) he (ω := T.φ (f i)) (hε (f i) ▸ h i)
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g m0.1) (Fintype.card ι) 0 := ⟨c⟩
  have e1 : ∀ i, ε (f i) * T.ev ξ (aeval m.z (P i)) = T.ev ξ (u i) := fun i => by rw [← hε, ← he, ← he, ← map_mul, core_arithmetic_ne_zero_lem_70]
  have t : ∀ i, ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g m0.1).convex_measure_le_lem_54 9) (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ (aeval m.z (P i))) := fun i => matrix_linear_eq_lem_7370 (poly_nat_deg_eq_lem_22 m0.1 m0.2.1
    (P := map (algebraMap AlgebraicNumbers ℂ) (P i)) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p1 i).1, fun α => by
      rw [coeff_map]; exact K.P.coeff_ne_zero_lem_18 _ ((p1 i).2 α)⟩ (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (Int.ofNat_le.2 (K.P.IsCoreArithmeticEqPred2 m0.1 (k := 1))) (K.P.IsCoreArithmeticEqPred2 m0.1))) (by simp)
        (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)) (core_arithmetic_le_lem_2526 g (n := 9) (by omega) R)
  have G := convexMeasureDef_320 T m _ (polynomial_rings_le_lem_500 m0 ((coreArithmeticDef_1832 g m0.1).up (i := 0) (j := 11))) (ι ⊕ ι) (Sum.elim (fun i => aeval m.z (P i)) u) (absDef _ _ _) fun i =>
    polynomial_rings_eq_lem_4984 ((en T m _ (polynomial_rings_le_lem_500 m0 ((coreArithmeticDef_1832 g m0.1).up (i := 0) (j := 10))) _).1 ξ gp.1 (by
      cases i with
      | inl i => exact matrix_linear_eq_lem_7370 (t i) (coreArithmeticDef_1832 g m0.1).up
      | inr i => rw [Sum.elim_inr, ← e1]; exact artin_galois_eq_lem_5204 (s := coreArithmeticDef_1832 g m0.1) r1 (matrix_linear_eq_lem_7370 (h i) ((coreArithmeticDef_1832 g m0.1).up (i := 0))) (t i))) ((coreArithmeticDef_1832 g m0.1).computable_eq_lem_30 10).ge
  obtain ⟨S, G, hS⟩ : ∃ S : (m.κ → ℂ) × (ι ⊕ ι → ℂ) → Prop, IsArtinGaloisEqPred1512 (F ((coreArithmeticDef_1832 g m0.1).convex_measure_le_lem_54 11)) S ∧ ∀ w, S w ↔ ∃ x, (polynomial_rings_eq_lem_4492 m x, fun i =>
    T.ev x (Sum.elim (fun i => aeval m.z (P i)) u i)) = w := ⟨_, G, fun _ => Iff.rfl⟩
  refine ⟨fun v => ∃ w : (m.κ → ℂ) × (ι ⊕ ι → ℂ), S w ∧ ∀ i, w.2 (.inl i) ≠ 0 ∧ v i * w.2 (.inl i) = w.2 (.inr i), ?_,
    ⟨_, (hS _).2 ⟨ξ, rfl⟩, fun i => ⟨(map_ne_zero_iff _ gp.1).2 (p2 i), e1 i⟩⟩, fun v ⟨w, q, k⟩ => ?_⟩
  · have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_1832 g m0.1
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g m0.1) (K.P.matrix_linear_eq_lem_5486 G ((coreArithmeticDef_1832 g m0.1).computable_eq_lem_30 11).ge)).comp
    exact polynomial_rings_mem_lem_620 (coreArithmeticDef_1832 g m0.1) 99
  · obtain ⟨x, rfl⟩ := (hS _).1 q
    exact ⟨x, fun i => artin_galois_eq_lem_2930 (gp.2 _) (core_arithmetic_ne_zero_lem_70 i) (k i).1 (k i).2⟩

theorem ackermannBound (va : IsFinrankLogAbsExistsPred) (en : M.IsMatrixLinearExistsPred330 F) (matrix_linear_exists_lem_470 : IsMvpolyPolyTotDegExistsPred8 F) : IsValNeZeroPred12 (IsCombinatoricsGraphLePred60 F) := by
  intro T m R m0 ξ ε gp D o K μ ψ n a a' c c' γ π abs_exists_lem_148 h hp subsetLogPrice polynomial_rings_eq_lem_3548 _
  obtain ⟨e, he, hε⟩ := polynomial_rings_eq_lem_1476 gp
  obtain ⟨π₀, p, -⟩ := (va T).2.1 γ
  have combinatorics_graph_eq_lem_5482 : ∀ f, ψ (π₀ f) = π (ψ f) := fun f => let ⟨_, q, k⟩ := abs_exists_lem_148.pull γ π₀ p; (k f).trans (matrix_linear_eq_lem_652 q hp _)
  choose r hr using fun i => surj_eq_lem_18 va p (a.t i)
  obtain ⟨s, sF, zmodDef_400, a2, h_eq_hyp_860⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.convex_measure_le_lem_54 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ s.convex_measure_le_lem_54 99 = IsCombinatoricsGraphLePred60 F R :=
    ⟨coreArithmeticDef_1832 g m0.1, rfl, fun _ => (coreArithmeticDef_1832 g m0.1).up (i := 0), core_arithmetic_le_lem_2526 g (n := 1) (by omega), rfl⟩
  subst sF
  have : CoreArithmeticNs1070 s (Fintype.card m.κ) 0 := ⟨m0.2.1.trans (zmodDef_400 0)⟩
  have : CoreArithmeticNs1070 s n 0 := ⟨a.hn.trans_le (m0.2.2.2.1.trans (zmodDef_400 0))⟩
  have matrix_eq_zero_lem_168 : ∀ b i, ψ (a.d i (π₀ (a'.t b))) = c.δ i ((pull c' (matrix_det_eq_lem_236 γ) hp).t b) := fun b i => by rw [((h i).2.2 _).1, combinatorics_graph_eq_lem_5482, (h b).2.1]; rfl
  have hY : ∀ i j, ψ (π₀ (a'.d j (r i))) = (pull c' (matrix_det_eq_lem_236 γ) hp).δ j (c.t i) := fun i j => by
    rw [combinatorics_graph_eq_lem_5482, ((h j).2.2 _).2, ← det_eq_lem_286, ← combinatorics_graph_eq_lem_5482, hr, (h i).1]; rfl
  have d : ∀ k i f, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) (polynomial_rings_eq_lem_4492 m ξ) (ε f) → ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) (polynomial_rings_eq_lem_4492 m ξ) (ε (a.d i f)) := fun k i f q =>
    s.computable_eq_lem_30 k ▸ matrix_linear_exists_lem_470 T m _ (polynomial_rings_le_lem_500 m0 (zmodDef_400 k)) ξ ε gp n a i f polynomial_rings_eq_lem_3548 q
  have matrix_linear_eq_of_matrix_lem_1076 : ∀ b i, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 12) (polynomial_rings_eq_lem_4492 m ξ) (ε (a.d i (π₀ (a'.t b)))) := fun b i => d 11 i _ (by
    have z := fun j => matrix_linear_eq_lem_7370 (((en T m _ (polynomial_rings_le_lem_500 m0 (zmodDef_400 9)) _).2 (polynomial_rings_eq_lem_4984 (subsetLogPrice j) (zmodDef_400 9))).1 ξ) (s.computable_eq_lem_30 9).ge
    rw [← hε, p, (a'.ht b).1, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, map_div₀, he, he]
    exact abs_eq_lem_586 r1 (z _) (z _))
  have artinGaloisDef_682 : ∀ i j, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 14) (polynomial_rings_eq_lem_4492 m ξ) (ε (π₀ (a'.d j (r i)))) := fun i j => artin_galois_eq_lem_2288 r1 a2 (J := of fun b i => ε (a.d i (π₀ (a'.t b))))
    (Y := of fun i j => ε (π₀ (a'.d j (r i)))) matrix_linear_eq_of_matrix_lem_1076 (Matrix.ext fun b j => by
      have : ∑ i, a.d i (π₀ (a'.t b)) * π₀ (a'.d j (r i)) = if b = j then 1 else 0 := ψ.injective (by
        simp only [map_sum, map_mul, matrix_eq_zero_lem_168, hY, mul_comm (c.δ _ _), ← sum_eq_lem_792 c, MatrixLinearNs2048.MatrixLinearNs44.dt, apply_ite ψ, map_one, map_zero, eq_comm])
      simpa only [map_sum, map_mul, apply_ite ε, map_one, map_zero, mul_apply, of_apply, one_apply] using congrArg ε this) i j
  have polynomial_rings_eq_lem_3886 : ∀ (a : MatrixLinearNs1998 m n) x, a.ArtinGaloisNs846 x → ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) ∧ ∀ f, ψ f ∈ μ.O (o.pr x) → ψ (a.d b f) ∈ μ.O (o.pr x) := fun a x q b =>
    let ⟨_, k, v⟩ := abs_exists_lem_148.co n a; ⟨(k b).1 ▸ ((v x q).2 b).1, fun f u => (k b).2 f ▸ ((v x q).2 b).2 _ u⟩
  have pm : ∀ x, a.ArtinGaloisNs846 x → ∀ f, ψ (π₀ f) ∈ μ.O (o.pr x) ↔ ψ f ∈ μ.O (o.pr (γ • x)) := fun x q f => by
    rw [combinatorics_graph_eq_lem_5482, o.eqv]; exact ((hp _).2 _ ((abs_exists_lem_148.co n a).choose_spec.2 x q).1).1
  have h_card_subset_hyp : ∀ x, a.ArtinGaloisNs846 x → a'.ArtinGaloisNs846 (γ • x) → ∀ i j, ψ (π₀ (a'.d j (r i))) ∈ μ.O (o.pr x) := fun x q q' i j =>
    (pm x q _).2 ((polynomial_rings_eq_lem_3886 a' _ q' j).2 _ ((pm x q _).1 ((hr i).symm ▸ (polynomial_rings_eq_lem_3886 a x q i).1)))
  choose κ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun u : ArtinGaloisJoinNs n => mvpolyPolySqrtDef c _ ψ (a.d · ·) (fun i f => ((h i).2.2 f).1) (J := of _) (Y := of _) matrix_eq_zero_lem_168 hY
    (fun k f => ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (2 * k + 14)) (polynomial_rings_eq_lem_4492 m ξ) (ε f) ∧ ∀ x, a.ArtinGaloisNs846 x → a'.ArtinGaloisNs846 (γ • x) → ψ f ∈ μ.O (o.pr x))
    (fun k => by rw [map_zero, map_zero]; exact ⟨polynomial_rings_eq_lem_2240 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _)), fun _ _ _ => zero_mem _⟩)
    (fun b i => ⟨matrix_linear_eq_lem_7370 (matrix_linear_eq_of_matrix_lem_1076 b i) s.up, fun x q q' => (polynomial_rings_eq_lem_3886 a x q i).2 _ ((pm x q _).2 (polynomial_rings_eq_lem_3886 a' _ q' b).1)⟩) (fun k f ⟨v, w⟩ => ⟨⟨matrix_linear_eq_lem_7370 v s.up, w⟩, fun j => by
      simp only [map_sum, map_mul]
      exact ⟨⟨sum_prop_lem_84 r1 (fun i => matrix_linear_eq_lem_7370 (artinGaloisDef_682 i j) s.up) fun i => d _ i f v, fun x q q' => sum_mem fun i _ => mul_mem (h_card_subset_hyp x q q' i j)
        ((polynomial_rings_eq_lem_3886 a x q i).2 f (w x q q'))⟩, fun i => ⟨artin_galois_eq_lem_5204 r1 (matrix_linear_eq_lem_7370 (artinGaloisDef_682 i j) s.up) (matrix_linear_eq_lem_7370 v s.up), fun x q q' =>
          mul_mem (h_card_subset_hyp x q q' i j) (w x q q')⟩⟩⟩) 3 u.1 u.2
  exact ⟨κ, polynomial_rings_eq_lem_1738 fun u => polynomial_rings_eq_lem_1738 fun v => matrix_linear_eq_lem_7370 (linear_recurrence_eq_lem_486 u v).1 (s.up.trans_eq h_eq_hyp_860), fun x q q' u v => ⟨_, (abs_exists_lem_148.val x _ _).2 ⟨(linear_recurrence_eq_lem_486 u v).2 x q q', rfl⟩⟩,
    fun u => (matrix_linear_eq_of_det_lem_74 c' _ hp _ _).symm.trans (linear_recurrence_eq_lem_500 u)⟩

end PureShimuraBounds.C.PolynomialRingsNs1818
