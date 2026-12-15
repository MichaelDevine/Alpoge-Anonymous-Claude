import Proofs.PolynomialRings.ILift
import Proofs.ArtinGalois.IArtinGaloisMem
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.I
open Filter Topology Matrix MvPolynomial
open MatrixLinearNs2372.MatrixLinearNs1428 MatrixLinearNs2372.CurveReduction
variable {g M : ℕ}

def ArtinGaloisNs678 (g M : ℕ) : Subgroup (IsMultiplicativeSpectrumPoint g) := artin_galois_exists_of_submodule_lem g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem matrix_zmod_iff_lem_16 {γ : IsMultiplicativeSpectrumPoint g} : γ ∈ ArtinGaloisNs678 g M ↔ γ ∈ artin_galois_exists_of_submodule_lem g M ∧ TensorLiouvilleNs68 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem artin_galois_exists_lem_906 (sqrtNormIntegralDef : ArtinGaloisNs94) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) {𝒯} (lv : ConvexMeasureCellNs8 g M 𝒯) {c₀ : MatrixLinearNs1568 g M} {T v v'} (h : v ∈ towerBound M c₀ T)
    (h' : v' ∈ towerBound M c₀ T) (e : complexAnalyticDef_102 M c₀ T v = complexAnalyticDef_102 M c₀ T v') : ∃ γ ∈ ArtinGaloisNs678 g M, v' = complexAnalyticDef_36 γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ absDef_314 g, arithmeticAction (-γ.1) τ = arithmeticAction γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := sqrtNormIntegralDef g
    rw [a, a, show combinatoricsGraphDef_32 (-γ.1) = -1 * combinatoricsGraphDef_32 γ.1 by ext; simp [combinatoricsGraphDef_32], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((core_arithmetic_eq_lem_9840 g).2.1 v').1.symm.trans (congrArg mvpolyPolySuppDef_10 e))
  obtain c | c := b.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ
  · exact ⟨γ, matrix_zmod_iff_lem_16.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, matrix_zmod_iff_lem_16.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg mvpolyPolySuppDef_10 (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem prod_mem_of_card_lem_18 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) {c₀ : MatrixLinearNs1568 g M} {T : Finset (MatrixLinearNs1568 g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ absDef_314 g)
    (h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) {x} (e : artin_galois_eq_lem_56 M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    mvpolyPolySuppDef_10 τ ∈ towerBound M c₀ T ∧ complexAnalyticDef_102 M c₀ T (mvpolyPolySuppDef_10 τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (core_arithmetic_eq_lem_9840 g).1 τ h
  subst e
  refine ⟨⟨show sym (mvpolyPolySuppDef_10 τ) ∈ absDef_314 g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [complexAnalyticDef_102, s, artin_galois_eq_lem_56, polynomial_rings_prop_of_mvpoly_poly_lem_412, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem artin_galois_exists_of_mvpoly_poly_lem_70 {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, MatrixLinearNs1270 f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, MatrixLinearNs1270 f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, MatrixLinearNs1270.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (MatrixLinearNs1270.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem artin_galois_prop_of_mvpoly_poly_lem_46 {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : MatrixLinearNs1270 f D B) (k : σ → τ) :
    MatrixLinearNs1270 (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : CurveReduction.PolynomialRingsNs244) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : MatrixLinearNs1270 f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : PolynomialRingsNs10 Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : mvpolyPolyDef_588 T →+* ℂ}

def PolynomialRingsNs1702 (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : mvpolyPolyDef_588 T →+* ℂ, x.1 = mvpolyPolyDef_574 (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem closed_eq_lem_10 (coreArithmeticDef_1672 : CurveReduction.IsMatrixExistsPred210) (h : ArtinGaloisNs80 S X Z T ξ ev N) : IsClosed (PolynomialRingsNs1702 T ξ) := by
  choose G _ hG using h.poly
  have a1 := artin_galois_mem_lem_56 h
  let j : MvPolynomial (Fin m) ℚ →+* mvpolyPolyDef_588 T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (mvpolyPolyDef_588 T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using mvpoly_poly_mem_lem_24 T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have core_arithmetic_eq_lem_15176 : ∀ (φ : mvpolyPolyDef_588 T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (matrix_linear_eq_lem_10 φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : mvpolyPolyDef_588 T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, mvpoly_poly_mem_lem_304 φ a1, funext h]
  have matrix_linear_le_lem_368 : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => matrix_linear_le_lem_368 (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (matrix_linear_le_lem_368 f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg mvpolyPolyDef_574 (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (core_arithmetic_eq_lem_15176 φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := coreArithmeticDef_1672 _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (artin_galois_iff_lem_806 ((mvpolyPolyDef_588 T).subtype.comp j)).2 fun O hO => artin_galois_mem_lem_256.1 a.2 O
        (fun i => hG i ▸ artin_galois_mem_of_mvpoly_poly_lem_90 O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (mvpolyPolyDef_588 T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (core_arithmetic_eq_lem_15176 φ i)
    exact ⟨φ, h1.trans (congrArg mvpolyPolyDef_574 (hT φ _ this).symm), this⟩

theorem matrix_linear_eq_of_mvpoly_poly_lem [IsAlgClosed L] (coreArithmeticDef_1672 : CurveReduction.IsMatrixExistsPred210) (op : PolynomialRingsStruct452) (h : ArtinGaloisNs80 S X Z T ξ ev N) {Q : ComplexAnalyticNs60 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : mvpolyPolyDef_588 T →+* ℂ) k, zmodDef_250 (Q.P k) (mvpolyPolyDef_574 fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : PolynomialRingsNs852 Q ({x | x.2 i = S i} ∩ PolynomialRingsNs1702 T ξ) := by
  classical
  have a1 := artin_galois_mem_lem_56 h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (closed_eq_lem_10 coreArithmeticDef_1672 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [mvpolyPolyDef_574])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩
    exact ⟨_, p2, by_contra fun h => core_arithmetic_ne_zero_lem_70 (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← artin_galois_eq_zero_lem_8 ψ (a1 i), hi, tensor_liouville_eq_zero_lem_2])⟩), ψ, funext fun o => by simp [mvpolyPolyDef_574, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_le_lem_1214 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, mvpolyPolyDef_574] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : CoreArithmeticNs30 g M m} {t} (h : Is I X ξ t) (a1 : ∀ i, ξ i ∈ mvpolyPolyDef_588 T) : ∃ R, IsCardExistsPred94 R ∧ ∀ φ : mvpolyPolyDef_588 T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : mvpolyPolyDef_588 T →+* ℂ) i (u : MatrixLinearNs1568 g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [artin_galois_mem_lem_24 φ (a1 _) (prod_mem fun _ _ => a1 _), prod_mem_lem_162 φ _ fun _ _ => a1 _, tensor_liouville_eq_zero_lem_2] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [artin_galois_mem_lem_24 φ (a1 _) (a1 _), tensor_liouville_eq_zero_lem_2] at e2
    rw [artin_galois_mem_lem_24 φ (pow_mem (a1 _) _) (a1 _), artin_galois_eq_zero_lem_8 φ (a1 _), artin_galois_eq_zero_lem_8 φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem mvpoly_poly_eq_lem_1306 (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (mvpolyPolyDef_574 t) (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [mvpolyPolyMvpolyDef_446, eval_map, mvpolyPolyMvpolyDef_4, eval₂_rename, show mvpolyPolyDef_574 t ∘ finSuccEquiv n = t from funext fun i => by simp [mvpolyPolyDef_574]]
  rfl

end

def CoreArithmeticNs3092 {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : MatrixLinearNs1568 g M) (R : Finset (MatrixLinearNs1568 g M))
    (u : MatrixLinearNs1568 g M → e) : Set (WittSubspaceNs134 g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ towerBound M c₀ R ∧
    complexAnalyticDef_102 M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem core_arithmetic_exists_of_log_surj_lem (sqrtNormIntegralDef : ArtinGaloisNs94) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (c2 : MatrixLinearNs1428.MatrixStruct112) (d1 : IsComplexAnalyticExistsPred70) (d2 : IsComplexAnalyticExistsPred12)
    (pr : IsMvpolyPolyAbsExistsPred10) {𝒯} (lv : ConvexMeasureCellNs8 g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : CoreArithmeticNs30 g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : ComplexAnalyticNs60 (Option (Fin n)) (Fin m)} {𝒟}
    (witt_subspace_eq_lem_336 : ¬MvPolynomial.X 0 ∣ J) (sz : PolynomialRingsNs10 Y (mvpolyPolyMvpolyDef_4 J)) (dg : J.totalDegree ≤ Y)
    (matrix_linear_ne_zero_lem_334 : Q.h = mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J) ^ (a + 1)) (core_arithmetic_exists_lem_1208 : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (core_arithmetic_eq_lem_8902 : ∀ (σ : L ≃ₐ[CoreArithmeticNs98 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ mvpolyPolyDef_588 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvpolyPolyDef_146 T J) ^ k)
    (b : PolynomialRingsNs852 Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ PolynomialRingsNs1702 T ξ)
    (IsNormLePred22 : ∀ j, AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) (CoreArithmeticNs3092 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) 𝒟 c₀ R (cond j I.u' I.u)) (ArtinGaloisNs678 g M)) {w₀ s₀}
    {v₀ : Bool → complexAnalyticDef_90 g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ CoreArithmeticNs3092 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, complexAnalyticDef_56 v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [matrix_linear_ne_zero_lem_334, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := pr g _ _ _ _ _ (fun j => ⟨IsNormLePred22 j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, h_step_hyp_44250⟩ := (exists_eq_right (p := fun S => AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) S Γ')).2 r1
  have p2 : (w₀, complexAnalyticDef_56 v₀, s₀) ∈ 𝒮 := h_step_hyp_44250.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, coreArithmeticDef_2204⟩ := coreArithmeticDef_8 c2 h_step_hyp_16924 hS p2
  have sub := fun p (hp : p ∈ _) => h_step_hyp_44250.subset (connectedComponentIn_subset 𝒮 (w₀, complexAnalyticDef_56 v₀, s₀) hp)
  obtain ⟨-, -, -, cont_sum_eq_lem_2⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨witt_subspace_eq_lem_336, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => matrix_zmod_iff_lem_16.1 (matrix_linear_le_lem_238 j _), fun w => ?_,
    fun p hp => ?_, core_arithmetic_eq_lem_8902⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((cont_sum_eq_lem_2 v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((h_step_hyp_16924 g (v j)).2 _ (((IsNormLePred22 j).mem _ (h j)).2 _ (matrix_linear_le_lem_238 j (Subgroup.inclusion g1 γ)))).2.1
    simp only [lin_indep_iff_of_mvpoly_poly_lem, matrix_linear_iff_of_mvpoly_poly_lem_2, IsAbsEqPred26, e, ((cont_sum_eq_lem_2 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (cont_sum_eq_lem_2 _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, linear_recurrence_eq_lem_228, -, -, linear_recurrence_eq_lem_836⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← linear_recurrence_eq_lem_228, ← map_one φ, ← map_sub, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836]
    split_ifs
    exacts [(matrix_zmod_iff_lem_16.1 (matrix_linear_le_lem_238 j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := abs_sum_le_of_matrix_det_lem Q core_arithmetic_exists_lem_1208 w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub coreArithmeticDef_2204
    have tensor_liouville_eq_lem := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => tensor_liouville_eq_lem s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := tensor_liouville_eq_lem q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => artin_galois_exists_lem_906 sqrtNormIntegralDef a2 core_arithmetic_eq_lem_9840 lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := matrix_linear_le_lem_1950 δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = IsAbsEqPred26 γ.1 q := Prod.ext (e'.trans (by
      rw [IsAbsEqPred26, show q.1 = _ from e, ((cont_sum_eq_lem_2 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg complexAnalyticDef_56 (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, coreArithmeticDef_2204 _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [lin_indep_iff_of_mvpoly_poly_lem, matrix_linear_iff_of_mvpoly_poly_lem_2, e, (cont_sum_eq_lem_2 _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem polynomial_rings_iff_lem_290 (sqrtNormIntegralDef : ArtinGaloisNs94) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (matrix_deriv_coeff_eq_lem : MatrixLinearNs1428.IsInjExistsPred34) (c2 : MatrixLinearNs1428.MatrixStruct112) (log_sum_prod_exists_lem : MatrixLinearNs1428.CoreArithmeticNs180) (p1 : CurveReduction.PolynomialRingsNs244)
    (coreArithmeticDef_1672 : CurveReduction.IsMatrixExistsPred210) (d1 : IsComplexAnalyticExistsPred70) (d2 : IsComplexAnalyticExistsPred12) (pr : IsMvpolyPolyAbsExistsPred10) (eqn : IsMvpolyPolyExistsPred210) (re : MvpolyPolyStruct108) (mvpoly_poly_exists_lem_76 : IsMvpolyPolyCardExistsPred32) (op : PolynomialRingsStruct452) : IsPolynomialRingsExistsPred364 :=
    fun g M m n lv => by
  classical
  choose 𝓔 CoreArithmeticNs3744 E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨matrixDef_284, R⟩ := re m
  obtain ⟨c, Eq⟩ := mvpoly_poly_exists_lem_76 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((artin_galois_exists_of_mvpoly_poly_lem_70 (MvPolynomial.X (none : Option (MatrixLinearNs1568 g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => artin_galois_exists_of_mvpoly_poly_lem_70 f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * matrixDef_284), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D IsConvexMeasureExistsPred82 => ?_⟩
  have core_arithmetic_le_lem_5742 := D.two
  have mvpolyPolyDef_182 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * matrixDef_284) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := artin_galois_mem_lem_56 D.mod
  have SchemesCurvesNs582 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have core_arithmetic_eq_lem_4396 : ∀ j, cond j τ' τ ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (cond j τ' τ) c₀ ≠ 0 ∧
      artin_galois_eq_lem_56 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_eq_hyp_3936 := D.loc.2.2.2.2.1
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self core_arithmetic_le_lem_5742).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : MatrixLinearNs1568 g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (core_arithmetic_le_lem_5742.trans xl) xl
    (pow_mul X _ matrixDef_284 ▸ (mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82) _ (artin_galois_prop_of_mvpoly_poly_lem_46 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le core_arithmetic_le_lem_5742 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      convex_measure_le_lem_1108 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have wittSubspaceDef_1026 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_le_hyp_9824 := fun Y (h : X ^ (c + 1) ≤ Y) => ((MatrixLinearNs1270.X 0).mul core_arithmetic_exists_lem_182).mono (wittSubspaceDef_1026.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := matrix_linear_eq_of_mvpoly_poly_lem coreArithmeticDef_1672 op D.mod (Q := Q) (fun φ i => polynomial_rings_eq_lem_2634 φ i _ (by
    simp [artin_galois_mem_lem_24 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) SchemesCurvesNs582 (sub_eq_zero.1 (by
      simpa using R I.u _ core_arithmetic_le_lem_1694 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_eq_hyp_3936, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, h_eq_hyp_3670, h_eq_hyp_7284⟩ := nz D.ty a1
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := log_sum_prod_exists_lem g M 𝒯 lv c₀ T₀ ((hT _).2 h_eq_hyp_3670)
  have n0 : ∀ p ∈ PolynomialRingsNs1702 T ξ, eval p.1 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, mvpoly_poly_eq_lem_1306, map_mul, aeval_X, e, artin_galois_mem_lem_24 φ (a1 _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ a1 G)] at h
    exact h2 _ ▸ h_eq_hyp_7284 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have IsNormLePred22 := fun j => b.SchemesCurvesNs32 c0 matrix_deriv_coeff_eq_lem h_step_hyp_16924 U (Γ := ArtinGaloisNs678 g M) (u1 ▸ inf_le_left) (by
    rw [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]; exact fun _ h _ h' => artin_galois_exists_lem_906 sqrtNormIntegralDef a2 core_arithmetic_eq_lem_9840 lv h h') matrix_linear_ne_zero_lem_334
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have matrix_linear_eq_lem_6810 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => matrix_linear_eq_lem_6810 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => matrix_linear_eq_lem_6810 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← CoreArithmeticNs3744 c₀ _ (core_arithmetic_eq_lem_4396 j).1 (core_arithmetic_eq_lem_4396 j).2.1 f hf, (core_arithmetic_eq_lem_4396 j).2.2, ← h_eq_hyp_3936]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [mvpoly_poly_mem_lem_304 φ a1, ← funext h2, artin_galois_eq_zero_lem_6, aeval_rename] at this
        rw [← this, ← h_eq_hyp_3936, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, h_eq_hyp_3670, n0 p hp.2 h j⟩
      rw [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]
      exact ⟨_, prod_mem_of_card_lem_18 core_arithmetic_eq_lem_9840 h_eq_hyp_3670.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84] at IsNormLePred22
  have p0 : (mvpolyPolyDef_574 fun i => val ev (T i), S) ∈ PolynomialRingsNs1702 T ξ := ⟨ev, rfl, fun i => (D.mod.mvpoly_poly_eq_lem_994 i).symm⟩
  have p1' : eval (mvpolyPolyDef_574 fun i => val ev (T i)) (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 := fun h => witt_subspace_eq_lem_336 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_le_hyp_9824 Z ((mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82)) ((mvpoly_poly_eq_lem_1306 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := core_arithmetic_exists_of_log_surj_lem sqrtNormIntegralDef a2 core_arithmetic_eq_lem_9840 h_step_hyp_16924 c0 c2 d1 d2 pr lv witt_subspace_eq_lem_336 (size p1 (artin_galois_prop_of_mvpoly_poly_lem_46 (h_le_hyp_9824 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le) (mvpolyPolyDef_182 (Nat.le_add_right _ _))))
    ((p1 _ J _ _ core_arithmetic_exists_lem_182).1.trans (mvpolyPolyDef_182 (by omega))) matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 (mvpolyPolyDef_182 (by rw [Fintype.card_fin]; omega)) core_arithmetic_eq_lem_8902 b
    (fun p hp => ⟨hp.1.trans h_eq_hyp_3936, hp.2⟩) IsNormLePred22 (v₀ := fun j => mvpolyPolySuppDef_10 (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, prod_mem_of_card_lem_18 core_arithmetic_eq_lem_9840 h_eq_hyp_3670.1 (core_arithmetic_eq_lem_4396 j).1 (core_arithmetic_eq_lem_4396 j).2.1 (core_arithmetic_eq_lem_4396 j).2.2 (n0 _ p0 p1' j)⟩
  have cont_sum_eq_lem_2 := ((d2 g).2.2.2 fun j => mvpolyPolySuppDef_10 (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (cont_sum_eq_lem_2 false)).trans ((core_arithmetic_eq_lem_9840 g).1 τ D.loc.1),
    (congrArg sym (cont_sum_eq_lem_2 true)).trans ((core_arithmetic_eq_lem_9840 g).1 τ' D.loc.2.1), rfl⟩

end MatrixLinearNs2372.ComplexAnalyticNs108.I
