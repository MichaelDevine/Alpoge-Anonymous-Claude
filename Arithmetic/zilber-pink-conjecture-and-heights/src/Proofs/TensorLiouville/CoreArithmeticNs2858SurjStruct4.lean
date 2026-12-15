import Proofs.CoreArithmetic.CoreArithmeticNs2858ConvexMeasureNe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs2858
open PureShimura PureShimura.BinaryPolynomial PureShimura.BinaryPolynomial.W Matrix Module PureShimura.L Filter
open PureShimura.Lie (Sub)

variable {n c₀ : ℕ} {L : MatrixMatrixSumStruct n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
section
variable {q : (ℕ → ℂ) →+* K} {hs : Function.Surjective q} {hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k}
  {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ}
set_option maxHeartbeats 800000 in
include hs hq in
theorem SurjStruct4 (artin_galois_iff_lem_86 : SubmoduleMatrixAbsStruct) {J} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {U : ℕ → CoreArithmeticNs3798 n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, MatrixLinearNs2226 (d k))
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, CoreArithmeticNs466 L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [CoreArithmeticNs466, not_exists, not_forall] at h
  choose x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 using h
  have hβ := fun k => (d k).threeSiteGhzOrWittVar.1
  have z : ∀ k, β k ≠ 0 := fun k z => core_arithmetic_le_lem_5916 k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := mvpoly_poly_exists_of_ideal_prime_lem hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (artin_galois_mem_lem_544 (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact core_arithmetic_le_lem_5916 k fun i => polynomial_rings_le_lem_388 hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 matrix_linear_le_lem_2088 using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => core_arithmetic_eq_lem_10100 (S := {z ∈ (d k).Z | MatrixLinearNs2588 c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [MatrixLinearNs2588, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [sum_eq_zero_lem_176]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : IsPolynomialRingsEqPred490 n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = IsArtinGaloisEventuallyPred10 q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => IsArtinGaloisEventuallyPred10 q fun k => (d k).ρ (Pi.single p 1), fun y => (matrix_sum_eq_lem_190 q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => IsArtinGaloisEventuallyPred10 q fun k => (γ k).1.1, map_one (IsArtinGaloisEventuallyPred10 q)⟩, fun _ _ => map_mul (IsArtinGaloisEventuallyPred10 q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => IsArtinGaloisEventuallyPred10 q fun k => (γ k).1.2, map_one (IsArtinGaloisEventuallyPred10 q)⟩, fun _ _ => map_mul (IsArtinGaloisEventuallyPred10 q) _ _⟩)
  refine one_mul (u q x i) ▸ convexMeasureDef_2 (hs := IsLocalRing.residue_surjective) artin_galois_iff_lem_86 matrix_eq_zero_lem_168 hQ ht (c₀ := c₀) ⟨matrix_linear_le_lem_32 hs (d · |>.Z),
    matrix_linear_le_lem_32 hs (d · |>.𝔢), matrix_linear_le_lem_32 hs (d · |>.𝔰), fun χ => IsArtinGaloisEventuallyPred10 q fun k => (d k).e χ, ρ, g.range, ⟨⟨tensor_liouville_eq_lem_612 hq (d · |>.det_has_deriv_eq_lem_2.matrixLinearDef_1370.1),
      tensor_liouville_eq_lem_612 hq (d · |>.det_has_deriv_eq_lem_2.matrixLinearDef_1370.2.1), tensor_liouville_eq_lem_612 hq (d · |>.det_has_deriv_eq_lem_2.matrixLinearDef_1370.2.2.1), (abs_ne_zero_lem_330 (d · |>.det_has_deriv_eq_lem_2.matrixLinearDef_1370.2.2.2)).trans artin_galois_mem_lem_182.ge⟩,
      ?_, ?_, (submodule_surj_eq_lem_8 hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (IsMatrixMemPred10 _) (one_smul K _)).mpr <| tensor_liouville_iff_of_matrix_lem.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, matrix_linear_le_lem_32 hs 𝔱,
      abs_ne_zero_lem_330 t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show AbsVariant _ (fun γ : g.range => γ.1.2.1) (ρ '' matrix_linear_le_lem_32 hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [artin_galois_mem_lem_182, artin_galois_mem_lem_182]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(tensor_liouville_iff_lem_54 hq).2 (p.mono fun k => (d k).det_has_deriv_eq_lem_2.polynomialRingsDef_124.1 _), (tensor_liouville_iff_lem_54 hq).2 (p.mono fun k => (d k).det_has_deriv_eq_lem_2.polynomialRingsDef_124.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).det_has_deriv_eq_lem_2.int m)).choice
    rw [← (convex_measure_eq_lem_28 hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (MatrixLinearNs2588 c₀) (matrix_eq_lem_2152 q (f · i))).mpr ?_⟩)
    exact (poly_eq_lem_200 (IsArtinGaloisEventuallyPred10 q) (fun k => ad L ℂ (f k i)) (deriv_coeff_abs_mem_lem c₀)).trans ((congrArg (IsArtinGaloisEventuallyPred10 q) (funext fun k =>
      (poly_eq_lem_200 (Pi.evalRingHom (fun _ => CoreArithmeticNs1920 n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [artin_galois_mem_lem_182, artin_galois_mem_lem_182, tensor_liouville_iff_lem_54 hq, tensor_liouville_iff_lem_54 hq]
    exact fun p => p.mono fun k => (d k).det_has_deriv_eq_lem_2.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((tensor_liouville_iff_lem_54 hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [artin_galois_mem_lem_182]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (matrix_linear_le_lem_2088 k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (matrix_sum_eq_lem_190 q c _).trans (((matrix_iff_lem_56 hq).2 e).trans (matrix_eq_lem_2152 q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => matrix_linear_mem_of_val_lem_10 (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (matrix_linear_mem_lem_2370 L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := submodule_exists_lem_2.1 (surj_iff_lem_14 q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (artin_galois_mem_lem_544.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (ArtinGaloisNs846 _) (one_smul K _)).mpr <| artin_galois_mem_lem_544.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).threeSiteGhzOrWittVar.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, matrix_iff_lem_56 hq] at e
    exact (convex_measure_eq_lem_28 hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (artin_galois_mem_lem_544.1 h).elim fun j r => tensor_liouville_iff_of_matrix_lem.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_2486, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, matrix_iff_lem_56 hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => matrix_linear_mem_of_val_lem_10 (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, tensor_liouville_eq_of_matrix_lem_6] at this
    obtain ⟨j, r⟩ := submodule_exists_lem_2.1 (this (tensor_liouville_iff_of_matrix_lem.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact tensor_liouville_iff_of_matrix_lem.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨tensor_liouville_iff_of_matrix_lem.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      tensor_liouville_iff_of_matrix_lem.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change IsArtinGaloisEventuallyPred10 q _ *ᵥ _ ∈ _ ∧ (_ → IsArtinGaloisEventuallyPred10 q _ *ᵥ _ ∈ _) ∧ IsArtinGaloisEventuallyPred10 q _ * _ = ρ (IsArtinGaloisEventuallyPred10 q _ *ᵥ _) * IsArtinGaloisEventuallyPred10 q _
    rw [matrix_sum_eq_lem_78, hρ, hρ, artin_galois_mem_lem_182, submodule_mem_lem_62 hq, submodule_mem_lem_62 hq, submodule_mem_lem_62 hq, ← map_mul, ← map_mul, matrix_iff_lem_56 hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := IsAbsExistsPred10 (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, IsArtinGaloisEventuallyPred10 q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, IsArtinGaloisEventuallyPred10 q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, h_step_hyp_43428⟩ := (tensor_liouville_iff_of_matrix_lem (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at h_step_hyp_43428
    have k : ∀ X, (1 - IsArtinGaloisEventuallyPred10 q E) * IsArtinGaloisEventuallyPred10 q X * IsArtinGaloisEventuallyPred10 q E = IsArtinGaloisEventuallyPred10 q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, tensor_liouville_iff_of_matrix_lem.2 ⟨0, by simpa using h_step_hyp_43428⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := tensor_liouville_iff_of_matrix_lem.1 l
    rw [k]
    refine (tensor_liouville_iff_of_matrix_lem_2 z).2 fun j' => ?_
    filter_upwards [p, l, h_step_hyp_43428, (matrix_iff_lem_56 hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), artin_galois_eventually_lem_82 (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ matrix_linear_le_lem_2338 (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ matrix_linear_le_lem_2338 (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((tensor_liouville_iff_of_matrix_lem_2 z).1 ((congrArg (CoreArithmeticNs930 _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((tensor_liouville_iff_of_matrix_lem_2 z).1
        ((congrArg (CoreArithmeticNs930 _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l h_step_hyp_43428 complexAnalyticDef_42 a i j₁
    have := s k _ _ _ h_step_hyp_43428 complexAnalyticDef_42 (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact surj_iff_lem_14 q x a ▸ submodule_exists_lem_2.2 ((artin_galois_mem_lem_544.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using core_arithmetic_le_lem_5742 k _ (Submodule.smul_mem _ (β k ^ j) v) w))
end
theorem tensor_liouville_prop_lem_130 (artin_galois_iff_lem_86 : SubmoduleMatrixAbsStruct) (matrix_eq_zero_lem_168 : (matrix_linear_nonempty_lem_12 L).Nonempty) : ∃ c : ℕ, ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), MatrixLinearNs2226 d →
    CoreArithmeticNs466 L O ((c.factorial * β) ^ c) U := by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (SurjStruct4 (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    artin_galois_iff_lem_86 matrix_eq_zero_lem_168.choose_spec (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k => (s k).up _) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).threeSiteGhzOrWittVar.1) (intCast_mem _ _)

theorem TensorLiouvilleNs18.mono {F G : ℕ → ℕ} (h : TensorLiouvilleNs18 F) (l : F ≤ G) : TensorLiouvilleNs18 G := fun n L ι _ _ c₀ R b h1 h2 h3 h4 matrix_eq_zero_lem_168 =>
  (h n L ι c₀ R b h1 h2 h3 h4 matrix_eq_zero_lem_168).imp fun _ p => ⟨p.1.trans (l R), p.2⟩
theorem tensor_liouville_eq_lem_174 (artin_galois_iff_lem_86 : SubmoduleMatrixAbsStruct) (v2 : PureShimuraBounds.K.MatrixLinearNs1474) {F : ℕ → ℕ} (lF : id ≤ F) (polynomial_rings_prop_lem_664 : IsCardExistsPred114 F) : TensorLiouvilleNs18 (A 1 ∘ F) :=
    fun n L ι _ _ c₀ R b h1 h2 h3 h4 matrix_eq_zero_lem_168 => by
  obtain ⟨c, h⟩ := tensor_liouville_prop_lem_130 (ι := ι) (c₀ := c₀) artin_galois_iff_lem_86 matrix_eq_zero_lem_168
  refine ⟨_, le_rfl, fun O β U d s x p q i => by_contra fun t => t ?_⟩
  exact v2 _ _ O c (b.trans (lF R)) (polynomial_rings_prop_lem_664 n L ι c₀ R b h1 h2 h3 h4) (fun x y u u' a a' m => poly_prod_iff_lem.2 ((poly_prod_iff_lem.1 m).tensor_liouville_prop_lem_2
    ((O.valuation_le_one_iff _).1 a.le) ((O.valuation_le_one_iff _).1 a'.le))) (fun β _ y m => by
      obtain ⟨U, d, s, x, p, q, i, rfl : y = _⟩ := poly_prod_iff_lem.1 m
      exact h O β U _ s x p q i) β d.threeSiteGhzOrWittVar.1 _ (poly_prod_iff_lem.2 ⟨U, d, fun _ z _ => artin_galois_mem_of_mvpoly_poly_lem_12 _ (matrix_linear_le_lem_2224 s) z t, x, p, q, i, rfl⟩)
theorem abelianHeightsDef_64 (k : ℕ) : id ≤ A k := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k
theorem matrix_linear_prop_of_matrix_det_lem_96 (artin_galois_iff_lem_86 : SubmoduleMatrixAbsStruct) (v2 : PureShimuraBounds.K.MatrixLinearNs1474) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (polynomial_rings_prop_lem_664 : IsCardExistsPred114 F) : TensorLiouvilleNs18 (IsCombinatoricsGraphLePred60 F) :=
  have lF : id ≤ F := (abelianHeightsDef_64 9).trans g.le
  (tensor_liouville_eq_lem_174 artin_galois_iff_lem_86 v2 lF polynomial_rings_prop_lem_664).mono fun R => ((abelianHeightsDef_64 8 _).trans (g.le (F R))).trans ((Function.id_le_iterate_of_id_le lF 97 _).trans_eq
    (Function.iterate_add_apply F 97 2 R).symm)

end PureShimuraBounds.CoreArithmeticNs2858
