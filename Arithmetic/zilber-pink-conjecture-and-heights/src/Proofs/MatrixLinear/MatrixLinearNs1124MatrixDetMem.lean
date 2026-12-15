import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixMatrix208
import Proofs.CoreArithmetic.MatrixLinearNs1676CoreArithmeticExists
import Proofs.WittSubspace.MatrixLinearNs1124PolynomialRings528
import Proofs.MatrixLinear.MatrixLinearNs1048MatrixEq1014

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1124
open Matrix NumberField PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676 PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (matrix_linear_mem_lem_1022)
open E.MatrixLinearNs1048 (submodule_matrix_mem_lem_6 mvpoly_poly_eq_lem_914)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 CoreArithmeticNs4008)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758

variable {D' D E : PolynomialRingsNs280} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* CoreArithmeticNs1920 D'.n ℚ} {ρ : K →+* CoreArithmeticNs1920 D.n ℚ}
  {ω : K →+* CoreArithmeticNs1920 E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : CoreArithmeticNs1920 D'.n ℚ} {g : CoreArithmeticNs1920 E.n ℚ}
theorem matrix_det_mem_lem_10 (b : IsMatrixPrimeNormExistsPred4 D' E ι N X) (i : D'.MatrixLinearNs62 D' β) (d : IsMatrixMatrixExistsPred24 N' β) : IsMatrixPrimeNormExistsPred4 D' E (ι * β) (N * N') X :=
  ⟨combinatorics_graph_eq_lem_24 b.1 d, (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (tensor_liouville_prop_lem_2.1 i.1))).trans b.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y m => by
    change submoduleMatrixMatrixDef_2 (ι * β) *ᵥ y ∈ _
    rw [matrix_eq_lem_2850, ← mulVec_mulVec]; exact b.2.2.2.1 _ (i.2.2.2 y m), b.2.2.2.2.1, b.2.2.2.2.2.trans (span_mono fun _ ⟨w, x, c, e⟩ =>
      ⟨w, β⁻¹ *ᵥ x, c, by rw [mulVec_mulVec _ (ι * β), Matrix.mul_assoc, artinGaloisDef_752 i, Matrix.mul_one, e]⟩)⟩
theorem matrix_linear_mem_lem_1216 (b : IsMatrixPrimeNormExistsPred4 D' E ι N X) (x : MatrixLinearNs312 ι g β) (m : artin_galois_iff_lem_86 β ∈ CoreArithmeticNs4008 D') : artin_galois_iff_lem_86 g ∈ CoreArithmeticNs4008 E := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := linear_recurrence_le_lem_38 (P := fun h => ∃ k ∈ CoreArithmeticNs4008 E, ∀ v, k *ᵥ submoduleMatrixMatrixDef_2 ι *ᵥ v = submoduleMatrixMatrixDef_2 ι *ᵥ h *ᵥ v) ⟨1, matrix_linear_mem_lem_1212, by simp⟩
    (fun h u ⟨k, p, q⟩ => ⟨_, matrix_linear_mem_lem_2124 p (matrix_linear_mem_lem_1518 (submoduleMatrixMatrixDef_2 ι *ᵥ u)), fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_78 (matrix_linear_eq_lem_12780 b.2.2.1 u), q]⟩) _ m
  refine (congrArg (· ∈ CoreArithmeticNs4008 E) (show k = submoduleMatrixMatrixDef_2 g from mvpolyPolyMvpolyDef_106 fun v => (submodule_iff_lem_198 (U := ⊤) (W := LinearMap.eqLocus k.mulVecLin (submoduleMatrixMatrixDef_2 g).mulVecLin)).2 (fun v _ =>
    gen b (P := ((LinearMap.eqLocus k.mulVecLin (submoduleMatrixMatrixDef_2 g).mulVecLin).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _))
      (fun w c u => ?_) v) matrix_linear_mem_lem_2534)).mp linear_recurrence_eq_lem_486
  change k *ᵥ matrix_linear_prop_of_prime_lem_26 _ = submoduleMatrixMatrixDef_2 g *ᵥ matrix_linear_prop_of_prime_lem_26 _
  rw [matrix_eq_lem_1592, x.matrix_linear_eq_lem_120 c, ← matrix_eq_lem_1592 w, ← matrix_eq_lem_1592 w, mulVec_mulVec, ← matrix_linear_eq_lem_970 linear_recurrence_eq_lem_486 (matrix_linear_eq_lem_3490 c), ← mulVec_mulVec, ← matrix_eq_lem_1592 ι, linear_recurrence_eq_lem_500, ← matrix_eq_lem_1592 ι, ← matrix_eq_lem_1592 β]
  rfl
theorem matrix_linear_exists_lem_330 (w : IsConvexMeasureExistsPred44) (z : CardStruct10) (n : ℕ) : ∃ c, ∀ (D' E : PolynomialRingsNs280) ι X W y, ConvexMeasureSitesNs2 n W D' → ConvexMeasureSitesNs2 n W E → IsMatrixPrimeNormExistsPred4 D' E ι 1 X → PureShimura.W.IsMultiplicativeSpectrumPoint D' W y →
    PureShimura.W.IsMultiplicativeSpectrumPoint E (W ^ c) (coreArithmeticDef_224 ι y) := by
  obtain ⟨c, p⟩ := matrix_linear_exists_lem_768 w z n
  obtain ⟨d, q⟩ := matrix_linear_exists_lem_1294 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := p D' W y (matrixMatrixDef_106 1) o' s (core_arithmetic_mem_lem_410 (M := 3) (one_mem _)).1 (matrix_linear_eq_lem_4126 (mvpoly_poly_mem_lem_126 _) (one_le_two.trans o.2.2.2))
    (by simp [coreArithmeticDef_224, matrixMatrixDef_106])
  obtain ⟨A, rfl⟩ := core_arithmetic_eq_of_coprime_norm_lem b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 A)).mulVecLin).ge (mem_map_of_mem witt_subspace_eq_lem_2272))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (submodule_abs_exists_lem_46 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← matrix_linear_eq_zero_lem_976] at t ⊢
    refine (le_mul_of_one_le_left (matrix_linear_le_lem_2120 m _) (Nat.one_le_cast.2 (polynomial_rings_exists_of_coeff_lem_6 o'.2.1))).trans ((matrix_linear_eq_lem_10268 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (artin_galois_le_lem_212 o.IsCoreArithmeticEqPred2 (matrix_linear_le_lem_1394 o.1 o.IsCoreArithmeticEqPred2) t (matrix_linear_le_lem_2120 s.1.1 _)).trans (computable_le_lem_16 o.IsCoreArithmeticEqPred2 (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (matrix_linear_eq_lem_12780 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (ω ι) in
def MatrixLinearNs2444 : Prop := Set.range submoduleDef_248 = (span ℤ {v | ∃ (b : 𝓞 K) (x : IsPolynomialRingsEqPred490 D'.n ℤ), v = ω b *ᵥ ι *ᵥ submoduleDef_248 x} : Set (IsPolynomialRingsEqPred490 E.n ℚ))
theorem matrix_linear_dvd_lem_20 (r : Set.range ω = IsMvpolyPolyExistsPred54 E) (l : MatrixLinearNs2444 ω ι) (x : MatrixLinearNs312 ι g β) {q : ℕ} (d : ∀ i k, (β i k).den ∣ q) : ∀ i k, (g i k).den ∣ q :=
  polynomial_rings_ne_zero_of_matrix_abs_lem (fun x => l.le ⟨x, rfl⟩) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨y, e⟩ := val_iff_lem_160 d u
    rw [x.matrix_linear_eq_lem_120 (r.le ⟨_, rfl⟩), ← mulVec_smul, ← mulVec_smul]
    exact l.ge (subset_span ⟨b, y, congrArg (_ *ᵥ ι *ᵥ ·) e.symm⟩))
theorem matrix_linear_eq_lem_8360 (r : Set.range ω = IsMvpolyPolyExistsPred54 E) (l : MatrixLinearNs2444 ω ι) (x : MatrixLinearNs312 ι g β) (d : IsMatrixMatrixExistsPred24 N β) : IsMatrixMatrixExistsPred24 N g :=
  d.imp fun _ k => ⟨k.1, k.2.1, matrix_linear_dvd_lem_20 r l x k.2.2⟩
variable (s : IsPolynomialRingsNeZeroPred D') (r' : Set.range ρ' = IsMvpolyPolyExistsPred54 D')
include s r'
theorem combinatoricsGraphDef_40 (r : Set.range ρ = IsMvpolyPolyExistsPred54 D) (b : IsMatrixPrimeNormExistsPred4 D' D α N X) (h : ∀ x, α * ρ' x = ρ (j x) * α) : MatrixLinearNs1892 ρ' ρ j α :=
  ⟨artinGaloisDef_56.1 b.2.1, h, fun _ p => gen b fun w c x => by obtain ⟨f, rfl⟩ := r.ge c; exact p f x, fun t p =>
    let ⟨_, k⟩ := MatrixLinearNs2072.ext s (s := t) fun w c => by obtain ⟨f, rfl⟩ := r'.ge c; exact p f
    (k D α N X b).imp fun _ q => ⟨q.1, fun f => q.2.1 _ (r.le ⟨f, rfl⟩)⟩⟩
theorem artin_galois_eq_lem_6310 (r : Set.range ρ = IsMvpolyPolyExistsPred54 D) (b : IsMatrixPrimeNormExistsPred4 D' D α N X) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α :=
  have : Nonempty (Fin D'.n) := ⟨⟨0, polynomial_rings_exists_of_coeff_lem_6 s⟩⟩
  IsCoreArithmeticEqPred10 (v := 1) (fun z => one_ne_zero (artinGaloisDef_56.1 b.2.1 (z.trans (mulVec_zero α).symm))) fun x => by
    obtain ⟨w, c, e⟩ := matrix_linear_exists_lem_1260 s b (r'.le ⟨x, rfl⟩)
    obtain ⟨f, rfl⟩ := r.ge c
    exact ⟨f, e⟩
variable (q : Set.range ω = IsMvpolyPolyExistsPred54 E) (b : IsMatrixPrimeNormExistsPred4 D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
theorem IsConvexMeasureLePred (r : Set.range ρ = IsMvpolyPolyExistsPred54 D) (a : IsMatrixPrimeNormExistsPred4 D' D α N' X') (k : ∀ x, α * ρ' x = ρ (j x) * α) :
    ∃ η, E.MatrixLinearNs62 D η ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  have B := combinatoricsGraphDef_40 s r' q b h
  obtain ⟨η, e1, e2, rfl, matrix_linear_eq_lem_662⟩ := logSqrtDef_10 B (combinatoricsGraphDef_40 s r' r a k)
  have c : ∀ f, ω f ∈ IsMvpolyPolyExistsPred54 E := fun f => q.le ⟨f, rfl⟩
  have c' : ∀ f, ρ f ∈ IsMvpolyPolyExistsPred54 D := fun f => r.le ⟨f, rfl⟩
  have m : ∀ x, η * ad E.L ℚ x = ad D.L ℚ (η *ᵥ x) * η := B.gen (LinearMap.eqLocus (mulLinearMap ℚ η ∘ₗ matrixDef_478 E.L ℚ)
    ((mulLinearMap ℚ).flip η ∘ₗ matrixDef_478 D.L ℚ ∘ₗ η.mulVecLin)) fun f u => show η * ad E.L ℚ _ = ad D.L ℚ (η *ᵥ _) * η by
      rw [submodule_matrix_mem_lem_6 (mvpoly_poly_eq_lem_914.2 (c f)), mulVec_mulVec _ η, matrix_linear_eq_lem_662, ← mulVec_mulVec, submodule_matrix_mem_lem_6 (mvpoly_poly_eq_lem_914.2 (c' f)), ← Matrix.mul_assoc, matrix_linear_eq_lem_662,
        Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec]
      refine congrArg _ (B.ext fun g => ?_)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω g), ← c g, Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc η, matrix_linear_eq_lem_662, Matrix.mul_assoc,
        ← Matrix.mul_assoc η, a.2.2.1, ← Matrix.mul_assoc, c' g, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc η, matrix_linear_eq_lem_662,
        Matrix.mul_assoc]
  refine ⟨η, ⟨artinGaloisDef_56.2 e1, by simpa using e2, m, fun x p => ?_⟩, rfl, matrix_linear_eq_lem_662⟩
  obtain ⟨v, -, rfl, -⟩ := combinatorics_graph_exists_lem_98 (b.2.2.2.1 _ matrix_linear_mem_lem_1022) p
  refine (congrArg (· ∈ D.X) (matrix_linear_eq_of_matrix_lem_78 (matrix_linear_eq_lem_12780 m v) _)).mpr (cont_mem_lem_18 _ ?_)
  exact (congrArg (· ∈ D.X) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (matrix_eq_lem_2850 η ι).symm))).mpr (a.2.2.2.1 _ matrix_linear_mem_lem_1022)
theorem artin_galois_eq_lem_6632 (i : D'.MatrixLinearNs62 D' β) (d : IsMatrixMatrixExistsPred24 N' β) (c : ∀ w ∈ IsMvpolyPolyExistsPred54 D', w * β = β * w) : ∃ g, E.MatrixLinearNs62 E g ∧ MatrixLinearNs312 ι g β :=
  (IsConvexMeasureLePred s r' q b h q (matrix_det_mem_lem_10 b i d) fun x => by rw [Matrix.mul_assoc, ← c _ (r'.le ⟨x, rfl⟩), ← Matrix.mul_assoc, h, Matrix.mul_assoc]).imp
    fun g p => ⟨p.1, p.2.1, fun w m => by obtain ⟨f, rfl⟩ := q.ge m; exact (p.2.2 f).symm⟩
theorem polynomial_rings_prop_lem_952 (l : MatrixLinearNs2444 ω ι) {M : ℕ} (m0 : 0 < M) (d : 3 ∣ M) : ∀ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, ∃ γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ * ι = ι * matrixMatrixDef_106 γ' := fun γ m => by
  obtain ⟨i, B, e⟩ := core_arithmetic_mem_lem_410 m
  obtain ⟨g, g1, g2⟩ := artin_galois_eq_lem_6632 s r' q b h i (mvpoly_poly_mem_lem_126 _) (matrix_linear_eq_lem_7170 d m)
  obtain ⟨g', -, coreArithmeticDef_2204⟩ := artin_galois_eq_lem_6632 s r' q b h (core_arithmetic_mem_lem_410 (inv_mem m)).1 (mvpoly_poly_mem_lem_126 _) (matrix_linear_eq_lem_7170 d (inv_mem m))
  have z : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨γ₁, p, rfl⟩ := matrix_linear_exists_lem_1124 (M := M) g1.2.2 (MatrixLinearNs312.eq b (g2.mul coreArithmeticDef_2204) .mvpoly_poly_eq_lem (matrix_linear_mem_lem_2120 γ).1) (matrix_linear_eq_lem_8360 q l coreArithmeticDef_2204 (mvpoly_poly_mem_lem_126 _))
    (matrix_linear_eq_lem_8360 q l ((g2.core_arithmetic_prop_lem_12 .mvpoly_poly_eq_lem).smul (M : ℚ)⁻¹) (by rw [e, add_sub_cancel_left, inv_smul_smul₀ z]; exact mvpoly_poly_mem_lem_126 B))
    (by rw [smul_inv_smul₀ z, add_sub_cancel])
  exact ⟨γ₁, p, g2.1⟩
theorem absDef_2 (l : MatrixLinearNs2444 ω ι) {t' l' t} {B : ℕ} (e : t * ι = ι * t') (f : SchemesCurvesNs922 D' B t' l') : ∃ l, SchemesCurvesNs922 E B t l ∧ l * ι = ι * l' := by
  obtain ⟨β, ⟨i, m, d⟩, f⟩ := f
  obtain ⟨g, g1, g2⟩ := artin_galois_eq_lem_6632 s r' q b h i d (artin_galois_mem_lem_486 m)
  have u : g * t * g⁻¹ * g = g * t := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (artinGaloisDef_752 g1), Matrix.mul_one]
  refine ⟨_, ⟨g, ⟨g1, matrix_linear_mem_lem_1216 b g2 m, matrix_linear_eq_lem_8360 q l g2 d⟩, u⟩, ?_⟩
  rw [← Matrix.mul_one l', ← artinGaloisDef_752 i, ← Matrix.mul_assoc l', f, ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← g2.1, Matrix.mul_assoc g ι,
    ← e, ← Matrix.mul_assoc g t]
  conv_rhs => rw [← u, Matrix.mul_assoc _ g, g2.1, Matrix.mul_assoc, Matrix.mul_assoc ι, artinGaloisDef_752 i, Matrix.mul_one]
omit s r' q b h
theorem computable_abs_exists_lem (w : IsConvexMeasureExistsPred44) (z : CardStruct10) (abs_lt_lem_58 : IsCoreArithmeticExistsPred442) : CoreArithmeticNs3740.IsIdealPrimeExistsPred32 := fun n => by
  classical
  obtain ⟨c, sp⟩ := matrix_linear_exists_lem_330 w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, IsMatrixPrimeNormExistsPred4 D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (polynomial_rings_exists_of_coeff_lem_6 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := polynomialRingsDef_528 s
  obtain ⟨K', _, _, -, ρ', r', linear_recurrence_eq_lem_372, -⟩ := polynomialRingsDef_528 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, polynomial_rings_exists_of_coeff_lem_6 s'⟩⟩
  have core_arithmetic_iff_lem_206 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 using fun j : K' →+* K => E.MatrixLinearNs1048.ideal_exists_of_prime_lem s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, core_arithmetic_iff_lem_206, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, core_arithmetic_iff_lem_206 _, and_self]
  replace matrix_linear_eq_lem_8308 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, core_arithmetic_iff_lem_206 _] using matrix_linear_eq_lem_8308 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := mvpoly_poly_exists_lem_262 K' K
  have IsCombinatoricsGraphLePred60 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have core_arithmetic_eq_lem_20322 : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (linear_recurrence_eq_lem_372.trans (l'.trans l)))), Int.natAbs_pos.2 linear_recurrence_eq_lem_320,
    (IsCombinatoricsGraphLePred60 b₀.2.2.2.2.1).trans ((u1 _ _).trans (core_arithmetic_eq_lem_20322 X)), Nat.div_pos l' (polynomial_rings_exists_of_coeff_lem_6 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := artin_galois_eq_lem_6310 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := IsConvexMeasureLePred s' r' (matrix_linear_eq_lem_662 j) (e2 j) (matrix_linear_eq_lem_8308 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, polynomial_rings_ne_zero_of_matrix_abs_lem (fun x => (core_arithmetic_eq_lem_18972 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := val_iff_lem_160 d x
    obtain ⟨A, f⟩ := linear_recurrence_eq_lem_844 _ ((matrix_linear_mem_lem_2370 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (matrix_ne_zero_lem_2 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have core_arithmetic_le_lem_1694 : ∀ B, |(matrix_linear_mem_lem_2370 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((matrix_linear_eq_lem_9940 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (linear_recurrence_eq_lem_500.trans ((Nat.pow_le_pow_left (IsCombinatoricsGraphLePred60 b₀.2.2.2.2.1) _).trans (up (linear_recurrence_eq_lem_486.trans l)))) (IsCombinatoricsGraphLePred60 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (core_arithmetic_le_lem_1694 0).trans (Nat.cast_le.2 (core_arithmetic_eq_lem_20322 X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (abs_lt_lem_58 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (polynomial_rings_prop_lem_952 s' r' (matrix_linear_eq_lem_662 j) (e2 j) (matrix_linear_eq_lem_8308 j) (core_arithmetic_eq_lem_18972 j) a.pos.2.1 a.pos.2.2.1) (a.polynomial_rings_iff_lem_218 i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, coreArithmeticDef_2204⟩, artin_galois_eq_lem_10278⟩, artin_galois_eq_lem_1364⟩ := absDef_2 s' r' (matrix_linear_eq_lem_662 j) (e2 j) (matrix_linear_eq_lem_8308 j) (core_arithmetic_eq_lem_18972 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, matrix_linear_eq_lem_4126 coreArithmeticDef_2204 (le_trans (by omega) (core_arithmetic_eq_lem_20322 _))⟩, artin_galois_eq_lem_10278⟩, ?_, abelian_heights_le_lem_1046 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, core_arithmetic_le_lem_1694 B, by omega⟩ (e2 j) (abelian_heights_le_lem_1046 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change submoduleMatrixMatrixDef_2 l₁ *ᵥ submoduleMatrixMatrixDef_2 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← matrix_eq_lem_2850, artin_galois_eq_lem_1364, matrix_eq_lem_2850, ← mulVec_mulVec]
  exact congrArg _ e

end PureShimura.MatrixLinearNs1124
