import Proofs.MatrixLinear.PMatrixLinearEqPart5

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem WittSubspaceNs8)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n N : ℕ} {c c' : MatrixLinearNs44 μ n} {A A' F : Type} [CommRing A] [CommRing A'] [CommRing F]
  {P : MatrixLinearNs1610 A N n} {P' : MatrixLinearNs1610 A' N n} {𝓔 h_matrix_hyp_56 : Matrix (Fin N) (Fin D.n) μ.M}

theorem artin_galois_prop_of_det_lem_2 {φ : A →+* μ.M} (re : Real c P φ 𝓔) {α : CoreArithmeticNs1920 D.n ℚ} (h : D.Hom D α) (u : IsUnit (coeff_deg_sum_mem_lem α).det) {π} (p : μ.MatrixLinearNs760 α π) :
    Real (pull c u p) P ((π : μ.M →+* μ.M).comp φ) (𝓔.map π * (coeff_deg_sum_mem_lem α).map (algebraMap ℂ μ.M)) := by
  obtain ⟨Y, e⟩ := matrix_eq_lem_28 re.lie.1
  have l : ∀ x, (coeff_deg_sum_mem_lem α).map (algebraMap ℂ μ.M) * ad D.L μ.M x = ad D.L μ.M ((coeff_deg_sum_mem_lem α).map (algebraMap ℂ μ.M) *ᵥ x) *
      (coeff_deg_sum_mem_lem α).map (algebraMap ℂ μ.M) := by
    have := core_arithmetic_eq_of_matrix_lem_398 h.1 ((algebraMap ℂ μ.M).comp (Rat.castHom ℂ))
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this
  refine ⟨fun b => ⟨congrArg π (re.co b).1, fun a => (congrArg π ((re.co b).2.1 a)).trans (det_eq_lem_286 _ _).symm, ?_, ?_⟩,
    card_exists_of_matrix_lem_2 (X := (coeff_deg_sum_mem_lem α)⁻¹.map (algebraMap ℂ μ.M) * Y.map π) ?_, fun x => ?_⟩
  · rw [matrix_linear_eq_of_det_lem_74, ← (re.co b).2.2.1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm)
  · refine (matrix_eq_lem_466 (((pull c u p).δ b).restrictScalars ℤ) _ _).trans ?_
    rw [show ((coeff_deg_sum_mem_lem α).map (algebraMap ℂ μ.M)).map (((pull c u p).δ b).restrictScalars ℤ) = 0 from Matrix.ext fun _ _ =>
      ((pull c u p).δ b).map_algebraMap _, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
    exact congrArg (· * _) ((Matrix.ext fun _ _ => det_eq_lem_286 _ _ : _ = (𝓔.map (c.δ b)).map π).trans
      ((congrArg (·.map π) (re.co b).2.2.2).trans Matrix.map_mul))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.map π), ← Matrix.map_mul, mul_nonsing_inv _ u,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := core_arithmetic_eq_of_matrix_lem_398 re.lie.2 (π : μ.M →+* μ.M) ((coeff_deg_sum_mem_lem α).map (algebraMap ℂ μ.M) *ᵥ x)
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    rw [Matrix.mul_assoc, l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact congrArg (· * _) this

theorem sum_eq_lem_2072 (j : Fin n) (r : IsPolynomialRingsEqPred490 D.n μ.M) : c'.δ j ∘ r = ∑ i, c'.δ j (c.t i) • c.δ i ∘ r :=
  funext fun k => by rw [Finset.sum_apply]; exact sum_eq_lem_792 c c' j _
theorem sum_exists_lem_66 (b : Fin n) : c'.row [] b = ∑ i, c.δ i (c'.t b) • c.row [] i :=
  funext fun k => by rw [Finset.sum_apply]; exact (c.ch _ _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
variable {ψ : F →+* μ.M} {φ : A →+* F} {φ' : A' →+* F}
theorem artin_galois_eq_lem_6394 (h_eq_hyp_5822 : P'.ConvexMeasureSitesNs2) (re : Real c P (ψ.comp φ) 𝓔) (h_step_hyp_18006 : Real c' P' (ψ.comp φ') h_matrix_hyp_56)
    (s : ∀ i f, c.δ i (ψ f) ∈ ψ.range) (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e : CoreArithmeticNs1920 N F, h_matrix_hyp_56 = e.map ψ * 𝓔 := by
  let U : AddSubmonoid (IsPolynomialRingsEqPred490 D.n μ.M) := ⟨⟨{r | ∃ e : IsPolynomialRingsEqPred490 N F, r = (ψ ∘ e) ᵥ* 𝓔}, by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', (add_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_add ψ _ _).symm))⟩⟩,
    0, (zero_vecMul _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_zero ψ).symm))⟩
  have matrix_linear_le_lem_2338 : ∀ a ∈ ψ.range, ∀ r ∈ U, a • r ∈ U := by
    rintro _ ⟨a, rfl⟩ _ ⟨e, rfl⟩
    exact ⟨a • e, (smul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_mul ψ _ _).symm))⟩
  choose e he using matrix_linear_mem_lem_2720 h_eq_hyp_5822 h_step_hyp_18006 U (fun a => matrix_linear_le_lem_2338 _ ⟨_, rfl⟩) fun w b => by
    induction w with
    | nil => exact sum_exists_lem_66 (c := c) b ▸ U.sum_mem fun i _ => matrix_linear_le_lem_2338 _ ((h_step_hyp_18006.co b).1 ▸ s i _) _ ⟨φ ∘ P.l i, (re.co i).2.2.1.symm⟩
    | cons j w ih =>
      refine (congrArg (· ∈ U) (sum_eq_lem_2072 (c := c) j _)).mpr (U.sum_mem fun i _ => matrix_linear_le_lem_2338 _ ((re.co i).1 ▸ s' j _) _ ?_)
      obtain ⟨e, he⟩ := ih
      choose f hf using fun k => s i (e k)
      refine (congrArg (· ∈ U) ((congrArg (c.δ i ∘ ·) he).trans (matrix_sum_eq_lem_150 ((c.δ i).restrictScalars ℤ) _ 𝓔))).mpr
        (U.add_mem ⟨f, congrArg (· ᵥ* 𝓔) (funext hf).symm⟩ ⟨e ᵥ* (P.Γ i).map φ, (congrArg _ (re.co i).2.2.2).trans ?_⟩)
      exact (vecMul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun k => (ψ.map_vecMul _ _ k).symm))
  exact ⟨of e, Matrix.ext fun i => congrFun (he i)⟩

theorem artinGaloisDef_16 (artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (inj : Function.Injective ψ) (ok : P.ConvexMeasureSitesNs2) (h_eq_hyp_5822 : P'.ConvexMeasureSitesNs2) (re : Real c P (ψ.comp φ) 𝓔)
    (h_step_hyp_18006 : Real c' P' (ψ.comp φ') h_matrix_hyp_56) {d : Fin n → Derivation ℤ F F} (s : ∀ i f, ψ (d i f) = c.δ i (ψ f))
    (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e, P.ArtinGaloisNs82 φ P' φ' d e ∧ h_matrix_hyp_56 = e.map ψ * 𝓔 := by
  obtain ⟨e, he⟩ := artin_galois_eq_lem_6394 h_eq_hyp_5822 re h_step_hyp_18006 (fun i f => ⟨_, s i f⟩) s'
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := artin_galois_eq_lem_6394 ok h_step_hyp_18006 re s' fun i f => ⟨_, s i f⟩
  obtain ⟨Y, hY⟩ := matrix_eq_lem_28 re.lie.1
  obtain ⟨Y', hY'⟩ := matrix_eq_lem_28 h_step_hyp_18006.lie.1
  have t : ∀ i b, ψ (d i (φ' (P'.t b))) = c.δ i (c'.t b) := fun i b => (s i _).trans (congrArg _ (h_step_hyp_18006.co b).1)
  have am : ∀ x, (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := matrix_eq_lem_374 ψ _
  have am' : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := matrix_eq_lem_374 ψ _
  have mvpolyPolyMvpolyDef_202 : ∀ x, h_matrix_hyp_56 *ᵥ Y *ᵥ (ψ ∘ x) = ψ ∘ (e *ᵥ x) := fun x => by
    rw [mulVec_mulVec, he, Matrix.mul_assoc, hY, mul_one, sum_eq_lem_322]
  have polynomial_rings_eq_lem : ∀ {ι κ : Type} {S T : Matrix ι κ F}, S.map ψ = T.map ψ → S = T := fun h => map_injective inj h
  refine ⟨e, ⟨fun i => ⟨fun a => inj ((s i _).trans ((re.co i).2.1 a).symm), fun a => inj ?_⟩, ⟨.of_mul_eq_one e'
    (polynomial_rings_eq_lem (matrix_linear_eq_of_ideal_lem hY' ?_)), fun x => polynomial_rings_eq_lem (matrix_linear_eq_of_ideal_lem hY ?_)⟩, inj.comp_left ?_, fun i => polynomial_rings_eq_lem (matrix_linear_eq_of_ideal_lem hY ?_),
    polynomial_rings_eq_lem (matrix_linear_eq_of_ideal_lem hY (Matrix.ext fun b => congrFun ?_))⟩, he⟩
  · rw [s, sum_eq_lem_792 c' c, map_sum]
    exact sum_congr rfl fun j _ => ((map_mul _ _ _).trans (congrArg₂ _ (t i j) ((h_step_hyp_18006.co j).2.1 a))).symm
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← matrix_linear_eq_zero_lem_1192, ← he, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · have := re.lie.2 (Y *ᵥ (ψ ∘ x))
    rw [mulVec_mulVec, hY, one_mulVec] at this
    rw [Matrix.map_mul, Matrix.map_mul, am, am', Matrix.mul_assoc, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← he, h_step_hyp_18006.lie.2, mvpolyPolyMvpolyDef_202]
  · obtain ⟨a0, a1⟩ := matrix_linear_eq_zero_of_matrix_lem_64 ok re hY
    obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := matrix_linear_eq_zero_of_matrix_lem_64 h_eq_hyp_5822 h_step_hyp_18006 hY'
    have := matrix_abs_eq_zero_lem_4 h_eq_hyp_5822 h_step_hyp_18006 ((det_prop_of_matrix_card_lem_6 c' artinGaloisDef_260 idealSubmoduleDef matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986).2.2 (Y *ᵥ (ψ.comp φ ∘ P.h) - Y' *ᵥ (ψ.comp φ' ∘ P'.h)) fun u b l => by
      rw [dotProduct_sub]
      match u, l with
      | [], _ =>
        rw [matrix_linear_eq_lem_4104, sum_exists_lem_66 (c := c) b]
        simp only [sum_dotProduct, smul_dotProduct, a0, smul_zero, sum_const_zero, sub_zero]
      | [i], _ =>
        have q : ∀ j, c.δ j ∘ c'.row [] b = ∑ a, (c.δ a (c'.t b) • c.row [j] a + c.δ j (c.δ a (c'.t b)) • c.row [] a) := fun j =>
          funext fun k => by
            rw [sum_exists_lem_66 (c := c) b, Function.comp_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
            exact sum_congr rfl fun a _ => ((c.δ j).leibniz _ _).trans (congrArg _ (mul_comm _ _))
        rw [mvpoly_poly_eq_lem_1986, show c'.row [i] b = _ from sum_eq_lem_2072 (c := c) i (c'.row [] b)]
        simp only [q, sum_dotProduct, smul_dotProduct, add_dotProduct, a0, a1, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_neg,
          mul_one, sum_ite_eq, mem_univ, if_true, sum_neg_distrib, ← sum_eq_lem_792 c c', c'.dt]
        split_ifs <;> simp)
    rw [mulVec_mulVec, h_step_hyp_18006.lie.2, ← mulVec_mulVec, mulVec_sub h_matrix_hyp_56, mulVec_mulVec _ h_matrix_hyp_56 Y', hY', one_mulVec,
      show h_matrix_hyp_56 *ᵥ Y *ᵥ (ψ.comp φ ∘ P.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) from mvpolyPolyMvpolyDef_202 (φ ∘ P.h)] at this
    have q : ψ ∘ (e *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) - ψ.comp φ' ∘ P'.h := funext fun i => map_sub ψ _ _
    beta_reduce
    rw [sum_eq_lem_322, am', q]
    exact this
  · have a := matrix_eq_lem_466 ((c.δ i).restrictScalars ℤ) (e.map ψ) 𝓔
    rw [← he, show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (re.co i).2.2.2] at a
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he,
      show (e.map (d i)).map ψ = (e.map ψ).map ((c.δ i).restrictScalars ℤ) from Matrix.ext fun _ _ => s i _,
      show (P'.convex_measure_le_lem_46 φ' (d i)).map ψ = ∑ j, c.δ i (c'.t j) • (P'.Γ j).map (ψ.comp φ') from Matrix.ext fun _ _ => by
        simp [MatrixLinearNs1610.convex_measure_le_lem_46, Matrix.sum_apply, t], Matrix.sum_mul]
    simp only [Matrix.smul_mul, fun j => (h_step_hyp_18006.co j).2.2.2.symm]
    exact a.symm.trans (Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact sum_eq_lem_792 c' c i _)
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he]
    exact (h_step_hyp_18006.co b).2.2.1.trans ((sum_exists_lem_66 (c := c) b).trans ((sum_congr rfl fun i _ =>
      congrArg₂ _ (t i b).symm (re.co i).2.2.1.symm).trans (vecMul_eq_sum _ _).symm))

theorem surj_eq_lem_18 {T : CombinatoricsGraphNs618} (va : IsFinrankLogAbsExistsPred) {g : T.G} {π} (p : PolynomialRingsNs1260 g π) : Function.Surjective π := fun f =>
  let ⟨π', q, _⟩ := (va T).2.1 g⁻¹
  ⟨π' f, T.φ.injective (by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective T.R (T.φ f)
    rw [p, q, ← e, map_div₀, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470]
    simp [← AlgEquiv.mul_apply, ← map_mul])⟩

theorem artin_galois_eq_lem_8704 (artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448) (va : IsFinrankLogAbsExistsPred) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) : IsMatrixLinearExistsPred510 :=
    fun T D o m K μ ψ N n a a' c c' A A' P P' 𝓔 h_matrix_hyp_56 g π π' _ ok h_eq_hyp_5822 _ _ s re h_step_hyp_18006 p p' e => by
  obtain ⟨_, -, h, -⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  have := artin_galois_prop_of_det_lem_2 h_step_hyp_18006 h (matrix_det_eq_lem_236 g) p'
  rw [show RingHom.comp _ _ = ψ.comp (π.comp A'.subtype) from RingHom.ext fun f => (e f).symm] at this
  exact artinGaloisDef_16 artinGaloisDef_260 idealSubmoduleDef ψ.injective ok h_eq_hyp_5822 re this (fun i f => (s i f).1) fun i => (surj_eq_lem_18 va p).forall.2 fun f =>
    ⟨π (a'.d i f), by rw [e, e, (s i f).2]; exact (det_eq_lem_286 _ _).symm⟩

theorem combinatorics_graph_le_lem_2032 {φ : A' →+* μ.M} {ι : A →+* A'} {𝒬} (up : P.CoreArithmeticNs3786 ι 𝒬 P') (re : Real c P' φ 𝓔) : Real c P (φ.comp ι) 𝓔 :=
  let ⟨_, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, _, h_lt_hyp_1872⟩ := up
  ⟨fun b => ⟨(congrArg φ (h_lt_hyp_1872 b).1).symm.trans (re.co b).1, fun a => (congrArg φ ((h_lt_hyp_1872 b).2.2 a)).symm.trans ((re.co b).2.1 _),
    (core_arithmetic_eq_lem_20322 ▸ (re.co b).2.2.1 :), ((h_lt_hyp_1872 b).2.1 ▸ (re.co b).2.2.2 :)⟩, re.lie.1, fun x => (re.lie.2 x).trans (by
      simp only [MatrixLinearNs1610.ad, wittMvpolyPolyDef_84]; rfl)⟩
theorem artin_galois_eq_lem_728 {φ : A →+* μ.M} (ok : P.ConvexMeasureSitesNs2) (re : Real c P φ 𝓔) {π : μ.M →+* μ.M} {G : CoreArithmeticNs1920 D.n μ.M} (fx : ∀ f, π (φ f) = φ f)
    (h : ∀ w b, (π ∘ c.row w b) ᵥ* G = c.row w b) : 𝓔.map π * G = 𝓔 := Matrix.ext fun i => congrFun (matrix_linear_mem_lem_2720 ok re
  ⟨⟨{r | (π ∘ r) ᵥ* G = r}, fun {r r'} (a : _ = _) (b : _ = _) => show _ = _ by
    rw [show π ∘ (r + r') = π ∘ r + π ∘ r' from funext fun _ => map_add π _ _, add_vecMul, a, b]⟩, show _ = _ by
      rw [show π ∘ (0 : IsPolynomialRingsEqPred490 D.n μ.M) = 0 from funext fun _ => map_zero π, zero_vecMul]⟩ (fun f r (a : _ = _) => show _ = _ by
        rw [show π ∘ (φ f • r) = φ f • π ∘ r from funext fun _ => by simp [fx], smul_vecMul, a]) h i)
theorem matrix_eq_lem_2716 {s : WittSubspaceNs8} {P : MatrixLinearNs1610 A s.N n} {ε : A →+* A'} {g} (h : ArtinGaloisNs1534 P ε g) (σ : A' →+* F) : ArtinGaloisNs1534 P (σ.comp ε) (g.map σ) :=
  ⟨h.1.map σ.mapMatrix, fun x => by
    have := core_arithmetic_eq_of_matrix_lem_398 h.2.1 σ x
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this, by
    have := congrArg (·.map σ) h.2.2
    simp only [Matrix.map_mul, MatrixLinearNs1610.ad, matrix_eq_lem_374, core_arithmetic_eq_lem_13930] at this
    exact this⟩

theorem tau_2 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (va : IsFinrankLogAbsExistsPred) (core_arithmetic_eq_lem_10620 : IsMatrixLinearEqPred740) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (nn : IsCoprimeMemPred4) (fr : IsMatrixLinearExistsPred404) : MvpolyPolyContStruct4 :=
    fun D s l H ν 𝒬 E₀ sh matrixMatrixDef_114 T o m K μ ψ a c x L P 𝓔 abs_exists_lem_148 polynomial_rings_eq_lem_3886 matrixDef_332 hL ok re => by
  have r := polynomial_rings_eq_lem_3886 x matrixDef_332
  have hy := r.1
  obtain ⟨⟨h_computable_hyp_24, core_arithmetic_iff_lem_206⟩, ⟨𝒟, core_arithmetic_le_lem_2850⟩, -⟩ := sh.inv
  replace core_arithmetic_iff_lem_206 := fun g => (core_arithmetic_iff_lem_206 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h_computable_hyp_24.factorial_ne_zero)⟩ g).1
  obtain ⟨X, hX⟩ := matrix_eq_lem_28 matrixMatrixDef_114.2.1.1
  obtain ⟨S, hS⟩ := core_arithmetic_eq_lem_10620 _ _ L P ∅ ok
  have pt : ∀ y, c.MatrixLinearNs2330 y → (∀ f : S, ψ f.1 ∈ μ.O y) → IsUnit (𝓔 * X.map (algebraMap ℂ μ.M)).det ∧ ∀ Q ∈ 𝒬, ∀ j, ∃ z,
      PolynomialRingsNs1928 μ y ((artin_galois_le_lem_2234 (Int.castRingHom _) (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ Q).coeff j) z ∧ (D.CombinatoricsGraphNs366 y → IsAlgebraic ℚ z) := fun y r h => by
    obtain ⟨η, e⟩ := (μ.hom y r.1).1
    let B := (μ.O y).toSubring.comap (ψ.comp L.subtype)
    obtain ⟨P₁, h_step_hyp_35076, up⟩ := hS B B.subtype Subtype.val_injective (fun f p => ⟨⟨f, h ⟨f, p⟩⟩, rfl⟩) fun i f =>
      ⟨⟨_, (congrArg (· ∈ μ.O y) ((re.co i).2.1 f)).mpr ((r.2 i).2 _ f.2)⟩, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : B →+* ℂ, ∀ f, μ.val y (ψ f.1) = ε f :=
      ⟨η.toRingHom.comp (((ψ.comp L.subtype).comp B.subtype).codRestrict (μ.O y) fun f => f.2), fun f => (e ⟨_, f.2⟩).symm⟩
    obtain ⟨p, ⟨g, k, m, gi, q⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh matrixMatrixDef_114 K μ c B P₁ _ 𝓔 y ε h_step_hyp_35076 (combinatorics_graph_le_lem_2032 up re) r fun f => ⟨f.2, hε f⟩
    have q' : g * (𝓔.map (μ.val y) * X) = k := by rw [← Matrix.mul_assoc, q, Matrix.mul_assoc, hX, mul_one]
    have d := right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (q' ▸ ((isUnit_iff_isUnit_det _).1 ((core_arithmetic_iff_lem_206 k).1 m).1.1).ne_zero))
    obtain ⟨u, w⟩ := (MatrixLinearNs1360.mul r.1 (S' := 𝓔.map (μ.val y)) (fun i j => ⟨p i j, rfl⟩) (.const r.1 X)).core_arithmetic_eq_lem_90 r.1 d
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := lift r.1 w e
    refine ⟨u, fun Q a j => ⟨(artin_galois_le_lem_2234 (Int.castRingHom ℂ) g Q).coeff j, ?_, fun cm => ?_⟩⟩
    · rw [← mul_nonsing_inv_cancel_right _ g d.isUnit, q', matrix_linear_eq_lem_10842, ((core_arithmetic_iff_lem_206 k).1 m).2 Q a, matrix_linear_eq_lem_1518, ← abelianHeightsDef_260, ← complexAnalyticDef_38,
        RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
        RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← mvpoly_poly_eq_lem_1088, ← mvpoly_poly_eq_lem_1088, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      exact ⟨Subtype.property _, (e _).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge r.1
    have matrix_linear_le_lem_368 : Countable AlgebraicNumbers.toSubfield :=
      ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgebraicNumbers) => mem_algebraicClosure_iff.1 a).to_subtype
    have b : _ ∈ algebraicClosure AlgebraicNumbers ℂ := mem_algebraicClosure_iff.2 ((a2 _ matrix_linear_le_lem_368).2.1 ((artin_galois_le_lem_2234 (Int.castRingHom ℂ) g Q).coeff j)
      ((𝒟.finite_toSet.image fun δ => (artin_galois_le_lem_2234 (Int.castRingHom ℂ) (coeff_deg_sum_mem_lem δ * g) Q).coeff j).countable.mono (by
        rintro _ ⟨σ, f, rfl⟩
        have g' := matrix_eq_lem_2716 gi σ.toRingHom
        rw [show σ.toRingHom.comp ε = ε from RingHom.ext fun b => f _ (mem_algebraicClosure_iff.2
          (abs_exists_lem_148.cm x cm _ _ ((abs_exists_lem_148.val _ _ _).2 ⟨b.2, hε b⟩)))] at g'
        have u := (isUnit_iff_isUnit_det _).1 gi.1
        obtain ⟨δ, p, k, m, t⟩ := core_arithmetic_le_lem_2850 (g.map σ.toRingHom * g⁻¹) ⟨g'.1.mul (isUnit_nonsing_inv_iff.2 gi.1), fun z => by
          obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 z
          refine gi.1.mul_right_cancel ?_
          rw [← sh.submodule_eq_lem_354.1, mul_assoc _ _ g, ← gi.2.1, mulVec_mulVec, mul_assoc _ _ g, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
            g'.2.1]⟩
        refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin s.N) ℂ => x.coeff j) ?_)
          (MvPolynomial.coeff_map σ.toRingHom (artin_galois_le_lem_2234 (Int.castRingHom ℂ) g Q) j)⟩
        rw [mvpoly_poly_eq_lem_1088, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), ← nonsing_inv_mul_cancel_right _ (g.map _) u, t,
          mul_assoc, matrix_linear_eq_lem_10842 _ k, ((core_arithmetic_iff_lem_206 k).1 m).2 Q a, matrix_linear_eq_lem_1518])))
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at b
    obtain ⟨z, b⟩ := b
    exact b ▸ mem_algebraicClosure_iff.1 z.2
  have lm := submodule_le_lem_226 abs_exists_lem_148 hL
  obtain ⟨u, p0⟩ := pt _ r fun f => lm f
  have nb := ((matrix_linear_eventually_lem_54 r).and (matrix_linear_eventually_lem_172 hy fun f : S => lm f)).mono fun y h => (pt y h.1 h.2).2
  have core_arithmetic_le_lem_1694 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w : (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) := by
    refine (congrArg _ (ext_of_mulVec_single fun j => ?_)).trans (Matrix.nonsing_inv_mul_cancel_left _ _ u)
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← mulVec_mulVec]
    refine matrix_abs_eq_zero_lem_4 ok re fun w b => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (Eq.trans (congrArg _ (funext fun i => ?_))
      ((idealSubmoduleDef D K μ _ c).1 (Pi.single j 1 - (X * E₀) *ᵥ Pi.single j 1) ((matrixMatrixDef_114.2.1.2.2.1 _).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self])) w b)))
    simp only [mulVec_single_one, Function.comp_apply, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite (algebraMap ℂ μ.M),
      map_one, map_zero]
    rfl
  generalize (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = W at p0 nb core_arithmetic_le_lem_1694 w
  suffices ∀ Q ∈ 𝒬, ∃ τ, MvPolynomial.map (ψ.comp L.subtype) τ = artin_galois_le_lem_2234 (Int.castRingHom _) W Q by
    choose! τ h using this
    exact ⟨τ, fun Q a => by rw [← matrix_linear_eq_lem_1518, h Q a, ← matrix_linear_eq_lem_10842, w]⟩
  refine fun Q q => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => ?_
  obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
  obtain ⟨k, z, g, f, li, ⟨i, matrixLinearDef_936⟩, h⟩ := sum_exists_lem_8 abs_exists_lem_148 hL (fun _ : Unit => (artin_galois_le_lem_2234 (Int.castRingHom _) W Q).coeff j) fun _ =>
    ⟨(p0 Q q j).choose_spec.1.1, fun γ p π t => (MvPolynomial.coeff_map (π : μ.M →+* μ.M) (artin_galois_le_lem_2234 (Int.castRingHom _) W Q) j).symm.trans
      (congrArg (fun x : MvPolynomial (Fin s.N) μ.M => x.coeff j) (by
      have fx := fun f : L => matrix_linear_eq_lem_2766 abs_exists_lem_148 va p t ((hL _).1 f.2).choose_spec
      obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_exists_lem_148.core_arithmetic_eq_of_matrix_lem_476 γ p
      have e : 𝓔.map (π : μ.M →+* μ.M) * (coeff_deg_sum_mem_lem (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := artin_galois_eq_lem_728 ok re fx
        (matrix_linear_eq_of_det_lem_34 (matrix_det_eq_lem_236 γ) t fun b => (re.co b).1 ▸ fx _)
      have e' : W.map (π : μ.M →+* μ.M) * 𝓔 = (E₀ * CombinatoricsGraphNs1064.IsAbsPropPred2 D β).map (algebraMap ℂ μ.M) := by
        rw [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, w, polynomial_rings_eq_lem_4406, Matrix.map_mul]
        exact congrArg₂ _ (Matrix.ext fun _ _ => π.commutes _) (Matrix.ext fun _ _ => congrArg (algebraMap ℂ μ.M) (Rat.cast_intCast _))
      have n := congrArg (MvPolynomial.map (algebraMap ℂ μ.M)) (nn D s l H ν 𝒬 E₀ sh matrixMatrixDef_114 β mvpoly_poly_eq_lem_1986 Q q)
      rw [mvpoly_poly_eq_lem_1088, mvpoly_poly_eq_lem_1088, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← e', ← w] at n
      rw [mvpoly_poly_eq_lem_1088, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← mul_one (W.map _), ← core_arithmetic_le_lem_1694, ← Matrix.mul_assoc, matrix_linear_eq_lem_10842, n,
        ← matrix_linear_eq_lem_10842, Matrix.mul_assoc, core_arithmetic_le_lem_1694, mul_one]))⟩
  replace nb := nb.mono fun y h => h Q q j
  generalize (artin_galois_le_lem_2234 (Int.castRingHom _) W Q).coeff j = t at h nb
  have e : t * ψ (g i) + -ψ (f i ()) = 0 := ((μ.hom _ hy).2.2.2 _ (add_mem (mul_mem (nb.self_of_nhdsWithin hy).choose_spec.1.1
    (lm _)) (neg_mem (lm _)))).2.2.2.2.1 (convexMeasureDef_24 abs_subset_lem (by
      filter_upwards [nb, matrix_linear_eventually_lem_172 hy fun i => lm (g i), matrix_linear_eventually_lem_172 hy fun i => lm (f i ()), self_mem_nhdsWithin] with y ⟨v, t1, t2⟩ p p' m
      have ev := fun i => (t1.mul m ⟨p i, rfl⟩).add m (PolynomialRingsNs1928.mvpoly_poly_eq_lem_14 m ⟨p' i, rfl⟩)
      refine ⟨mvpolyPolyDef_574 K.toComplexAnalyticNs30 m ((μ.hom y m).2.2.2 _ (ev i).1).2.2.2.1, fun cm => (ev i).2.trans ?_⟩
      obtain ⟨x, rfl⟩ := o.im.1.ge m
      have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => mem_algebraicClosure_iff.2 (abs_exists_lem_148.cm x cm g _ ((abs_exists_lem_148.val _ _ _).2 ⟨p, rfl⟩))
      refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨_, add_mem (mul_mem
        (mem_algebraicClosure_iff.2 (t2 cm)) (al _ (p i))) (neg_mem (al _ (p' i)))⟩) ((sum_congr rfl fun i _ => mul_comm _ _).trans
          ((PolynomialRingsNs1928.core_arithmetic_prop_lem_8 m (fun i => (ev i).smul m (z i)) univ).2.symm.trans ?_)) i)
      simp only [smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, ← mul_smul_comm, ← mul_sum, h (), add_neg_cancel]
      exact (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 m).2))
  exact ⟨f i () * ⟨_, matrix_linear_eq_lem_14102 abs_exists_lem_148 hL va _ matrixLinearDef_936⟩, ((map_mul ψ _ _).trans (congrArg _ (map_inv₀ ψ _))).trans
    (by rw [← add_neg_eq_zero.1 e, mul_inv_cancel_right₀ fun z : ψ (g i) = 0 => matrixLinearDef_936 (by rw [z]; exact (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy).2)])⟩

end PureShimura.MatrixLinearNs2048.P
