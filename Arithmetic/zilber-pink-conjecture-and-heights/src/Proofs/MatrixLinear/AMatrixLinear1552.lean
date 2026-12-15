import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.ArtinGalois.TensorLiouvilleNs180CoeffSumMem
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.A
open Matrix Finset Filter Topology PureShimura.TensorLiouvilleNs180 PureShimura.L
open E (AlgClosureLoc10)
open PolynomialRingsNs1684 (Eqv)

variable {l n m : ℕ} [hl : Fact l.Prime]
section
variable {u u' : ℕ → CoreArithmeticNs1920 n ℤ} {g g' X : CoreArithmeticNs1920 n ℚ_[l]}
abbrev matrixLinearDef_1552 (l : ℕ) [Fact l.Prime] (A : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℚ_[l] := A.map (Int.castRingHom _)
abbrev polynomial_rings_eq_lem_1228 (R : Type) [Field R] [CharZero R] (a : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n R := fun i => a i
theorem norm_le_lem_1184 {a : ℤ} {k : ℕ} (h : ((l ^ k : ℕ) : ℤ) ∣ a) : ‖(a : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa using (Padic.norm_int_le_pow_iff_dvd a k).2 (by simpa using h)
theorem abelianHeightsDef_526 : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem abs_exists_lem_148 (k : ℕ) : 0 < l ^ k := pow_pos hl.out.pos k
theorem MatrixLinearSizeNs {a b : ℕ → ℤ} {c : ℚ_[l]} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ a k - b k) (t : Tendsto (fun k => (a k : ℚ_[l])) atTop (𝓝 c)) :
    Tendsto (fun k => (b k : ℚ_[l])) atTop (𝓝 c) := by
  simpa using t.sub (squeeze_zero_norm (fun k => norm_le_lem_1184 (h k)) abelianHeightsDef_526)
def MatrixLinearNs2504 (u : ℕ → CoreArithmeticNs1920 n ℤ) (g : CoreArithmeticNs1920 n ℚ_[l]) : Prop := Tendsto (fun k => matrixLinearDef_1552 l (u (l ^ k))) atTop (𝓝 g)
theorem MatrixLinearNs2504.polynomial_rings_eq_lem_78 (t : MatrixLinearNs2504 u g) (h : ∀ N, 0 < N → MatrixLinearNs774 N (u N) (u' N)) : MatrixLinearNs2504 u' g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  MatrixLinearSizeNs (fun k => h _ (abs_exists_lem_148 k) i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
theorem MatrixLinearNs2504.mul (t : MatrixLinearNs2504 u g) (t' : MatrixLinearNs2504 u' g') : MatrixLinearNs2504 (fun N => u N * u' N) (g * g') := (Tendsto.mul t t').congr fun _ => Matrix.map_mul.symm
theorem MatrixLinearNs2504.matrix_linear_eq_lem_120 (t : MatrixLinearNs2504 u g) {a : IsPolynomialRingsEqPred490 n ℤ} {b : ℕ → IsPolynomialRingsEqPred490 n ℤ} (h : ∀ k i, ((l ^ k : ℕ) : ℤ) ∣ (u (l ^ k) *ᵥ a - b k) i) :
    Tendsto (fun k => polynomial_rings_eq_lem_1228 ℚ_[l] (submoduleDef_248 (b k))) atTop (𝓝 (g *ᵥ polynomial_rings_eq_lem_1228 _ (submoduleDef_248 a))) := tendsto_pi_nhds.2 fun i =>
  (MatrixLinearSizeNs (fun k => h k i) ((tendsto_pi_nhds.1 (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t) i).congr fun k => by
    simp [mulVec, dotProduct, submoduleDef_248, polynomial_rings_eq_lem_1228])).congr fun _ => (Rat.cast_intCast _).symm
theorem MatrixLinearNs2504.int (t : MatrixLinearNs2504 u g) (i j : Fin n) : ‖g i j‖ ≤ 1 :=
  le_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).norm fun _ => Padic.norm_int_le_one _
theorem tendsto_coprime_exists_lem (h : MatrixLinearNs2860 u g) : MatrixLinearNs2504 u g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (h k i j)) abelianHeightsDef_526)
theorem MatrixLinearNs2504.sum_eq_lem_4 (t : MatrixLinearNs2504 u g) {ψ : ℕ → CoreArithmeticNs1920 n ℚ} (h : ∀ k, ∃ q, l.Coprime q ∧ Eqv q (l ^ k) (ψ k) (PolynomialRingsNs1684.matrixMatrixDef_106 (u (l ^ k)))) :
    Tendsto (fun k => (ψ k).map (Rat.castHom ℚ_[l])) atTop (𝓝 g) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
  simpa using (squeeze_zero_norm (f := fun k => (ψ k i j - u (l ^ k) i j : ℚ_[l])) (fun k => by
    obtain ⟨q, c, s, A, e⟩ := h k
    have := norm_le_lem_1184 (l := l) (dvd_mul_right ((l ^ k : ℕ) : ℤ) (A i j))
    replace e := congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun (congrFun e i) j)
    simp only [PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at e
    push_cast at e this
    rwa [← e, norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c, one_pow, one_mul] at this) abelianHeightsDef_526).add
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
section
variable (c : ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N'))
include c
theorem core_arithmetic_ne_zero_lem_468 {k k' : ℕ} (a : k ≤ k') (i j : Fin n) : ‖(u (l ^ k') i j - u (l ^ k) i j : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa [norm_sub_rev] using norm_le_lem_1184 (c _ _ (abs_exists_lem_148 k') (pow_dvd_pow l a) i j)
theorem MatrixLinearNs2504.convexMeasureDef_2 (t : MatrixLinearNs2504 u g) : MatrixLinearNs2860 u g := fun k i j => le_of_tendsto
  ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).sub_const _).norm (eventually_atTop.2 ⟨k, fun _ a => core_arithmetic_ne_zero_lem_468 c a i j⟩)
theorem matrix_linear_eq_lem_13324 : ∃ g : CoreArithmeticNs1920 n ℚ_[l], MatrixLinearNs2504 u g := by
  choose g h using fun i j => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => (u (l ^ k) i j : ℚ_[l])) _
    (fun _ _ a => (dist_eq_norm' _ _).trans_le (core_arithmetic_ne_zero_lem_468 c a i j)) abelianHeightsDef_526)
  exact ⟨of g, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i)⟩
end
theorem norm_le_lem_604 {r s : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) (h' : ∀ i j, ‖g' i j‖ ≤ s) (i j : Fin n) : ‖(g * g') i j‖ ≤ r * s :=
  have abelianHeightsDef_526 := (norm_nonneg _).trans (h i j)
  (congrArg norm mul_apply).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg abelianHeightsDef_526 ((norm_nonneg _).trans (h' i j))) fun c _ => (norm_mul _ _).trans_le (mul_le_mul (h i c) (h' c j) (norm_nonneg _) abelianHeightsDef_526))
theorem matrix_linear_lt_lem_264 {a a' : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs1324 g X) (e : a * a' = 1) (i : ∀ i j, ‖a i j‖ ≤ 1) (i' : ∀ i j, ‖a' i j‖ ≤ 1) :
    MatrixLinearNs1324 (a * g * a') (a * X * a') := by
  have s : a * g * a' - 1 = a * (g - 1) * a' := by rw [mul_sub, sub_mul, mul_one, e]
  refine ⟨fun x y => s ▸ (norm_le_lem_604 (norm_le_lem_604 i h.1) i' x y).trans_eq (by ring), ((h.2.mul_left a).mul_right a').congr_fun fun k => ?_⟩
  rw [s, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (Units.conj_pow ⟨a, a', e, mul_eq_one_comm.1 e⟩ _ _)
def PolynomialRingsNs64 {F : Type} [NormedField F] (l : ℕ) (g X : CoreArithmeticNs1920 n F) : Prop :=
  Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)
theorem PolynomialRingsNs64.map {F : Type} [NormedField F] (h : PolynomialRingsNs64 l g X) {J : ℚ_[l] →+* F} (c : Continuous J) : PolynomialRingsNs64 l (g.map J) (X.map J) :=
  (((continuous_id.matrix_map c).tendsto X).comp h).congr fun k => by
    rw [← J.mapMatrix_apply, ← map_pow, ← map_one J.mapMatrix, ← map_sub]
    exact Matrix.ext fun i j => by simp
theorem PolynomialRingsNs64.int {g' X' : CoreArithmeticNs1920 m ℚ_[l]} (h : PolynomialRingsNs64 l g X) (h' : PolynomialRingsNs64 l g' X') {B : Matrix (Fin m) (Fin n) ℚ_[l]} {W : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l])}
    (e : ∀ a ∈ W, g *ᵥ a ∈ W ∧ g' *ᵥ B *ᵥ a = B *ᵥ g *ᵥ a) {a : IsPolynomialRingsEqPred490 n ℚ_[l]} (w : a ∈ W) : X *ᵥ a ∈ W ∧ X' *ᵥ B *ᵥ a = B *ᵥ X *ᵥ a := by
  have p : ∀ k : ℕ, g ^ k *ᵥ a ∈ W ∧ g' ^ k *ᵥ B *ᵥ a = B *ᵥ g ^ k *ᵥ a := fun k => by
    induction k with
    | zero => simpa using w
    | succ k ih => simp only [pow_succ', ← mulVec_mulVec, ih.2]; exact e _ ih.1
  have t := ((continuous_id.matrix_mulVec (continuous_const (y := a))).tendsto X).comp h
  refine ⟨W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => ?_), tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto X').comp h')
    ((((continuous_const.matrix_mulVec continuous_id).tendsto _).comp t).congr fun k => ?_)⟩ <;>
    simp only [Function.comp, id, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, (p _).2]
  exact W.smul_mem _ (sub_mem (p _).1 w)
theorem PolynomialRingsNs64.matrix_linear_eq_zero_of_det_lem (h : PolynomialRingsNs64 l g X) {a : IsPolynomialRingsEqPred490 n ℚ_[l]} (e : g *ᵥ a = a) : X *ᵥ a = 0 := by
  simpa using ((show PolynomialRingsNs64 l (1 : CoreArithmeticNs1920 n ℚ_[l]) 0 by simp [PolynomialRingsNs64]).int h (B := 1) (W := LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun a e => by simpa using e) e).2
def coreArithmeticDef_62 (l : ℕ) [Fact l.Prime] (U : MatrixLinearNs1520 n) : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l]) := .span _ (polynomial_rings_eq_lem_1228 _ '' U)
theorem matrix_linear_le_of_card_lem_2 {U : MatrixLinearNs1520 n} {W : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l])} (h : ∀ a, submoduleDef_248 a ∈ U → polynomial_rings_eq_lem_1228 _ (submoduleDef_248 a) ∈ W) : coreArithmeticDef_62 l U ≤ W :=
  Submodule.span_le.2 (Set.forall_mem_image.2 fun a m => by
    obtain ⟨d, A, -, d0, e, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 a a
    have := h A (e ▸ U.smul_mem _ m)
    rwa [e, show polynomial_rings_eq_lem_1228 ℚ_[l] ((d : ℚ) • a) = (d : ℚ_[l]) • polynomial_rings_eq_lem_1228 _ a from funext fun i => by simp [polynomial_rings_eq_lem_1228],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this)
theorem MatrixLinearNs2504.matrix_linear_le_lem_378 (t : MatrixLinearNs2504 u g) {U : MatrixLinearNs1520 n} (h : CombinatoricsGraphNs26 u U U) : ∀ a ∈ coreArithmeticDef_62 l U, g *ᵥ a ∈ coreArithmeticDef_62 l U :=
  matrix_linear_le_of_card_lem_2 (W := (coreArithmeticDef_62 l U).comap g.mulVecLin) fun a m => by
    choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun k => h _ (abs_exists_lem_148 (l := l) k) a m
    exact (coreArithmeticDef_62 l U).closed_of_finiteDimensional.mem_of_tendsto (t.matrix_linear_eq_lem_120 polynomial_rings_eq_lem_4406) (.of_forall fun k => Submodule.subset_span ⟨_, mvpoly_poly_eq_lem_1986 k, rfl⟩)
theorem submodule_abs_mem_lem_14 (j : ℚ_[l] →+* ℂ) {U : MatrixLinearNs1520 n} {a : IsPolynomialRingsEqPred490 n ℚ_[l]} (h : a ∈ coreArithmeticDef_62 l U) : j ∘ a ∈ core_arithmetic_le_lem U := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, h, funext fun i => (map_ratCast j _).symm⟩
  | zero => exact (funext fun _ => map_zero j : j ∘ (0 : IsPolynomialRingsEqPred490 n ℚ_[l]) = 0) ▸ zero_mem _
  | add a b _ _ x y => exact (funext fun _ => map_add j _ _ : j ∘ (a + b) = j ∘ a + j ∘ b) ▸ add_mem x y
  | smul c a _ x => exact (funext fun _ => map_mul j _ _ : j ∘ (c • a) = j c • j ∘ a) ▸ Submodule.smul_mem _ _ x
end
omit hl in
theorem val_eq_lem_8 {R S : Type} [CommRing R] [CommRing S] {L : MatrixMatrixSumStruct n} (φ : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
omit hl in
theorem matrix_linear_eq_of_matrix_lem_70 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : IsPolynomialRingsEqPred490 n R) :
    φ ∘ (A *ᵥ x) = A.map φ *ᵥ (φ ∘ x) := funext fun i => φ.map_mulVec A x i
theorem artinGaloisDef_1574 (j : ℚ_[l] →+* ℂ) (a : IsPolynomialRingsEqPred490 n ℚ) : j ∘ polynomial_rings_eq_lem_1228 _ a = polynomial_rings_eq_lem_1228 ℂ a := funext fun _ => map_ratCast j _

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) {σ σ' : LinearRecurrenceNs94} {g g' X : CoreArithmeticNs1920 D.n ℚ_[l]} {x x' : IsPolynomialRingsEqPred490 D.n ℚ_[l]} {k k' : AlgClosureLoc10}
def MatrixLinearNs1858 (σ : LinearRecurrenceNs94) (g : CoreArithmeticNs1920 D.n ℚ_[l]) : Prop := ∃ u, C.SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs2504 u g
def CoreArithmeticNs3620 (σ : LinearRecurrenceNs94) (g : CoreArithmeticNs1920 D.n ℚ_[l]) (x : IsPolynomialRingsEqPred490 D.n ℚ_[l]) : Prop := MatrixLinearNs1858 C y σ g ∧ MatrixLinearNs1324 g (ad D.L _ x)
variable {C y}
theorem deg_le_lem_12 {P : CoreArithmeticNs226 l} {W : CoreArithmeticNs3798 D.n ℂ} : tensorLiouvilleDef_12 C k y P ≤ W ↔ ∀ σ g x, ConvexMeasureConeNs2 k σ → CoreArithmeticNs3620 C y σ g x → P.j ∘ x ∈ W := Submodule.span_le.trans
  ⟨fun h σ g x f ⟨⟨u, m, t⟩, e⟩ => h ⟨u, g, x, ⟨σ, f, m⟩, t.convexMeasureDef_2 (C.wf _ _ _ _ m).2.2.2.1, e, rfl⟩,
    fun h _ ⟨u, g, x, ⟨σ, f, m⟩, t, e, z⟩ => z ▸ h σ g x f ⟨⟨u, m, tendsto_coprime_exists_lem t⟩, e⟩⟩
theorem MatrixLinearNs1858.mul : MatrixLinearNs1858 C y σ g → MatrixLinearNs1858 C y σ' g' → MatrixLinearNs1858 C y (σ * σ') (g * g') := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, C.mul _ _ _ _ _ _ _ m' m, t.mul t'⟩
theorem MatrixLinearNs1858.pow (h : MatrixLinearNs1858 C y σ g) (m : ℕ) : MatrixLinearNs1858 C y (σ ^ (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero => rwa [zero_add, pow_one, pow_one]
  | succ m ih => rw [pow_succ, pow_succ g]; exact ih.mul h
theorem MatrixLinearNs1858.core_arithmetic_eq_lem_90 : MatrixLinearNs1858 C y σ g → ∃ g', MatrixLinearNs1858 C y σ⁻¹ g' ∧ g * g' = 1 := fun ⟨u, m, t⟩ => by
  obtain ⟨u', m', e⟩ := C.inv _ _ _ _ m
  obtain ⟨g', t'⟩ := matrix_linear_eq_lem_13324 (l := l) (C.wf _ _ _ _ m').2.2.2.1
  exact ⟨g', ⟨u', m', t'⟩, mul_eq_one_comm.1 (tendsto_nhds_unique ((t'.mul t).polynomial_rings_eq_lem_78 (u' := fun _ => 1) e)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm))⟩
theorem MatrixLinearNs1858.artinGaloisDef_8 : MatrixLinearNs1858 C y σ g → MatrixLinearNs2814 D.L g := fun ⟨u, m, t⟩ x => by
  refine matrix_linear_le_of_card_lem_2 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft _ g ∘ₗ matrixDef_478 D.L _)
    (LinearMap.mulRight _ g ∘ₗ matrixDef_478 D.L _ ∘ₗ g.mulVecLin)) (fun a _ => ?_) (matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial)
  have e : ∀ a, matrixLinearDef_1552 l (ad D.L ℤ a) = ad D.L _ (polynomial_rings_eq_lem_1228 ℚ_[l] (submoduleDef_248 a)) := fun a =>
    (val_eq_lem_8 _ a).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))
  exact tendsto_nhds_unique ((t.mul (u' := fun _ => ad D.L ℤ a) (tendsto_const_nhds.congr fun _ => (e a).symm)).polynomial_rings_eq_lem_78 fun N p =>
    ((C.wf _ _ _ _ m).2.2.2.2 N p a).1) (MatrixLinearNs2504.mul (u := fun N => ad D.L ℤ (u N *ᵥ a))
      ((((matrixDef_478 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (t.matrix_linear_eq_lem_120 fun k i => by
        rw [sub_self]; exact dvd_zero _)).congr fun k => (e _).symm) t)
theorem MatrixLinearNs1858.polynomial_rings_exists_lem (t1 : IsMatrixLinearEqPred1402) : MatrixLinearNs1858 C y σ g → ∀ a ∈ D.cen (D.submoduleDef_14 y), g *ᵥ polynomial_rings_eq_lem_1228 _ a = polynomial_rings_eq_lem_1228 _ a := fun ⟨u, m, t⟩ a h =>
  matrix_linear_le_of_card_lem_2 (W := LinearMap.eqLocus g.mulVecLin LinearMap.id) (fun a h => tendsto_nhds_unique (t.matrix_linear_eq_lem_120 (b := fun _ => a) fun k i =>
    t1 D C σ y u m a (matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 h) y (matrix_linear_eq_lem_13516 (C.wf _ _ _ _ m).1).2.2) _ i (abs_exists_lem_148 k)) tendsto_const_nhds)
    (Submodule.subset_span ⟨a, h, rfl⟩)
variable (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (P : CoreArithmeticNs226 l)
include matrixLinearDef_900 P
theorem matrix_linear_le_lem_12 {g X : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs1324 g X) : PolynomialRingsNs64 l g X := ((matrixLinearDef_900 l _ P.j).2.1 g X h).2.2
theorem deep (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (fin : IsMvpolyPolyMatrixEventuallyPred) (h : C.ArtinGaloisNs846 k y) : ∃ E : AlgClosureLoc10, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ σ, ConvexMeasureConeNs2 E σ →
    ∃ (g : CoreArithmeticNs1920 D.n ℚ_[l]) (x : _), CoreArithmeticNs3620 C y σ g x := by
  obtain ⟨E, _, hE⟩ := (fin D C k y h _ (abs_exists_lem_148 (l := l) 2)).2
  have := h.2.1
  refine ⟨k ⊔ E, inferInstance, le_sup_left, fun σ f => ?_⟩
  obtain ⟨u, m⟩ := (matrix_linear_lt_lem_352 D C k y h).2.1 σ fun a x => f a (le_sup_left (b := E) x)
  obtain ⟨g, t⟩ := matrix_linear_eq_lem_13324 (l := l) (C.wf _ _ _ _ m).2.2.2.1
  obtain ⟨X, e⟩ := (matrixLinearDef_900 l _ P.j).1 g fun i j => (congrArg _ (by simp [one_apply])).trans_le ((Padic.nonarchimedean _ _).trans
    (max_le (t.convexMeasureDef_2 (C.wf _ _ _ _ m).2.2.2.1 2 i j) (norm_le_lem_1184 (hE σ u (fun a x => f a (le_sup_right (a := k) x)) m i j))))
  have d := matrix_linear_le_lem_12 matrixLinearDef_900 P e
  obtain ⟨x, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 (WittSubspaceNs26.matrix_mem_lem_114 h.1) (δ := X) fun a => by
    have z := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l))).smul d).add_const 1
    rw [zero_smul, zero_add] at z
    refine (mul_one _).symm.trans (tendsto_nhds_unique ((((matrixDef_478 D.L ℚ_[l] ∘ₗ toLin'.toLinearMap.flip a
      ).continuous_of_finiteDimensional.tendsto X).comp d).mul z) (((d.mul_const _).sub (d.const_mul _)).congr fun s => ?_))
    obtain ⟨r, x⟩ := Nat.exists_eq_succ_of_ne_zero (abs_exists_lem_148 (l := l) s).ne'
    have := (MatrixLinearNs1858.pow ⟨u, m, t⟩ r).artinGaloisDef_8 a
    rw [← show l ^ s = r + 1 from x] at this
    rw [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)), sub_add_cancel]
    change _ = ad D.L _ ((_ • _) *ᵥ a) * _
    rw [smul_mulVec, sub_mulVec, one_mulVec, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_7996, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul (ad _ _ _),
      ← this]
    exact congrArg _ (by noncomm_ring)
  exact ⟨g, x, ⟨u, m, t⟩, e⟩
theorem abs_eq_lem_1274 (a : k ≤ k') [FiniteDimensional ℚ k'] : tensorLiouvilleDef_12 C k' y P = tensorLiouvilleDef_12 C k y P := by
  obtain ⟨_ | N, MatrixLinearNs996, hN⟩ := artin_galois_eq_lem_246 k'
  · exact MatrixLinearNs996.false.elim
  refine (deg_le_lem_12.2 fun σ g x f => deg_le_lem_12.1 le_rfl σ g x fun b m => f b (a m)).antisymm (deg_le_lem_12.2 fun σ g x _ h => ?_)
  have := deg_le_lem_12.1 (le_refl (tensorLiouvilleDef_12 C k' y P)) _ _ (((N + 1 : ℕ) : ℚ_[l]) • x) (hN σ) ⟨h.1.pow N, by
    rw [matrix_linear_eq_zero_lem_1314, Nat.cast_smul_eq_nsmul]; exact ((matrixLinearDef_900 l _ P.j).2.1 _ _ h.2).2.1 _⟩
  rwa [show P.j ∘ (((N + 1 : ℕ) : ℚ_[l]) • x) = ((N + 1 : ℕ) : ℂ) • P.j ∘ x from funext fun i => by simp,
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')] at this
theorem matrix_linear_eq_lem_11732 : Lie.Sub D.L (tensorLiouvilleDef_12 C k y P) := fun a ha b hb => by
  rw [Lie.matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, neg_mem_iff]
  refine (deg_le_lem_12 (W := (tensorLiouvilleDef_12 C k y P).comap (ad D.L ℂ b).mulVecLin)).2 (fun σ g x f h => ?_) ha
  rw [Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_1910, neg_mem_iff, ← val_eq_lem_8]
  obtain ⟨g', h', e⟩ := h.1.core_arithmetic_eq_lem_90
  have st : ∀ b ∈ tensorLiouvilleDef_12 C k y P, g.map P.j *ᵥ b ∈ tensorLiouvilleDef_12 C k y P :=
    (deg_le_lem_12 (W := (tensorLiouvilleDef_12 C k y P).comap (g.map P.j).mulVecLin)).2 fun τ c z f' w => (matrix_linear_eq_of_matrix_lem_70 P.j g z ▸ deg_le_lem_12.1 le_rfl _ _ _
      ((abs_exists_lem k).mul_mem ((abs_exists_lem k).mul_mem f f') ((abs_exists_lem k).inv_mem f)) ⟨(h.1.mul w.1).mul h', h.1.artinGaloisDef_8.matrix_linear_eq_lem_11628 e z ▸
        matrix_linear_lt_lem_264 w.2 e h.1.choose_spec.2.int h'.choose_spec.2.int⟩ : g.map P.j *ᵥ _ ∈ _)
  have := ((matrixLinearDef_900 l _ P.j).2.1 _ _ h.2).1.ge (Algebra.self_mem_adjoin_singleton _ _)
  generalize ad D.L _ x = X at this
  induction this using Algebra.adjoin_induction generalizing b with
  | mem _ z => exact z ▸ st b hb
  | algebraMap r => rw [algebraMap_eq_diagonal, diagonal_map (map_zero _)]; exact (congrArg (· ∈ tensorLiouvilleDef_12 C k y P)
      (funext fun i => mulVec_diagonal (fun _ => P.j r) b i)).mpr (Submodule.smul_mem _ (P.j r) hb)
  | add _ _ _ _ p q => rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (p b hb) (q b hb)
  | mul _ _ _ _ p q => rw [Matrix.map_mul, ← mulVec_mulVec]; exact p _ (q b hb)

end PureShimura.BinaryPolynomial.A
