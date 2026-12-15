module
public import Proofs.CoreArithmetic.MatrixLinearNs24Sum32

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

structure SchemesCurvesNs262 (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  artin_galois_eq_lem_5758 : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  prop_fld_456 : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  matrixLinearDef_612 : ι → Subalgebra B S
  artin_galois_eq_lem_7100 : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  polynomial_rings_mem_lem_22 : ∀ c, pole c ∈ artin_galois_eq_lem_7100 c
  val_fld_4888 : pole origin = 1
  prop_fld_2044 : ∀ c, ∀ v ∈ matrixLinearDef_612 c, red v ∈ artin_galois_eq_lem_7100 c
  prop_fld_320 : ∀ c c', artin_galois_eq_lem_7100 c ≤ overlap c c'
  prop_fld_1638 : ∀ c c', artin_galois_eq_lem_7100 c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ matrixLinearDef_612 c, IsUnit τ ∧ τ * v ∈ matrixLinearDef_612 c
  prop_fld_1754 : ∀ c c', ∀ v ∈ matrixLinearDef_612 c, ∃ τ ∈ matrixLinearDef_612 c', τ * v ∈ matrixLinearDef_612 c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (matrixLinearDef_612 c)
  val_fld_3152 : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  prop_fld_162 : ∀ a v, field a (red v) = red (val_fld_3152 a v)
  prop_fld_2400 : ∀ a c, ∀ z ∈ artin_galois_eq_lem_7100 c, field a z ∈ artin_galois_eq_lem_7100 c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, val_fld_3152 a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ matrixLinearDef_612 c ∧ v i ∈ matrixLinearDef_612 c) ∧
    ∀ b, ∑ i, u i * val_fld_3152 b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ artin_galois_eq_lem_7100 c

namespace SchemesCurvesNs262

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def submoduleDef_2 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.artin_galois_eq_lem_7100 c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.artin_galois_eq_lem_7100 c).smul_mem (hz c) r

def forms (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.submoduleDef_2 n'

theorem schemes_curves_mem_lem_346 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.artin_galois_eq_lem_7100 c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.artin_galois_eq_lem_7100 c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.polynomial_rings_mem_lem_22 c) j) (sub_mem
    (mul_mem (𝒟.polynomial_rings_mem_lem_22 c) (𝒟.prop_fld_2400 a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.prop_fld_2400 a c _ (𝒟.polynomial_rings_mem_lem_22 c))))

def schemesCurvesDef_20 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) : 𝒟.submoduleDef_2 n →ₗ[R] 𝒟.forms where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.schemes_curves_mem_lem_346 a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure ConvexMeasureNs256 (p : ℕ) (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ε : R) (δ : B → R) (δ' : S → K) :
    Prop where
  val_fld_4858 : CoreArithmeticNs1076 p 𝒟.red (algebraMap R K ε) δ'
  map_algebraMap : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)
  prop_fld_748 : ∀ c, ∀ v ∈ 𝒟.matrixLinearDef_612 c, 𝒟.pole c ^ n * δ' v ∈ 𝒟.artin_galois_eq_lem_7100 c

def SchemesCurvesNs68 (p : ℕ) (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ε : R) (δ : B → R) (ϖ : Fin g → 𝒟.forms) :
    Prop :=
  ∃ δ' : S → K, 𝒟.ConvexMeasureNs256 p ε δ δ' ∧ ∀ v b,
    algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v) =
      ∑ a, 𝒟.field a (𝒟.red v) ^ p * (ϖ a : Fin g → K) b

structure SchemesCurvesNs576 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (h_step_hyp_48896 : SchemesCurvesNs262 g n n' ι B' S' R' K') where
  mvpolyPolySuppDef_80 : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  prop_fld_790 : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (mvpolyPolySuppDef_80 r)
  prop_fld_2246 : ∀ c, ∀ z ∈ 𝒟.artin_galois_eq_lem_7100 c, onFun z ∈ h_step_hyp_48896.artin_galois_eq_lem_7100 c
  prop_fld_1334 : ∀ c, onFun (𝒟.pole c) = h_step_hyp_48896.pole c
  sum_eq_fld : ∀ b z, h_step_hyp_48896.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure SchemesCurvesNs412 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (h_step_hyp_48896 : SchemesCurvesNs262 g n n' ι B' S' R' K')
    extends 𝒟.SchemesCurvesNs576 h_step_hyp_48896 where
  onBase : B →+* B'
  val_fld_3996 : S →+* S'
  prop_fld_2260 : ∀ b, val_fld_3996 (algebraMap B S b) = algebraMap B' S' (onBase b)
  prop_fld_2156 : ∀ v, h_step_hyp_48896.red (val_fld_3996 v) = onFun (𝒟.red v)
  prop_fld_750 : ∀ c, ∀ v ∈ 𝒟.matrixLinearDef_612 c, val_fld_3996 v ∈ h_step_hyp_48896.matrixLinearDef_612 c

def SchemesCurvesNs576.core_arithmetic_eq_lem_114 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) : 𝒟.SchemesCurvesNs576 𝒟 where
  mvpolyPolySuppDef_80 := .id _
  onFun := .id _
  matrix := 1
  prop_fld_790 _ := rfl
  prop_fld_2246 _ _ h := h
  prop_fld_1334 _ := rfl
  sum_eq_fld b z := by simp [Matrix.one_apply]

structure DegDegStruct (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) where
  val_fld_1308 : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ val_fld_1308 d, algebraMap B S b ∈ degree d
  prop_fld_1448 : AddSubgroup.closure (⋃ d, val_fld_1308 d) = ⊤
  deg_eq_fld_2 : AddSubgroup.closure (⋃ d, degree d) = ⊤
  prop_fld_1968 : ∀ c, ∀ v ∈ 𝒟.matrixLinearDef_612 c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.matrixLinearDef_612 c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ val_fld_48 : S →+* V, ∀ d, ∀ v ∈ degree d, val_fld_48 v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : SchemesCurvesNs262 g n n' ι B S R K} {h_step_hyp_48896 : SchemesCurvesNs262 g n n' ι B' S' R' K'}

theorem SchemesCurvesNs576.schemes_curves_mem_lem_288 (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896) {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.submoduleDef_2 m) : φ.onFun z ∈ h_step_hyp_48896.submoduleDef_2 m := fun c => by
  rw [← φ.prop_fld_1334, ← map_pow, ← map_mul]; exact φ.prop_fld_2246 c _ (hz c)

def SchemesCurvesNs576.push (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896) (ω : 𝒟.forms) : h_step_hyp_48896.forms :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.schemes_curves_mem_lem_288 (ω.2 a trivial))⟩

@[simp] theorem SchemesCurvesNs576.matrix_eq_lem_2396 (ω : 𝒟.forms) : (SchemesCurvesNs576.core_arithmetic_eq_lem_114 𝒟).push ω = ω := by
  ext b; simp [SchemesCurvesNs576.push, SchemesCurvesNs576.core_arithmetic_eq_lem_114, Matrix.one_apply]

theorem SchemesCurvesNs576.schemes_curves_eq_lem_1508 (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896) (z : 𝒟.submoduleDef_2 n) :
    φ.push (𝒟.schemesCurvesDef_20 z) = h_step_hyp_48896.schemesCurvesDef_20 ⟨φ.onFun z, φ.schemes_curves_mem_lem_288 z.2⟩ := by
  ext b; exact (φ.sum_eq_fld b z).symm

def SchemesCurvesNs576.SchemesCurvesNs68 (p : ℕ) (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896) (ε' : R') (δ' : B → R')
    (h_step_hyp_49572 : Fin g → h_step_hyp_48896.forms) : Prop :=
  ∃ η : S → K', CoreArithmeticNs1076 p (φ.onFun.comp 𝒟.red) (algebraMap R' K' ε') η ∧
    (∀ b, η (algebraMap B S b) = algebraMap R' K' (δ' b)) ∧
    (∀ c, ∀ v ∈ 𝒟.matrixLinearDef_612 c, h_step_hyp_48896.pole c ^ n * η v ∈ h_step_hyp_48896.artin_galois_eq_lem_7100 c) ∧
    ∀ v b, algebraMap R' K' ε' * φ.onFun (𝒟.red v) ^ (p - 1) * h_step_hyp_48896.field b (φ.onFun (𝒟.red v)) +
      h_step_hyp_48896.field b (η v) = ∑ a, h_step_hyp_48896.field a (φ.onFun (𝒟.red v)) ^ p * (h_step_hyp_49572 a : Fin g → K') b

theorem SchemesCurvesNs68.core_arithmetic_eq_lem_114 {p : ℕ} {ε : R} {δ : B → R} {ϖ : Fin g → 𝒟.forms}
    (h : 𝒟.SchemesCurvesNs68 p ε δ ϖ) : (SchemesCurvesNs576.core_arithmetic_eq_lem_114 𝒟).SchemesCurvesNs68 p ε δ ϖ :=
  let ⟨η, hη, e⟩ := h
  ⟨η, hη.val_fld_4858, hη.map_algebraMap, hη.prop_fld_748, e⟩

theorem SchemesCurvesNs68.tensorLiouvilleDef_10 {p : ℕ} {ε' : R'} {δ' : B' → R'} {h_step_hyp_49572 : Fin g → h_step_hyp_48896.forms}
    (h : h_step_hyp_48896.SchemesCurvesNs68 p ε' δ' h_step_hyp_49572) (φ : 𝒟.SchemesCurvesNs412 h_step_hyp_48896) :
    φ.toSchemesCurvesNs576.SchemesCurvesNs68 p ε' (fun b => δ' (φ.onBase b)) h_step_hyp_49572 := by
  obtain ⟨η, hη, e⟩ := h
  refine ⟨fun v => η (φ.val_fld_3996 v), ?_, fun b => ?_,
    fun c v core_arithmetic_eq_lem_15176 => hη.prop_fld_748 c _ (φ.prop_fld_750 c v core_arithmetic_eq_lem_15176), fun v b => ?_⟩
  · have := hη.val_fld_4858.comp φ.val_fld_3996
    rwa [show h_step_hyp_48896.red.comp φ.val_fld_3996 = φ.onFun.comp 𝒟.red from RingHom.ext φ.prop_fld_2156] at this
  · simp only [φ.prop_fld_2260, hη.map_algebraMap]
  · simpa only [φ.prop_fld_2156] using e (φ.val_fld_3996 v) b

theorem SchemesCurvesNs412.schemes_curves_eq_lem_680 (φ : 𝒟.SchemesCurvesNs412 h_step_hyp_48896) (b : B) :
    h_step_hyp_48896.base (φ.onBase b) = φ.mvpolyPolySuppDef_80 (𝒟.base b) :=
  h_step_hyp_48896.injective <| by
    rw [← h_step_hyp_48896.artin_galois_eq_lem_5758, ← φ.prop_fld_2260, φ.prop_fld_2156, 𝒟.artin_galois_eq_lem_5758,
      φ.prop_fld_790]

structure MatrixLinearNs1306 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.submoduleDef_2 n
  form : L → 𝒟.forms →ₗ[R] R

namespace MatrixLinearNs1306

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.MatrixLinearNs1306 J L)

def mvpolyPolyCoeffDef (y : R →+* A) (ω : 𝒟.forms) : L → A := fun l => y (μ.form l ω)

def mvpolyPolyMatrixDef_126 (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) : A :=
  (Matrix.of fun i j : Fin g ⊕ Fin r =>
    Sum.elim u (fun b => μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 (μ.func (β b)))) j (γ i)).det

noncomputable def polynomial [Fintype σ] (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (h_step_hyp_18264 : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) : MvPolynomial σ R :=
  μ.mvpolyPolyMatrixDef_126 MvPolynomial.C β γ fun a => μ.mvpolyPolyCoeffDef MvPolynomial.C (h_step_hyp_18264 a) +
    ∑ s, (MvPolynomial.X s : MvPolynomial σ R) • μ.mvpolyPolyCoeffDef MvPolynomial.C (ϖ s a)

def MatrixLinearNs30 [Fintype L] : Prop := ∃ ω : L → 𝒟.forms, ∀ η, η = ∑ l, μ.form l η • ω l

def PolynomialRingsValuesNs (μ' : h_step_hyp_48896.MatrixLinearNs1306 J L) (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896) (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.mvpolyPolySuppDef_80 (μ.form l ω) = v * μ'.form l (φ.push ω)

theorem schemes_curves_eq_lem_3950 {A' : Type} [CommRing A'] (ψ : A →+* A') (y : R →+* A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) :
    ψ (μ.mvpolyPolyMatrixDef_126 y β γ u) = μ.mvpolyPolyMatrixDef_126 (ψ.comp y) β γ fun a l => ψ (u a l) := by
  rw [mvpolyPolyMatrixDef_126, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> rfl

theorem mvpoly_poly_sum_eq_lem_22 [Fintype σ] (y : R →+* A) (t : σ → A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (h_step_hyp_18264 : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) :
    MvPolynomial.eval₂ y t (μ.polynomial β γ h_step_hyp_18264 ϖ) =
      μ.mvpolyPolyMatrixDef_126 y β γ fun a => μ.mvpolyPolyCoeffDef y (h_step_hyp_18264 a) + ∑ s, t s • μ.mvpolyPolyCoeffDef y (ϖ s a) := by
  rw [← MvPolynomial.coe_eval₂Hom, polynomial, schemes_curves_eq_lem_3950, MvPolynomial.eval₂Hom_comp_C]
  congr 1
  ext a l
  simp [mvpolyPolyCoeffDef]

end MatrixLinearNs1306

end SchemesCurvesNs262

structure SchemesCurvesNs160 (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  prop_fld_942 : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

namespace SchemesCurvesNs160

variable {O B R σ : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Fintype σ]
  [DecidableEq σ] {f : σ → B} {W : B}

def schemesCurvesDef_286 (p : ℕ) (F : SchemesCurvesNs160 O f W) (π : B →+* R) (i : σ) (b : B) : R := π (F.part i b) ^ p

def sumDef_594 (p : ℕ) (F : SchemesCurvesNs160 O f W) (π : B →+* R) (δ : B → R) (b : B) : R :=
  π W ^ p * δ b - ∑ i, δ (f i) * F.schemesCurvesDef_286 p π i b

end SchemesCurvesNs160

def SchemesCurvesNs262.IsSchemesCurvesPropPred106 (p : ℕ) {g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [Fintype σ] [DecidableEq σ]
    (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) {f : σ → B} {W : B} (F : SchemesCurvesNs160 ℤ f W) (δ : B → R)
    (h_step_hyp_18264 : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) : Prop :=
  𝒟.SchemesCurvesNs68 p (𝒟.base W ^ p) (F.sumDef_594 p 𝒟.base δ) h_step_hyp_18264 ∧
    ∀ i, 𝒟.SchemesCurvesNs68 p 0 (F.schemesCurvesDef_286 p 𝒟.base i) (ϖ i)

end Arithmetic2.AbelianHeights.MatrixLinearNs24
