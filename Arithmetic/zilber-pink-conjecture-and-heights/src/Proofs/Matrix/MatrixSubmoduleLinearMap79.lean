import Proofs.Submodule.SubmoduleLinearMapTendstoNeZero
import Proofs.Matrix.MatrixSubmoduleLinIndep19
import Proofs.Matrix.MatrixComplexNormIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.aux_sym_10325
open Matrix Complex Filter Topology aux_sym_6671.L
open NormedSpace (exp)
variable (D : AuxStruct54)

scoped instance aux_sym_8942 : LieRing (aux_sym_3583 D.n ℝ) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := ad D.L ℝ x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (aux_sym_5935 x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := aux_sym_6513
  leibniz_lie := aux_sym_211
scoped instance la : LieAlgebra ℝ (aux_sym_3583 D.n ℝ) where
  toModule := Pi.Function.module (Fin D.n) ℝ ℝ
  lie_smul _ _ _ := mulVec_smul _ _ _
def aux_sym_4428 : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ y)
  (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
  (fun _ _ _ => by simp only [mulVec_add, dotProduct_add]) fun _ _ _ => by simp only [mulVec_smul, dotProduct_smul]
def aux_decl_176 (y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ := (aux_sym_2332 D.L y).mulVecLin
def aux_sym_8863 (Z : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ := (exp (ad D.L ℝ Z)).mulVecLin
abbrev aux_sym_3334 : Prop := A.AuxNs188 (aux_sym_4428 D) (aux_decl_176 D) (aux_sym_8863 D) D.X (fun y _ e => AuxNs4960 D y e) fun Y => D.aux_sym_1065 (I • aux_sym_135 Y)
def aux_sym_7793 (φ : ℝ →ₗ[ℚ] ℚ) : aux_sym_3583 D.n ℝ →+ aux_sym_3583 D.n ℝ := .mk' (fun x => aux_sym_8218 (φ ∘ x)) fun x y => funext fun i => by simp [aux_sym_8218]
variable {D}
def aux_sym_6682 (S : Submodule ℝ (aux_sym_3583 D.n ℝ)) : aux_sym_5898 D.n := (S.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)

theorem eq_of_submodule_lem_9 {S : Submodule ℝ (aux_sym_3583 D.n ℝ)} (h : A.aux_sym_3464 (aux_sym_7793 D) S) : aux_sym_4713 (aux_sym_6682 S) = S :=
  le_antisymm (aux_lem_31391.2 fun _ => id) fun x m => aux_lem_33201.2 fun φ => h φ x m
theorem aux_sym_638 : ∃ φ, A.aux_sym_9152 (aux_sym_7793 D) φ := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  refine ⟨φ, fun S x h => (aux_lem_31391 (U := aux_sym_6682 S)).2 (fun _ => id) (aux_lem_33201.2 h), fun φ ψ u x => ?_,
    fun ψ u => congrArg aux_sym_8218 (funext fun i => LinearMap.congr_fun e (ψ (u i)))⟩
  show aux_sym_8218 (φ ∘ (ad D.L ℝ (aux_sym_8218 (ψ ∘ u)) *ᵥ x)) = ad D.L ℝ (aux_sym_8218 (ψ ∘ u)) *ᵥ aux_sym_8218 (φ ∘ x)
  rw [aux_eq_lem_7051, aux_eq_lem_11692, eq_of_matrix_linear_map_lem_13]

theorem aux_sym_1750 (y u v : aux_sym_3583 D.n ℝ) : A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) u v = u ⬝ᵥ D.aux_sym_6532 y *ᵥ v := by
  rw [AuxStruct54.aux_sym_6532, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rfl
theorem aux_decl_511 {y : aux_sym_3583 D.n ℝ} (h : y ∈ aux_sym_8060 D.L) : A.AuxStruct67 (aux_sym_4428 D) (aux_decl_176 D y) where
  tr x z := (trace_eq_lem_82 x z).trans ((trace_toLin'_eq _).symm.trans
    (congrArg _ (LinearMap.ext fun v => (mulVec_mulVec v _ _).symm)))
  sq := aux_decl_268 h
  lie := (aux_lem_19859 h.1).aux_sym_1028
  iso x z := by
    show (aux_sym_2332 D.L y *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L y *ᵥ z
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, aux_eq_lem_3989 h, mulVec_mulVec]
  pos x n := neg_pos.1 (((aux_lem_13689 h).dotProduct_mulVec_pos n).trans_eq (aux_sym_1750 y x x).symm)

theorem aux_sym_1933 (Z x : aux_sym_3583 D.n ℝ) : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (D.aux_sym_905 x) (D.aux_sym_905 (exp (ad D.L ℝ Z) *ᵥ x)) := by
  rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_106]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (exp_lem_16 Z x)).trans
    (Matrix.map_mul (f := ofRealHom)))
theorem aux_lem_20500 {g : aux_sym_5046 D.n ℂ} {x y : aux_sym_3583 D.n ℝ} (h : complexDef_122 D g x y) (Z : aux_sym_3583 D.n ℝ) :
    complexDef_122 D ((exp (ad D.L ℝ Z)).map ofReal * g) x (exp (ad D.L ℝ Z) *ᵥ y) :=
  ⟨exp_mem_lem_9 Z h.1, (aux_iff_lem_705 (aux_sym_10142 (exp_mem_lem_9 Z h.1))).2 (by
    rw [eq_of_matrix_lem_759, ← mulVec_mulVec, ← mulVec_sub, mulVec_mulVec, ← (aux_sym_1933 Z y).eq, ← mulVec_mulVec, (aux_iff_lem_705 (aux_sym_10142 h.1)).1 h.2,
      mulVec_smul])⟩

theorem aux_sym_7325 (sp : auxDef_10148) {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : A.AuxNs5672 (aux_sym_4428 D) (aux_decl_176 D y) y fun _ e => AuxNs4960 D y e := by
  refine ⟨aux_decl_511 (aux_sym_10142 h), aux_eq_lem_13542, fun _ => aux_eq_zero_lem_480 (aux_sym_10142 h), fun H m => ?_⟩
  obtain ⟨r, e, l, a, b, o, k⟩ := sp D y h H ((aux_iff_lem_1958 (aux_sym_10142 h)).2 m)
  refine ⟨r, e, fun i => l i / 2, fun _ _ u => div_lt_div_of_pos_right (a u) two_pos, fun i => ⟨half_pos (b i).1, (b i).2⟩, o,
    ⟨fun i j => (o.aux_sym_1126 i j).1, fun i j => (o.aux_sym_1126 i j).2, o.aux_sym_5108, fun i => (smul_lie _ _ _).trans
      ((congrArg ((-4 : ℝ) • ·) (o.sl2 i)).trans ?_)⟩, k.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · exact (smul_smul _ _ _).trans (congrArg (· • e i) (by norm_num))
  · exact (congrArg (· • aux_sym_1028 D ℝ (e i) (aux_sym_5344 D y *ᵥ e i)) (by ring)).trans (smul_smul (l i / 2) (-4 : ℝ) _).symm

theorem aux_sym_8472 (Z Y x y : aux_sym_3583 D.n ℝ) (h : D.aux_sym_1065 (I • aux_sym_135 Y) x y) : D.aux_sym_1065 (I • aux_sym_135 (aux_sym_8863 D Z Y)) (aux_sym_8863 D Z x) (aux_sym_8863 D Z y) := by
  have s : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (ad D.L ℂ (I • aux_sym_135 Y)) (ad D.L ℂ (I • aux_sym_135 (aux_sym_8863 D Z Y))) := by
    rw [aux_sym_8511, aux_sym_8511]
    exact (aux_sym_1933 Z Y).smul_right I
  have s' : SemiconjBy _ (D.e2 (I • aux_sym_135 Y)) (D.e2 (I • aux_sym_135 (aux_sym_8863 D Z Y))) :=
    ((SemiconjBy.one_right _).add_right s).add_right ((s.pow_right 2).smul_right _)
  have := aux_lem_20500 (g := D.e2 (I • aux_sym_135 Y)) h Z
  rw [s'.eq, complexDef_122, ← mulVec_mulVec, ← eq_of_matrix_lem_759 _ x] at this
  exact this

theorem aux_sym_3558 (sp : auxDef_10148) (s2 : sumDef_87) (tr : auxDef_768) (ev : submoduleContinuousExpDef) (lt : LT) : aux_sym_3334 D where
  aux_sym_7325 _ := aux_sym_7325 sp
  aux_sym_5344 y v := by
    show aux_sym_2332 D.L y *ᵥ v = v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  wt y h _ e o m x n k := (s2 D _ e y h o m x n k).imp_right fun a i => (a i).1
  aux_sym_1110 y h _ e t o := tr D _ e t y h o
  lie Z := (exp_lem_16 Z).aux_sym_1028
  iso Z x y := by
    show (exp (ad D.L ℝ Z) *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ exp (ad D.L ℝ Z) *ᵥ y = x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ y
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (exp_lem_16 Z).aux_sym_9261 (exp_eq_lem_88 _)]
  mem Z _ := exp_mem_lem_9 Z
  inv Z v := by
    show exp (ad D.L ℝ Z) *ᵥ exp (ad D.L ℝ (-Z)) *ᵥ v = v
    rw [mulVec_mulVec, aux_eq_lem_14178, exp_eq_lem_88, one_mulVec]
  aux_sym_7358 _ := (ev.1 _ _).1
  aux_sym_5353 _ := (ev.1 _ _).2.1
  cont _ := (ev.2 D).1.matrix_mulVec continuous_const
  aux_sym_8472 := aux_sym_8472
  cl := (aux_lem_2630 D.mem).2
  lt S h := (lt D S h).imp_left fun k y m O o => by
    obtain ⟨ε, a, b⟩ := Metric.mem_nhds_iff.1 o
    exact (k y m ε a).mono fun x ⟨Z, u, v, w⟩ => ⟨Z, u, b (mem_ball_zero_iff.2 v), w⟩

theorem aux_sym_27 (s2 : aux_sym_9078.aux_sym_7370) (P : aux_sym_5527 D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (aux_sym_3583 D.n ℝ))
    (χ : aux_sym_3583 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ φ x i, bs.repr x i = 0 → bs.repr (aux_sym_7793 D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.aux_sym_22 P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, aux_sym_8407, aux_sym_6691⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (aux_sym_3583 D.n ℝ), (∀ x i, bs.repr x i = (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = aux_sym_7426 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (aux_eq_lem_10532 P).1 (aux_eq_lem_10532 P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.aux_sym_22 P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : aux_sym_7426 ℝ P⁻¹ = aux_sym_4062 (aux_sym_7426 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [aux_sym_8407, e] at h ⊢
    refine (congrFun ((eq_of_matrix_lem_481 _ _).trans (congrArg aux_sym_8218 (eq_of_matrix_linear_map_lem_13 φ _ x).symm)) i).trans ?_
    rw [aux_sym_8218, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) (aux_sym_7426 ℝ P *ᵥ a) v = a ⬝ᵥ ((aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 y * aux_sym_7426 ℝ P) *ᵥ aux_sym_7426 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [aux_sym_1750, mulVec_mulVec, mul_assoc, (aux_eq_lem_10532 P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have aux_sym_5336 := fun v => k (aux_sym_7426 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (aux_sym_7426 ℝ P), (aux_eq_lem_10532 P).1, one_mulVec] at aux_sym_5336
  simp only [aux_sym_8407, aux_sym_6691]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (aux_sym_5336 x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((aux_sym_5336 v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (aux_sym_7426 ℝ P⁻¹), (aux_eq_lem_10532 P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

end aux_sym_6671.N.aux_sym_10325
