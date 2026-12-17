import Proofs.General.AuxDefs62
import Proofs.Matrix.MatrixDetLinearMapEq20
import Proofs.Matrix.MatrixDetLinearMap13
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
import Proofs.Scheme.SchemeMvpolyMatrixMem

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.A
open Matrix Complex aux_sym_6671 Filter Topology Metric MvPolynomial AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_6975)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 sym aux_sym_1184 matrixDef_329 aux_sym_1133)
open aux_sym_2832.aux_sym_5475 (aux_sym_7695)
open aux_sym_6671.aux_sym_298 (AuxStruct92 AuxNs2921)

structure aux_sym_10635 : Prop where
  (aux_sym_7167 : aux_sym_9078.aux_sym_5475.aux_sym_6704) (aux_sym_4079 : aux_sym_9078.aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_9078.aux_sym_5475.aux_sym_8014) (aux_sym_6589 : aux_sym_2832.aux_sym_5475.aux_sym_10866) (h_step_30325 : aux_sym_2832.aux_sym_5475.complexNormDef_22) (aux_sym_1837 : aux_sym_10665.complexDef_430)

section
variable {a b : Type} [Fintype a] [Fintype b]
def aux_sym_3178 (φ : a → b) : (b → ℂ) →L[ℂ] a → ℂ := ContinuousLinearMap.pi fun i => .proj (φ i)
theorem complex_analytic_lem_27 (φ : a → b) (v : b → ℂ) : AnalyticAt ℂ (fun y : b → ℂ => y ∘ φ) v := (aux_sym_3178 φ).analyticAt v
theorem of_complex_lem_155 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) : AnalyticAt ℂ (fun y => f (y ∘ φ)) v := AnalyticAt.comp (f := fun y : b → ℂ => y ∘ φ) h (complex_analytic_lem_27 φ v)
theorem complex_analytic_of_norm_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → a → ℂ} {f' : E → b → ℂ} {v : E}
    (h : AnalyticAt ℂ f v) (h' : AnalyticAt ℂ f' v) : AnalyticAt ℂ (fun y => Sum.elim (f y) (f' y)) v :=
  AnalyticAt.pi fun p => p.rec (analyticAt_pi_iff.1 h) (analyticAt_pi_iff.1 h')
theorem complex_deriv_eq_of_analytic_lem_3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) (w : b → ℂ) : fderiv ℂ (fun y => f (y ∘ φ)) v w = fderiv ℂ f (v ∘ φ) (w ∘ φ) :=
  congrArg (· w) (h.differentiableAt.hasFDerivAt.comp v (aux_sym_3178 φ).hasFDerivAt).fderiv
end

section
variable {𝕜 : Type} [RCLike 𝕜] {E p q : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E → Matrix p p 𝕜} {A' : E → Matrix q q 𝕜}
theorem aux_eq_lem_1236 (v w : E) : aux_sym_1133 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) v w = fromBlocks (aux_sym_1133 𝕜 A v w) 0 0 (aux_sym_1133 𝕜 A' v w) := by
  ext (i | i) (k | k) <;> simp [aux_sym_1133]
theorem aux_lem_16150 {s : Set E} (h : matrixDef_329 𝕜 A s) (h' : matrixDef_329 𝕜 A' s) : matrixDef_329 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) s := by
  rintro (i | i) (k | k)
  exacts [h i k, analyticOnNhd_const, analyticOnNhd_const, h' i k]
end
theorem aux_lem_479 {p q R : Type} [DecidableEq p] [DecidableEq q] [Ring R] (A : Matrix p p R) (A' : Matrix q q R) :
    1 - fromBlocks A 0 0 A' = fromBlocks (1 - A) 0 0 (1 - A') := by
  ext (i | i) (k | k) <;> simp [one_apply]
theorem aux_sym_7797 {p q R : Type} [Fintype p] [Fintype q] [Ring R] (A B : Matrix p p R) (A' B' : Matrix q q R) :
    fromBlocks A 0 0 A' * fromBlocks B 0 0 B' = fromBlocks (A * B) 0 0 (A' * B') := by simp [fromBlocks_multiply]
theorem of_matrix_det_lem_58 {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {A : Matrix p p ℂ} {A' : Matrix q q ℂ} (h : (fromBlocks A 0 0 A').det ≠ 0) :
    (fromBlocks A 0 0 A')⁻¹ = fromBlocks A⁻¹ 0 0 A'⁻¹ := by
  rw [det_fromBlocks_zero₂₁, mul_ne_zero_iff] at h
  exact inv_eq_left_inv (by rw [aux_sym_7797, nonsing_inv_mul _ h.1.isUnit, nonsing_inv_mul _ h.2.isUnit, fromBlocks_one])

theorem aux_sym_3665 (a : AuxStruct182) (j : aux_sym_10635) (g r L : ℕ) : ∃ π : aux_sym_2832.aux_sym_5353 g r L →* aux_sym_9078.aux_sym_5458 g, ∀ γ, (π γ).1 = aux_sym_2832.aux_sym_8626 γ.1.1 ∧ ∀ v ∈ aux_sym_7695 g r,
    (aux_sym_9078.den γ.1.1 (sym v)).det ≠ 0 ∧ aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1 v ∈ aux_sym_7695 g r ∧
      aux_sym_2832.aux_sym_358 (sym (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1 v)) = aux_sym_9078.aux_sym_47 (π γ).1 (aux_sym_2832.aux_sym_358 (sym v)) := by
  have aux_sym_1112 := a.l.fld_164 g r
  have aux_sym_9946 := a.l.fld_558 g r
  have aux_sym_1247 := a.G.f.fld_1768
  have ex : ∀ γ : aux_sym_2832.aux_sym_5353 g r L, ∃ (γ₀ : aux_sym_9078.aux_sym_5458 g) (b : aux_sym_2832.aux_sym_8656 g r ℚ) (c : aux_sym_2832.AuxNs4330 r ℚ), γ₀.1 = aux_sym_2832.aux_sym_8626 γ.1.1 ∧ c.IsSymm ∧
      aux_sym_9078.aux_sym_345 γ.1.1 = aux_sym_2832.aux_sym_175 (aux_sym_9078.aux_sym_345 γ₀.1) b c := fun γ => by
    obtain ⟨h1, γ₀, -, -, h2, -⟩ := aux_sym_1112.2.2.1 γ.1 (aux_sym_2832.aux_sym_9218 a.l γ.2)
    obtain ⟨α, h3, b, c, h4, h5⟩ := ((aux_sym_1112.1 ℚ).1 _).1 h1
    refine ⟨γ₀, b, c, h2, h4, h5.trans ?_⟩
    rw [h2, show aux_sym_9078.aux_sym_345 (aux_sym_2832.aux_sym_8626 γ.1.1) = aux_sym_2832.aux_sym_8626 (aux_sym_9078.aux_sym_345 γ.1.1) from rfl, h5, ((aux_sym_1112.1 ℚ).2.2 α h3 b c).1]
  choose π b c e1 e2 aux_sym_7858 using ex
  have sp := fun γ : aux_sym_9078.aux_sym_5458 g => ((aux_sym_1247 g).2.1 γ).1
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_),
    fun γ => ⟨e1 γ, fun v aux_sym_6589 => ?_⟩⟩
  · have := congrArg aux_sym_2832.aux_sym_8626 ((aux_sym_7858 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) (aux_sym_7858 γ) (aux_sym_7858 δ)).trans (((aux_sym_1112.1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
    rw [((aux_sym_1112.1 ℚ).2.2 _ (sp _) _ _).1, ((aux_sym_1112.1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1] at this
    exact this.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  · have d : (aux_sym_9078.den γ.1.1 (sym v)).det ≠ 0 := by
      rw [aux_sym_9946.2.2.1 _ (aux_sym_2832.aux_sym_9218 a.l γ.2), ← e1]
      exact (((aux_sym_1247 g).2.1 _).2 _ aux_sym_6589.2).1
    obtain ⟨a0, a1, -⟩ := aux_sym_9946.1 _ aux_sym_6589
    have a2 := (aux_sym_9946.2.1 (aux_sym_2832.aux_sym_358 _) aux_sym_6589.2 (aux_sym_2832.aux_sym_4028 (sym v)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← aux_sym_7858] at a2
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_sym_9946.2.1 _ (((aux_sym_1247 g).2.2.2 _ (sp (π γ))).2 (aux_sym_2832.aux_sym_358 _) aux_sym_6589.2).1
      (aux_sym_9078.toR (aux_sym_9078.aux_sym_345 (π γ).1) * aux_sym_2832.aux_sym_4028 (sym v) + aux_sym_2832.aux_sym_4062 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        (((a.l.aux_sym_1008 g r).1 ℝ 0 0 0 0 0 (aux_sym_2832.aux_sym_4062 (b γ)) (aux_sym_9078.toR (aux_sym_9078.aux_sym_345 (π γ).1) * aux_sym_2832.aux_sym_4028 (sym v)) 0 0).2.2.2.1.smul
          (2 : ℝ)⁻¹)).map ofReal))
    refine ⟨d, ?_⟩
    rw [aux_sym_7695, Set.mem_setOf, ((j.aux_sym_4079 _ _).2 _ d).2.1, (aux_sym_1247 _).1, a2, (aux_sym_1247 g).1]
    exact ⟨aux_sym_8407, aux_sym_6691⟩

open aux_sym_6671.aux_sym_298.aux_sym_9507 in
theorem aux_sym_522 {D : AuxStruct54} (c : aux_sym_298.AuxStruct68 D) (M : ℕ) : ∃ a ρ aux_sym_4952 aux_sym_2464, AuxNs2921 c M a ρ aux_sym_4952 aux_sym_2464 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
    AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ aux_sym_2464 * aux_sym_4952 = 1 ∧ D.aux_sym_68 D.y₀ * D.aux_sym_68 D.y₀ = D.aux_sym_68 D.y₀ := by
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : aux_sym_3583 D.n P := c.B.map C *ᵥ MvPolynomial.X
  let e : aux_sym_3583 D.n P → aux_sym_5046 D.n P := fun Z => 1 + ad D.L P Z + (C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (eval v).mapMatrix (e Z) = D.e2 fun i => eval v (Z i) := fun v Z => by
    have a : (eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, AuxStruct54.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (eval v) _ (Q p q)).trans
      (congrArg (· * eval v (Q p q)) (eval_C _)))
  have aux_sym_5944 : ∀ v i, eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v => (he v Z).trans (congrArg _ (_root_.funext (aux_sym_5944 v)))
  have e2 : ∀ v, (eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (_root_.funext fun i => (map_neg _ _).trans (congrArg _ (aux_sym_5944 v i))))
  refine ⟨fun γ v => c.cd (aux_sym_47 γ.1 (c.pt v)), (Units.coeHom _).comp (D.aux_sym_5807 M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, aux_eq_lem_1629 D.mem⟩
  · exact (congrArg c.cd (congrFun aux_sym_2281.aux_sym_2678.aux_sym_324 _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (aux_sym_9938 (aux_lem_7335 γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.aux_sym_5811 _ (aux_lem_7335 γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (aux_sym_2281.aux_sym_2678.aux_sym_10662 _ _) _)
  · have : (eval v).mapMatrix (e (-Z) * e Z) = (eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact aux_eq_lem_2314 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact eq_of_complex_lem_819 D.mem _)
    exact congrFun (congrFun this p) q

theorem aux_lem_4839 (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) : auxDef_4103 := fun g r L M B ε => by
  obtain ⟨c, h⟩ := x.aux_sym_6753 B.D
  obtain ⟨a₂, ρ₂, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := h M
  obtain ⟨π, hπ⟩ := aux_sym_3665 a j g r L
  let S : Matrix (Fin (g + r)) (Fin (g + r)) (MvPolynomial (aux_sym_6959 (g + r) ⊕ Fin c.N) ℂ) :=
    of fun i k => MvPolynomial.X (.inl (aux_sym_9078.aux_sym_5475.aux_sym_204 i k))
  have e : ∀ v (T : aux_sym_5046 B.D.n (MvPolynomial _ ℂ)), (T.map (rename Sum.inr)).map (eval (σ := aux_sym_6959 (g + r) ⊕ Fin c.N) v) = T.map (eval (v ∘ .inr)) :=
    fun v T => Matrix.ext fun _ _ => eval_rename _ _ _
  have aux_sym_5370 : ∀ v, S.map (eval v) = sym (v ∘ .inl) := fun v => Matrix.ext fun i k => (eval_X _).trans (aux_sym_9078.aux_sym_5475.aux_eq_lem_12467 (v ∘ .inl) i k).symm
  refine ⟨⟨c, ε, fun γ v => Sum.elim (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1.1 (v ∘ .inl)) (a₂ γ.2 (v ∘ .inr)),
    ⟨⟨fun γ => fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1, by simp⟩, fun γ δ => by simp [fromBlocks_multiply, smul_smul, mul_comm, -zsmul_eq_mul]⟩,
    fromBlocks (fromBlocks 1 S 0 1) 0 0 (aux_sym_4952.map (rename .inr)), fromBlocks (fromBlocks 1 (-S) 0 1) 0 0 (aux_sym_2464.map (rename .inr)),
    ((a.aux_sym_4537 g r).1.preimage (aux_sym_3178 Sum.inl).continuous).inter (c.op.1.preimage (aux_sym_3178 Sum.inr).continuous), fun v aux_sym_6589 => ⟨?_, fun γ => ?_⟩,
    ⟨?_, by simp [fromBlocks_multiply, h₂.2]⟩, fun γ v => ⟨by rw [(aux_sym_6690.1 _ _).1], rfl⟩, fun v => ?_⟩, rfl⟩
  · rw [Prod.snd_one, (h₁ _ aux_sym_6589.2).1]
    exact (congrArg (Sum.elim · _) (j.aux_sym_4079 _ _).1).trans (Sum.elim_comp_inl_inr v)
  · obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (hπ γ.1).2 _ aux_sym_6589.1
    obtain ⟨aux_sym_5404, -, -, aux_sym_9087⟩ := (j.aux_sym_4079 _ _).2 _ aux_sym_8407
    obtain ⟨aux_sym_7089, aux_sym_4226, aux_sym_3940⟩ := (h₁ _ aux_sym_6589.2).2 γ.2
    exact ⟨⟨aux_sym_6691, aux_sym_7089⟩, complex_analytic_of_norm_lem_2 (of_complex_lem_155 _ aux_sym_5404) (of_complex_lem_155 _ aux_sym_4226), fun δ => congrArg₂ Sum.elim (aux_sym_9087 _).2 (aux_sym_3940 _)⟩
  · have := congrArg (rename (R := ℂ) (Sum.inr : _ → aux_sym_6959 (g + r) ⊕ Fin c.N)).mapMatrix h₂.1
    rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    simp [fromBlocks_multiply, this]
  · simp only [fromBlocks_map, e, (aux_sym_6690.2 _).1, (aux_sym_6690.2 _).2, Matrix.map_neg _ (map_neg (eval v)), aux_sym_5370,
      Matrix.map_one _ (map_zero (eval v)) (map_one _), Matrix.map_zero _ (map_zero (eval v)), and_self]

variable {g r L M : ℕ} {B : AuxNs6218 g} (G : AuxNs4042 B r L M)
theorem aux_sym_4863 (γ : aux_sym_298.aux_sym_5458 G.aux_sym_3431) {v : aux_sym_298.complexDef_360 G.aux_sym_3431} (h : v ∈ G.aux_sym_3431.X) :
    aux_sym_298.auxDef_2809 γ v = Sum.elim (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1.1 (v ∘ .inl)) (G.c.cd (aux_sym_47 γ.2.1 (G.c.pt (v ∘ .inr)))) :=
  (aux_sym_298.aux_eq_lem_5262 γ h).trans (G.ha γ v).1
theorem aux_eq_lem_12101 (R : Type) [CommRing R] (γ : aux_sym_298.aux_sym_5458 G.aux_sym_3431) :
    aux_sym_298.aux_sym_2041 R γ = fromBlocks (((G.ε γ.1 : ℤ) : R) • aux_sym_9078.aux_sym_5475.aux_sym_2041 R γ.1.1) 0 0 (γ.2.1.1.map (Int.cast : ℤ → R)) := by
  rw [aux_sym_298.aux_sym_2041, show G.aux_sym_3431.ρ γ = _ from (G.ha γ 0).2]
  ext (i | i) (k | k) <;> simp [aux_sym_9078.aux_sym_5475.aux_sym_2041, -zsmul_eq_mul]
end AuxNs1671.A
