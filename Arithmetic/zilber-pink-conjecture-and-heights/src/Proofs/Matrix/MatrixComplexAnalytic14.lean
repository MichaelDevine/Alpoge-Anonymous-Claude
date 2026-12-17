import Proofs.MvPolynomial.MvpolyMatrixDetDefs13
import Proofs.MvPolynomial.MvpolyMatrixDetLe45
import Proofs.Matrix.MatrixSubmoduleLinearMapEq60
import Proofs.Matrix.MatrixDetTrace
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.A
open Matrix Complex aux_sym_6671 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 sym aux_sym_1184 matrixDef_329 aux_sym_1133 AuxNs14 aux_sym_10288 aux_sym_10930 aux_sym_7103)
open aux_sym_2832.aux_sym_5475 (aux_sym_3459 aux_sym_774)
open aux_sym_6671.aux_sym_298 (AuxStruct92 MatrixComplexStruct)
variable {g : AuxStruct92} {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]

def aux_decl_294 (R : MatrixComplexStruct g p) (R' : MatrixComplexStruct g q) : MatrixComplexStruct g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  K v := fromBlocks (R.K v) 0 0 (R'.K v)
  H v := fromBlocks (R.H v) 0 0 (R'.H v)
  aux_sym_5420 := ⟨aux_lem_16150 R.aux_sym_5420.1 R'.aux_sym_5420.1, aux_lem_16150 R.aux_sym_5420.2 R'.aux_sym_5420.2⟩
  pos v aux_sym_6589 := ⟨by
    have h1 := (R.pos v aux_sym_6589).1
    have h2 := (R'.pos v aux_sym_6589).1
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _),
    fun w => by rw [aux_eq_lem_1236, aux_eq_lem_1236, aux_sym_7797, (R.pos v aux_sym_6589).2, (R'.pos v aux_sym_6589).2]⟩
  inv γ v aux_sym_6589 := by
    rw [← R.inv γ v aux_sym_6589, ← R'.inv γ v aux_sym_6589]
    simp [aux_sym_3459, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  aux_sym_6938 β h h' := by
    obtain ⟨C, c, h1⟩ := R.aux_sym_6938 β h h'
    obtain ⟨C', c', h2⟩ := R'.aux_sym_6938 β h h'
    refine ⟨|C| + |C'|, c + c', fun u hu => ?_⟩
    have k := aux_sym_298.aux_sym_2706.aux_le_lem_1797 hu
    have aux_sym_5270 : (0 : ℝ) ≤ aux_sym_10288 u := zero_le_one.trans k
    have aux_sym_5336 : C * aux_sym_10288 u ^ c ≤ (|C| + |C'|) * aux_sym_10288 u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_right _ _)) (by positivity) (by positivity)
    have aux_sym_5555 : C' * aux_sym_10288 u ^ c' ≤ (|C| + |C'|) * aux_sym_10288 u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_left _ _)) (by positivity) (by positivity)
    have aux_sym_3657 : |(0 : ℝ)| ≤ (|C| + |C'|) * aux_sym_10288 u ^ (c + c') := abs_zero.trans_le (by positivity)
    rw [inv_eq_left_inv ((aux_sym_7797 (R.H (β u))⁻¹ _ (R'.H (β u))⁻¹ _).trans (by
      rw [nonsing_inv_mul _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit, nonsing_inv_mul _ (R'.pos _ (h' hu)).1.det_pos.ne'.isUnit,
        fromBlocks_one]))]
    rintro (i | i) (l | l)
    exacts [(h1 u hu i l).imp (·.trans aux_sym_5336) (·.trans aux_sym_5336), ⟨aux_sym_3657, aux_sym_3657⟩, ⟨aux_sym_3657, aux_sym_3657⟩, (h2 u hu i l).imp (·.trans aux_sym_5555) (·.trans aux_sym_5555)]

def aux_sym_3375 (ρ : aux_sym_298.aux_sym_5458 g →* Matrix p p ℤ) (φ : κ → aux_sym_298.aux_sym_6959 g) {s : Set (κ → ℂ)} (K H : (κ → ℂ) → Matrix p p ℝ)
    (m : ∀ v ∈ g.X, v ∘ φ ∈ s) (aux_sym_5420 : matrixDef_329 ℝ K s ∧ matrixDef_329 ℝ H s) (pos : ∀ v ∈ s, (H v).PosDef ∧ ∀ w, aux_sym_1133 ℝ H v w = H v * aux_sym_1133 ℝ K v (I • w))
    (inv : ∀ γ, ∀ v ∈ g.X, (aux_sym_3459 (ρ γ))ᵀ * H (aux_sym_298.auxDef_2809 γ v ∘ φ) * aux_sym_3459 (ρ γ) = H (v ∘ φ))
    (aux_sym_6938 : ∀ β, AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 s → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ AuxNs14, ∀ i j,
      |H (β u) i j| ≤ C * aux_sym_10288 u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * aux_sym_10288 u ^ c) : MatrixComplexStruct g p :=
  have a : ∀ {F : (κ → ℂ) → Matrix p p ℝ}, matrixDef_329 ℝ F s → matrixDef_329 ℝ (fun v => F (v ∘ φ)) g.X ∧
      ∀ v ∈ g.X, ∀ w, aux_sym_1133 ℝ (fun v => F (v ∘ φ)) v w = aux_sym_1133 ℝ F (v ∘ φ) (w ∘ φ) := fun h =>
    ⟨fun i j v aux_sym_6589 => AnalyticAt.comp (f := fun y : aux_sym_298.complexDef_360 g => y ∘ φ) (h i j _ (m v aux_sym_6589)) (((aux_sym_3178 φ).restrictScalars ℝ).analyticAt v),
      fun v aux_sym_6589 w => Matrix.ext fun i j => congrArg (· w)
        ((h i j _ (m v aux_sym_6589)).differentiableAt.hasFDerivAt.comp v ((aux_sym_3178 φ).restrictScalars ℝ).hasFDerivAt).fderiv⟩
  ⟨ρ, fun v => K (v ∘ φ), fun v => H (v ∘ φ), ⟨(a aux_sym_5420.1).1, (a aux_sym_5420.2).1⟩, fun v aux_sym_6589 => ⟨(pos _ (m v aux_sym_6589)).1, fun w => by
    rw [(a aux_sym_5420.1).2 v aux_sym_6589, (a aux_sym_5420.2).2 v aux_sym_6589, (pos _ (m v aux_sym_6589)).2]; rfl⟩, inv,
    fun β h h' => aux_sym_6938 _ (fun u hu => (complex_analytic_lem_27 φ _).comp (h u hu)) fun u hu => m _ (h' hu)⟩

theorem aux_sym_4616 (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) {g r L M : ℕ} {B : AuxNs6218 g} (G : AuxNs4042 B r L M) :
    ∃ R : MatrixComplexStruct G.aux_sym_3431 ((aux_sym_9078.aux_sym_6975 g ⊕ Fin B.D.n) ⊕ Unit), (∀ γ, R.ρ γ = fromBlocks (fromBlocks (aux_sym_2832.aux_sym_8626 γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
      (∀ v, R.K v = fromBlocks (fromBlocks (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 (G.aux_sym_283 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.aux_sym_283 v).2)) 0 0 0) ∧
      ∀ γ, ∀ v ∈ G.aux_sym_3431.X, R.K (aux_sym_298.auxDef_2809 γ v) = aux_sym_3459 (R.ρ γ) * R.K v * aux_sym_3459 (R.ρ γ⁻¹) := by
  obtain ⟨π, hπ⟩ := aux_sym_3665 a j g r L
  obtain ⟨a₂, ρ₂, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := aux_sym_522 G.c M
  obtain ⟨R₂, r1, r2⟩ := aux_sym_298.MatrixSubmoduleNs8.aux_sym_1338 aux_sym_9078.aux_sym_5475.aux_lem_19748 x.aux_sym_5608 B.D G.c M a₂ ρ₂ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690
  obtain ⟨R₁, s1, s2, aux_sym_7098⟩ := (j.aux_sym_6589 g).1
  let φ : aux_sym_6959 g → aux_sym_298.aux_sym_6959 G.aux_sym_3431 := fun p => .inl (aux_sym_9078.aux_sym_5475.aux_sym_204 (Fin.castAdd r p.1.1) (Fin.castAdd r p.1.2))
  have e0 : ∀ v : aux_sym_298.complexDef_360 G.aux_sym_3431, v ∘ φ = aux_sym_1184 (aux_sym_2832.aux_sym_358 (sym (v ∘ .inl))) := fun v => funext fun p => (aux_sym_9078.aux_sym_5475.aux_eq_lem_12467 (v ∘ .inl) _ _).symm
  have e1 : ∀ v : aux_sym_298.complexDef_360 G.aux_sym_3431, sym (v ∘ φ) = aux_sym_2832.aux_sym_358 (sym (v ∘ .inl)) := fun v =>
    (congrArg sym (e0 v)).trans (aux_sym_9078.aux_sym_5475.aux_eq_lem_13595 (congrArg aux_sym_2832.aux_sym_358 (aux_sym_9078.aux_sym_5475.aux_eq_lem_10538 (v ∘ .inl))))
  have m : ∀ v ∈ G.aux_sym_3431.X, v ∘ φ ∈ aux_sym_7103 g := fun v h => (congrArg (· ∈ aux_sym_9078.aux_sym_5808 g) (e1 v)).mpr h.1.2
  have e2 : ∀ γ, ∀ v ∈ G.aux_sym_3431.X, aux_sym_298.auxDef_2809 γ v ∘ φ = aux_sym_9078.aux_sym_5475.auxDef_2809 (π γ.1) (v ∘ φ) := fun γ v h => by
    rw [e0, aux_sym_4863 G γ h, aux_sym_9078.aux_sym_5475.auxDef_2809, aux_sym_9078.aux_sym_5475.auxDef_2809, e1]
    exact congrArg aux_sym_1184 ((hπ γ.1).2 _ h.1).2.2
  have aux_sym_7858 := fun γ v h => (congrArg (· ∘ Sum.inr) (aux_sym_4863 G γ (v := v) h)).trans
    ((aux_sym_298.aux_eq_lem_5262 (g := ⟨_, _, _, _, a₂, ρ₂, aux_sym_4952, aux_sym_2464, _, G.c.op.1, h₁, h₂⟩) γ.2 h.2).trans (aux_sym_6690.1 _ _).1).symm
  refine ⟨aux_decl_294 (aux_decl_294 (aux_sym_3375 (R₁.ρ.comp (π.comp (.fst _ _))) φ aux_sym_10930 aux_sym_774 m ⟨(j.aux_sym_725 g).2.1, fun i l =>
    (((aux_sym_9078.aux_sym_5475.aux_lem_19748 ℝ _ _).1 _ _ _ _ _ (aux_sym_298.aux_sym_2706.of_matrix_lem_257 _) (j.aux_sym_725 g).2.1).1 i l).neg⟩
    (fun v h => ⟨aux_sym_7098 v ▸ R₁.pos v h, fun w => by simpa only [s2, aux_sym_7098] using R₁.aux_sym_1508 v h w⟩)
    (fun γ v h => by rw [e2 γ v h, ← aux_sym_7098, ← aux_sym_7098]; exact R₁.inv _ _ (m v h)) fun β h h' => ?_)
    (aux_sym_3375 (R₂.ρ.comp (.snd _ _)) .inr R₂.K R₂.H (fun _ h => h.2) R₂.aux_sym_5420 R₂.pos
      (fun γ v h => by rw [aux_sym_7858 γ v h]; exact R₂.inv _ _ h.2) R₂.aux_sym_6938)) (aux_sym_298.aux_sym_2706.triv _ _), fun γ => ?_, fun v => ?_, fun γ v h => ?_⟩
  · obtain ⟨C, hC⟩ := j.h_step_30325 g β h h'
    refine ⟨C, 1, fun u hu => ?_⟩
    have b := (hC u hu).2
    rw [pow_one, inv_eq_right_inv (B := -(aux_sym_10930 (β u) * J (Fin g) ℝ)) (by
      rw [aux_sym_774, neg_mul_neg, mul_assoc, ← mul_assoc (aux_sym_10930 _), show aux_sym_10930 (β u) * aux_sym_10930 (β u) = -1 from (j.aux_sym_7167 g _ (h' hu)).2.1.1, neg_one_mul,
        mul_neg, J_squared, neg_neg]), aux_sym_774, ← fromBlocks_toBlocks (aux_sym_10930 (β u))]
    rintro (i | i) (l | l) <;> simp [J, fromBlocks_multiply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, b]
  · show fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1 = _
    rw [s1, r1, (hπ _).1]
    rfl
  · show fromBlocks (fromBlocks (aux_sym_9078.aux_sym_822 (sym (v ∘ φ))) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 = _
    rw [e1, r2]
    rfl
  · show fromBlocks (fromBlocks (aux_sym_10930 (aux_sym_298.auxDef_2809 γ v ∘ φ)) 0 0 (R₂.K (aux_sym_298.auxDef_2809 γ v ∘ .inr))) 0 0 0 = aux_sym_3459 (fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1) *
      fromBlocks (fromBlocks (aux_sym_10930 (v ∘ φ)) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 * aux_sym_3459 (fromBlocks (fromBlocks (R₁.ρ (π γ.1⁻¹)) 0 0 (R₂.ρ γ.2⁻¹)) 0 0 1)
    have aux_sym_1524 := aux_sym_298.aux_sym_9507.aux_lem_7335 γ.2.2
    rw [e2 γ v h, ((j.aux_sym_725 g).2.2 _).2 _ (m v h), aux_sym_4863 G γ h, s1, s1, r1, r1, r2, r2, map_inv, Sum.elim_comp_inr,
      (G.c.bij.2 _ (aux_sym_298.aux_sym_9507.aux_sym_9938 aux_sym_1524 (G.c.bij.1 _ h.2).1)).2.1, aux_sym_47, aux_sym_6671.L.aux_eq_lem_8366 aux_sym_1524]
    simp only [aux_sym_3459, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, aux_sym_7797, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul]
    rfl

theorem aux_sym_9124 (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) : auxDef_8214 := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ G _ _ _ =>
  (aux_sym_4616 a x j G).imp fun _ h => ⟨h.1, h.2.1⟩⟩
end AuxNs1671.A
