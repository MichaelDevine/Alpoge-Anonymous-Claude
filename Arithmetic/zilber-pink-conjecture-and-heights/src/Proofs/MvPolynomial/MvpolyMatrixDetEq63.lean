import Proofs.MvPolynomial.MvpolyMatrixSubgroup8
import Proofs.MvPolynomial.MvpolyMatrixDet195

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_eq_lem_10130 : aux_sym_8626 (1 : AuxNs196 (g + r) ℤ) = 1 :=
  Matrix.submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
def hat (H : AuxNs165) (Γ : Subgroup (aux_sym_5458 g)) (r : ℕ) : Subgroup (aux_sym_5458 (g + r)) where
  carrier := {γ | AuxNs3229 γ ∧ ∃ γ₀ ∈ Γ, γ₀.1 = aux_sym_8626 γ.1}
  one_mem' := ⟨AuxNs3229.aux_sym_62, 1, Γ.one_mem, aux_eq_lem_10130.symm⟩
  mul_mem' := by
    rintro γ δ ⟨a, γ₀, x, e⟩ ⟨b, δ₀, y, e'⟩
    exact ⟨AuxNs3229.mul a b, _, Γ.mul_mem x y, by rw [H.aux_eq_lem_6043 b a, ← e, ← e']; rfl⟩
  inv_mem' := by
    rintro γ ⟨a, γ₀, x, e⟩
    obtain ⟨δ₀, b, c, d⟩ := H.aux_decl_456 (AuxNs3229.aux_decl_130 a)
    have : δ₀ * γ₀ = 1 := Subtype.ext (by
      rw [show (δ₀ * γ₀).1 = δ₀.1 * γ₀.1 from rfl, e, ← H.aux_eq_lem_10275 d, ← H.aux_eq_lem_6043 a (AuxNs3229.aux_decl_130 a), inv_mul_cancel]
      exact aux_eq_lem_10130)
    exact ⟨AuxNs3229.aux_decl_130 a, δ₀, by rw [eq_inv_of_mul_eq_one_left this]; exact Γ.inv_mem x, (H.aux_eq_lem_10275 d).symm⟩
theorem mem_of_subgroup_lem_11 (H : AuxNs165) {Γ : Subgroup (aux_sym_5458 g)} {N : ℕ} (hN : ∀ γ : aux_sym_5458 g, AuxNs1940 N γ.1 1 → γ ∈ Γ) {γ : aux_sym_5458 (g + r)}
    (p : AuxNs3229 γ) (h : AuxNs1940 N (aux_sym_8626 γ.1) 1) : γ ∈ hat H Γ r := by
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 p
  exact ⟨p, γ₀, hN _ (by rwa [← H.aux_eq_lem_10275 d]), (H.aux_eq_lem_10275 d).symm⟩
theorem of_subgroup_lem_7 (H : AuxNs165) {Γ : Subgroup (aux_sym_5458 g)} {N : ℕ} (aux_sym_3759 : 0 < N) (hN : ∀ γ : aux_sym_5458 g, AuxNs1940 N γ.1 1 → γ ∈ Γ) :
    subgroupDef_7 (hat H Γ r) :=
  ⟨fun _ h => h.1, N, aux_sym_3759, fun γ p h => mem_of_subgroup_lem_11 H hN p fun i j => by rw [← aux_eq_lem_10130 (r := r)]; exact h _ _⟩
theorem le_of_subgroup_lem_4 (H : AuxNs165) (aux_sym_9404 : DetComplexDerivStruct g (n + 1) M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} {N : ℕ}
    (hN : ∀ γ : aux_sym_5458 g, AuxNs1940 N γ.1 1 → γ ∈ Γ) (aux_sym_3308 : N ∣ M) : aux_sym_5353 g (n + 1) M ≤ hat H Γ (n + 1) := fun δ h =>
  mem_of_subgroup_lem_11 H hN ((aux_sym_9404.mem δ).1 h).1 (aux_sym_918.aux_sym_7137 (aux_sym_3308.mul_left 2)
    ((aux_sym_9404.aux_sym_6874 δ h).1.resolve_right fun a => n.succ_ne_zero a.1))

def aux_decl_63 (T : aux_sym_3628 (g + (n + 1))) : Fin g → ℂ := fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)
theorem aux_eq_lem_15773 (τ : aux_sym_3628 g) (V : aux_sym_8656 g (n + 1) ℝ) (s : aux_sym_3628 (n + 1)) : aux_decl_63 (aux_sym_283 τ V s) = aux_sym_5201 τ fun i => V i 0 := by
  funext i
  simp only [aux_decl_63, aux_sym_283, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
  rfl
theorem aux_eq_lem_10297 (τ : aux_sym_3628 g) (V : aux_sym_8656 g (n + 1) ℝ) (s : aux_sym_3628 (n + 1)) :
    aux_sym_283 τ V s (Fin.natAdd g 0) (Fin.natAdd g 0) = s 0 0 - aux_decl_318 τ fun i => V i 0 := by
  have a : ((aux_sym_267 V.toRows₂)ᵀ * (aux_sym_9036 τ * aux_sym_267 V)) 0 0 = aux_decl_318 τ fun i => V i 0 := rfl
  have b : ((aux_sym_9036 τ * aux_sym_267 V)ᵀ * aux_sym_267 V.toRows₂) 0 0 = aux_decl_318 τ fun i => V i 0 := dotProduct_comm _ _
  simp only [aux_sym_283, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, a, b, smul_eq_mul]
  ring
theorem aux_eq_lem_4171 (a b : ℂ) : aux_sym_2758 (a + b) = aux_sym_2758 a * aux_sym_2758 b := aux_sym_918.aux_lem_32162 a b
def aux_sym_8806 (m : ℕ) (f : aux_sym_3628 g → (Fin g → ℂ) → ℂ) (T : aux_sym_3628 (g + (n + 1))) : ℂ :=
  f (aux_sym_358 T) (aux_decl_63 T) * aux_sym_2758 (m * T (Fin.natAdd g 0) (Fin.natAdd g 0))
theorem eq_of_complex_lem_1054 (H : AuxNs165) (f : aux_sym_3628 g → (Fin g → ℂ) → ℂ) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (V : aux_sym_8656 g (n + 1) ℝ)
    {s : aux_sym_3628 (n + 1)} (hs : s.IsSymm) : aux_sym_8806 m f (aux_sym_283 τ V s) = aux_sym_10603 m f τ (fun i => V i 0) * aux_sym_2758 (m * s 0 0) := by
  rw [aux_sym_8806, H.aux_eq_lem_6941 hτ V hs, aux_eq_lem_15773, aux_eq_lem_10297, aux_sym_10603, mul_assoc, ← aux_eq_lem_4171]
  congr 2; ring
theorem aux_eq_lem_8034 (m : ℕ) (S : aux_sym_3628 (n + 1)) : aux_sym_6144 ((m : ℚ) • single 0 0 1) S = aux_sym_2758 (m * S 0 0) := by
  have : ((m : ℚ) • single 0 0 1 : AuxNs4330 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = single 0 0 (m : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [aux_sym_6144, this, trace_single_mul, smul_eq_mul]
theorem aux_sym_6981 {R : Type} [Field R] (p q : aux_sym_8656 g (n + 1) R) :
    (qᵀ * J (Fin g) R * p) 0 0 = (fun i => q i 0) ⬝ᵥ J (Fin g) R *ᵥ fun i => p i 0 := by
  rw [Matrix.mul_assoc]; rfl
theorem of_subgroup_complex_lem_13 (H : AuxNs165) {Γ : Subgroup (aux_sym_5458 g)} {f : aux_sym_3628 g → (Fin g → ℂ) → ℂ} (h : matrixDetSubgroupDef_3 Γ k m (aux_sym_10603 m f))
    {γ : aux_sym_5458 (g + (n + 1))} {γ₀ b κ} (d : AuxNs998 γ γ₀ b κ) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (V : aux_sym_8656 g (n + 1) ℝ)
    {s : aux_sym_3628 (n + 1)} (hs : s.IsSymm) : aux_sym_8806 m f (aux_sym_47 γ.1 (aux_sym_283 τ V s)) =
      aux_sym_10603 m f (aux_sym_47 γ₀.1 τ) (toR (aux_sym_345 γ₀.1) *ᵥ fun i => V i 0) * aux_sym_2758 (m * s 0 0) := by
  have a := aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ
  have aux_sym_8738 : (fun i => aux_sym_4062 (aux_sym_6010 b) i 0) = fun i => ((b i 0 : ℤ) : ℝ) := by funext i; simp [aux_sym_4062, aux_sym_6010]
  have e1 : (fun i => (toR (aux_sym_345 γ₀.1) * V + aux_sym_4062 (aux_sym_6010 b)) i 0) =
      (toR (aux_sym_345 γ₀.1) *ᵥ fun i => V i 0) + fun i => ((b i 0 : ℤ) : ℝ) := by rw [← aux_sym_8738]; rfl
  obtain ⟨x, hx⟩ : ∃ x : ℤ, κ 0 0 = x := by
    have := d.aux_decl_427 0 0
    have z : ∀ y : aux_sym_6975 g → ℚ, y ⬝ᵥ J (Fin g) ℚ *ᵥ y = 0 := fun y => by
      simp [J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, mul_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, aux_sym_6981, z, smul_zero, sub_zero] at this
    exact ⟨_, this⟩
  have e2 : aux_sym_76 (aux_sym_345 γ₀.1) (aux_sym_6010 b) κ V 0 0 =
      x - aux_sym_165 (fun i => ((b i 0 : ℤ) : ℝ)) (toR (aux_sym_345 γ₀.1) *ᵥ fun i => V i 0) := by
    rw [aux_sym_76, aux_sym_6869, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, aux_sym_6981, aux_sym_6981, aux_sym_8738]
    change ((κ 0 0 : ℚ) : ℝ) + (2 : ℝ)⁻¹ * (aux_sym_165 (toR (aux_sym_345 γ₀.1) *ᵥ fun i => V i 0) _ -
      aux_sym_165 _ (toR (aux_sym_345 γ₀.1) *ᵥ fun i => V i 0)) = _
    rw [hx, aux_sym_524 (fun i => ((b i 0 : ℤ) : ℝ)), Rat.cast_intCast]; ring
  rw [H.aux_lem_22877 hτ V hs d, eq_of_complex_lem_1054 H f a _ (hs.add (aux_lem_20493 (H.aux_lem_8711 _ _ d.aux_sym_4960 V))), e1, h.2.1 _ a _ fun i => b i 0,
    Matrix.add_apply, aux_sym_267, Matrix.map_apply, e2, mul_comm (aux_sym_2758 _), mul_assoc, ← aux_eq_lem_4171, ← mul_one (aux_sym_2758 (m * s 0 0)),
    ← show aux_sym_2758 ((m * x : ℤ) : ℂ) = 1 from aux_sym_918.aux_lem_5761 _, ← aux_eq_lem_4171, aux_sym_165]
  congr 2; push_cast; ring
theorem of_subgroup_complex_lem_19 (H : AuxNs165) (aux_sym_2324 : matrixSubgroupComplexDef_3) {Γ : Subgroup (aux_sym_5458 g)} {f : aux_sym_3628 g → (Fin g → ℂ) → ℂ} (h : MatrixDetSubgroupStruct Γ k m f) :
    MatrixDetTraceStruct (hat H Γ (n + 1)) k ((m : ℚ) • single 0 0 1) (aux_sym_8806 m f) := by
  have j := (((aux_sym_2324 g).2 Γ k m f).1 h).2
  refine ⟨(h.holo.comp (f := fun T : Fin (g + (n + 1)) → Fin (g + (n + 1)) → ℂ =>
    (fun i j => T (Fin.castAdd _ i) (Fin.castAdd _ j), fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)))
    (by fun_prop) fun T t => t.2).mul (by simp only [aux_sym_2758, Matrix.of_apply]; fun_prop), ?_, fun T t S s => ?_,
    fun γ p c c0 => ?_⟩
  · rintro γ ⟨p, γ₁, x, e⟩ T t
    obtain ⟨γ₀, b, κ, d⟩ := H.aux_decl_456 p
    obtain rfl : γ₁ = γ₀ := Subtype.ext (e.trans (H.aux_eq_lem_10275 d))
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [of_subgroup_complex_lem_13 H j d hτ V hs, j.1 _ x τ hτ, H.aux_lem_137 d, H.aux_eq_lem_6941 hτ V hs, eq_of_complex_lem_1054 H f hτ V hs, mul_assoc]
  · obtain ⟨τ, hτ, V, s', hs, rfl⟩ := H.rep t
    change _ = aux_sym_6144 _ S * _
    rw [← H.aux_eq_lem_15556 hτ V hs, eq_of_complex_lem_1054 H f hτ V hs, eq_of_complex_lem_1054 H f hτ V (hs.add s), aux_eq_lem_8034, Matrix.add_apply, mul_add, aux_eq_lem_4171]
    ring
  · obtain ⟨γ₀, b, κ, d⟩ := H.aux_decl_456 p
    obtain ⟨C, hC⟩ := j.2.2 γ₀ c c0
    refine ⟨C, fun T t aux_sym_6886 => ?_⟩
    have p1 : ((aux_sym_358 T).map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      convert aux_sym_6886.submatrix (Fin.castAdd (n + 1)) using 1
      ext i j; simp [aux_sym_358, Matrix.one_apply]
    have p2 := ((H.aux_sym_9946 g _).1 T t).2.2.1.1 ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef aux_sym_6886⟩
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [H.aux_eq_lem_6941 hτ V hs] at p1
    rw [H.aux_eq_lem_5798 hτ V hs] at p2
    have aux_sym_838 : 0 < (s 0 0).im := p2.diag_pos (i := 0)
    have aux_sym_2364 : ‖aux_sym_2758 (m * s 0 0)‖ ≤ 1 := by
      have : (2 * Real.pi * I * (m * s 0 0)).re = -(2 * Real.pi * (m * (s 0 0).im)) := by simp
      rw [aux_sym_2758, Complex.norm_exp, this, Real.exp_le_one_iff, neg_nonpos]
      positivity
    rw [of_subgroup_complex_lem_13 H j d hτ V hs, H.aux_lem_137 d, H.aux_eq_lem_6941 hτ V hs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) aux_sym_2364).trans (hC τ hτ p1 _)

def aux_sym_5577 (j : Fin n) : aux_sym_6554 (n + 1) := some ⟨(j.succ, j.succ), le_rfl⟩
theorem aux_eq_lem_12507 {K : Type} [DivisionRing K] (j : Fin n) : (fun i => (aux_sym_317 (aux_sym_5577 j) i : K)) = Pi.single j.succ 1 := by
  funext i
  simp only [aux_sym_317, aux_sym_5577, Option.elim, or_self, Pi.single_apply]
  split_ifs <;> simp
theorem aux_eq_lem_769 (j : Fin n) (S : aux_sym_3628 (n + 1)) : aux_sym_6144 (aux_sym_255 (aux_sym_5577 j)) S = ex (S j.succ j.succ / 2) := by
  rw [complex_eq_lem_190, aux_eq_lem_12507]; simp
theorem aux_eq_lem_10680 (S : aux_sym_3628 r) : aux_sym_6144 (aux_sym_255 none) S = 1 := by
  rw [show aux_sym_255 none = (0 : AuxNs4330 r ℚ) by ext i j; simp [aux_sym_255, aux_sym_317], aux_eq_lem_10267]
theorem of_complex_lem_280 (t : ℂ) : (t • single 0 0 1 : aux_sym_3628 (n + 1)).IsSymm :=
  Matrix.IsSymm.smul (by rw [Matrix.IsSymm, transpose_single]) t
theorem aux_eq_lem_7194 (aux_sym_2324 : matrixSubgroupComplexDef_3) {p : complexDef_126 g n} (h : p ∈ aux_decl g n) : ∃ v, p.2.1 = aux_sym_5201 p.1 v ∧
    aux_sym_178 p = aux_sym_283 p.1 (aux_sym_3836 n v) (aux_sym_6360 p.2.2 + aux_decl_318 p.1 v • single 0 0 1) ∧ (aux_sym_6360 p.2.2 + aux_decl_318 p.1 v • single 0 0 1).IsSymm := by
  obtain ⟨τ, z, y⟩ := p
  obtain ⟨v, rfl⟩ := ((aux_sym_2324 g).1 τ h.1).1 z
  exact ⟨v, rfl, eq_of_complex_lem_151 τ v y, (isSymm_diagonal _).add (of_complex_lem_280 _)⟩
theorem aux_lem_31915 (H : AuxNs165) (aux_sym_2324 : matrixSubgroupComplexDef_3) {p : complexDef_126 g n} (h : p ∈ aux_decl g n) : aux_sym_178 p ∈ aux_sym_10858 g (n + 1) ∧ aux_sym_358 (aux_sym_178 p) = p.1 := by
  obtain ⟨v, -, e, s⟩ := aux_eq_lem_7194 aux_sym_2324 h
  rw [e]; exact ⟨H.aux_sym_208 h.1 _ s, H.aux_eq_lem_6941 h.1 _ s⟩
theorem aux_eq_lem_13158 (H : AuxNs165) (aux_sym_8407 : aux_sym_10729) (aux_sym_2324 : matrixSubgroupComplexDef_3) {p : complexDef_126 g n} (h : p ∈ aux_decl g n) (x : aux_sym_6119 g M) (j : Fin n) :
    co M (aux_sym_178 p) (aux_sym_5577 j, x) = aux_sym_9136 M p.1 x * p.2.2 j := by
  obtain ⟨v, -, e, s⟩ := aux_eq_lem_7194 aux_sym_2324 h
  have t0 := H.aux_sym_208 h.1 (0 : aux_sym_8656 g (n + 1) ℝ) isSymm_zero
  have aux_sym_1305 := (aux_sym_2649 (M := M) aux_sym_8407 t0 (none, x)).symm.trans (aux_eq_lem_8891 aux_sym_8407 t0 x)
  rw [aux_eq_lem_10680, mul_one, H.aux_eq_lem_12786 h.1 _ isSymm_zero, H.aux_eq_lem_6941 h.1 _ isSymm_zero, Matrix.zero_mulVec] at aux_sym_1305
  have z : aux_sym_3836 n v *ᵥ Pi.single j.succ 1 = 0 := by funext i; simp [aux_sym_3836]
  have w : (aux_sym_6360 p.2.2 + aux_decl_318 p.1 v • single 0 0 1 : aux_sym_3628 (n + 1)) j.succ j.succ = log (p.2.2 j) / (Real.pi * I) := by
    simp [aux_sym_6360, (Fin.succ_ne_zero j).symm]
  rw [e, aux_sym_2649 aux_sym_8407 (H.aux_sym_208 h.1 _ s), H.aux_eq_lem_6941 h.1 _ s, H.aux_eq_lem_12786 h.1 _ s, H.aux_eq_lem_5798 h.1 _ s, aux_eq_lem_12507, z, aux_eq_lem_769, w, aux_sym_1305]
  congr 1
  rw [ex]
  refine Eq.trans (congrArg exp ?_) (exp_log (h.2 j))
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
theorem eq_of_complex_lem_831 (H : AuxNs165) (aux_sym_2324 : matrixSubgroupComplexDef_3) (f : aux_sym_3628 g → (Fin g → ℂ) → ℂ) {p : complexDef_126 g n} (h : p ∈ aux_decl g n) :
    aux_sym_8806 m f (aux_sym_178 p) = f p.1 p.2.1 := by
  obtain ⟨v, a, e, s⟩ := aux_eq_lem_7194 aux_sym_2324 h
  have w : (aux_sym_6360 p.2.2 + aux_decl_318 p.1 v • single 0 0 1 : aux_sym_3628 (n + 1)) 0 0 = aux_decl_318 p.1 v := by simp [aux_sym_6360]
  rw [e, eq_of_complex_lem_1054 H f h.1 _ s, w, a]
  change aux_sym_10603 m f p.1 v * _ = _
  rw [aux_sym_10603, mul_assoc, ← aux_eq_lem_4171, neg_add_cancel]; simp [aux_sym_2758]
theorem complex_eq_lem_364 {S : aux_sym_3628 (n + 1)} (h : S ∈ aux_sym_9204 ℂ (aux_sym_1326 n)) : ∃ t : ℂ, S = t • single 0 0 1 := by
  refine (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := Submodule.span ℂ {single 0 0 1})).2 ?_ h)).imp
    fun _ => Eq.symm
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hA
  refine Submodule.mem_span_singleton.2 ⟨q, Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem eq_zero_of_subgroup_complex_lem_3 (H : AuxNs165) (st : mvpolySubgroupComplexDef_13) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_8407 : aux_sym_10729) (aux_sym_10622 : complexDef_390) (aux_sym_10135 : auxDef_9635) (aux_sym_2324 : matrixSubgroupComplexDef_3) (G : aux_sym_8606 g M c 𝒯)
    (aux_sym_9404 : DetComplexDerivStruct g (n + 1) M 𝒯) (D : AuxNs462 g (n + 1) M (aux_sym_1326 n)) {Γ : Subgroup (aux_sym_5458 g)} {N : ℕ} (aux_sym_3759 : 0 < N)
    (hN : ∀ γ : aux_sym_5458 g, AuxNs1940 N γ.1 1 → γ ∈ Γ) (aux_sym_3308 : N ∣ M) {Φ : complexDef_126 g n → ℂ} (h : Φ ∈ subgroupComplexFinsetDef Γ n) :
    F.aux_sym_223 (aux_decl g n) (F.aux_sym_4243 fun p => D.θ (aux_sym_178 p)) {p ∈ aux_decl g n | Φ p = 0} := by
  obtain ⟨k, m, s, f, hf, rfl⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, ∀ α ∈ s, ∀ j, α j ≤ A := ⟨∑ α ∈ s, ∑ j, α j, fun α a j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun α : Fin n → ℕ => ∑ j, α j) (fun _ _ => Nat.zero_le _) a)⟩
  obtain ⟨e, e0, aux_sym_6602⟩ := wt H st G.aux_sym_5190 (θ := co (r := n + 1) M) fun T t x => aux_eq_lem_8891 aux_sym_8407 t x
  refine aux_lem_6636 (fun _ h => h.1) fun p hp aux_sym_10535 => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 G.aux_sym_5190).2.2.2.1 p.1 hp.1)
  obtain ⟨Ψ, h_step_21521, w⟩ : ∃ Ψ : aux_sym_3628 (g + (n + 1)) → ℂ, (∀ T, Ψ T = ∑ α ∈ s, aux_sym_8806 m (f α) T *
      ∏ j, co M T (aux_sym_5577 j, x) ^ α j * co M T (none, x) ^ (A - α j)) ∧ Ψ ∈ aux_sym_10315 g M (2 * k + n * A) Set.univ := by
    refine ⟨∑ α ∈ s, aux_sym_8806 m (f α) * ∏ j, (fun T => co M T (aux_sym_5577 j, x)) ^ α j * (fun T => co M T (none, x)) ^ (A - α j),
      fun T => by simp, Submodule.sum_mem _ fun α a => ?_⟩
    have := (of_subgroup_lem_28 H G (of_subgroup_lem_7 H aux_sym_3759 hN) (of_subgroup_complex_lem_19 H aux_sym_2324 (hf α a))).mul (aux_sym_4396.aux_decl_100 Finset.univ fun j =>
      ((aux_lem_5727 H aux_sym_8407 G aux_sym_9404 (aux_sym_5577 j, x)).pow (α j)).mul ((aux_lem_5727 H aux_sym_8407 G aux_sym_9404 (none, x)).pow (A - α j)))
    rw [show ∑ j, (α j * 1 + (A - α j) * 1) = n * A by simp [hA α a]] at this
    exact this.aux_sym_179 trivial
  have sc : ∀ (t : ℂ) (α : Fin n → ℕ), α ∈ s → ∀ (y : Fin n → ℂ) (u : ℂ),
      ∏ j, (t * y j) ^ α j * (t * u) ^ (A - α j) = t ^ (n * A) * ∏ j, y j ^ α j * u ^ (A - α j) := fun t α a y u => by
    rw [mul_comm n, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (hA α a j)]
  have c1 := eq_zero_of_complex_lem_152 aux_sym_8407 aux_sym_10622 G aux_sym_9404 (aux_mem_lem_1417 aux_lem_17794 (d := 0) w e) fun T t T' t' u hu => by
    obtain ⟨y, hy⟩ := (aux_sym_9404.off T' t').2 none
    obtain ⟨δ, a, rfl⟩ := aux_sym_9404.sep T t T' t' ⟨u, fun z => hy (by rw [hu, z, zero_smul]; rfl), hu⟩
    have aux_sym_5336 : Ψ (aux_sym_47 δ.1 T) = (den δ.1 T).det ^ k * u ^ (n * A) * Ψ T := by
      rw [h_step_21521, h_step_21521, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α b => ?_
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      rw [sc u α b, (of_subgroup_complex_lem_19 H aux_sym_2324 (hf α b)).inv δ (le_of_subgroup_lem_4 H aux_sym_9404 hN aux_sym_3308 a) T t]; ring
    rw [Pi.pow_apply, Pi.pow_apply, aux_sym_5336, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
      ← aux_sym_6602 δ ((aux_sym_9404.mem δ).1 a).1 ((aux_sym_9404.mem δ).1 a).2 T t u hu]
    ring
  have q := ((aux_sym_10135 g _ M c 𝒯 G _ D).2.1 ⊤).2.1 {T ∈ aux_sym_10858 g (n + 1) | (Ψ ^ e) T = 0}
  rw [Subfield.coe_top] at q
  have c2 := aux_decl_44 (σ := aux_sym_178) (fun p h => (aux_lem_31915 H aux_sym_2324 h).1) (q.2 ⟨c1, fun T t => by
    rw [(((aux_sym_8362 g _).2.2 T t.1).2.2.2.2.2 _ D.symm).2.2.2]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨u, rfl⟩ := complex_eq_lem_364 hS
    have aux_sym_5336 : Ψ (T + aux_sym_161 g (u • single 0 0 1)) =
        aux_sym_6144 (r := n + 1) ((m : ℚ) • single 0 0 1) (u • single 0 0 1) * Ψ T := by
      have a : ∀ j, co M (T + aux_sym_161 g (u • single 0 0 1)) (aux_sym_5577 j, x) = co M T (aux_sym_5577 j, x) := fun j => by
        rw [(aux_lem_5727 H aux_sym_8407 G aux_sym_9404 (aux_sym_5577 j, x)).idx T t.1 _ (of_complex_lem_280 u), aux_eq_lem_769]
        simp [ex, (Fin.succ_ne_zero j).symm]
      have b : co M (T + aux_sym_161 g (u • single 0 0 1)) (none, x) = co M T (none, x) := by
        rw [(aux_lem_5727 H aux_sym_8407 G aux_sym_9404 (none, x)).idx T t.1 _ (of_complex_lem_280 u), aux_eq_lem_10680, one_mul]
      rw [h_step_21521, h_step_21521, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α y => ?_
      simp only [a, b]
      rw [(of_subgroup_complex_lem_19 H aux_sym_2324 (hf α y)).index T t.1 _ (of_complex_lem_280 u), mul_assoc]; rfl
    refine ⟨(H.aux_sym_3150 t.1 (of_complex_lem_280 u)).1, ?_⟩
    rw [Pi.pow_apply, aux_sym_5336, mul_pow]
    exact mul_eq_zero_of_right _ t.2⟩)
  have ev : ∀ p ∈ aux_decl g n, Ψ (aux_sym_178 p) = aux_sym_9136 M p.1 x ^ (n * A) * ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j :=
    fun p h => by
      rw [h_step_21521, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α a => ?_
      have := sc (aux_sym_9136 M p.1 x) α a p.2.2 1
      simp only [mul_one, one_pow] at this
      simp only [aux_eq_lem_13158 H aux_sym_8407 aux_sym_2324 h, aux_eq_lem_8891 aux_sym_8407 (aux_lem_31915 H aux_sym_2324 h).1, (aux_lem_31915 H aux_sym_2324 h).2]
      rw [this, eq_of_complex_lem_831 H aux_sym_2324 _ h]; ring
  obtain ⟨φ, a, b, d⟩ := ne_zero_of_complex_lem_74 c2 hp fun z => aux_sym_10535 ⟨hp, by
    have := z.2.2
    rw [Pi.pow_apply, ev p hp] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff e0.ne' |>.1 this)).resolve_left (pow_ne_zero _ hx)⟩
  refine ⟨φ, a, fun t ht => b t ⟨ht.1, (aux_lem_31915 H aux_sym_2324 ht.1).1, ?_⟩, d⟩
  have z : ∑ α ∈ s, f α t.1 t.2.1 * ∏ j, t.2.2 j ^ α j = 0 := ht.2
  rw [Pi.pow_apply, ev t ht.1, z, mul_zero, zero_pow e0.ne']

end aux_sym_2832.aux_sym_220
