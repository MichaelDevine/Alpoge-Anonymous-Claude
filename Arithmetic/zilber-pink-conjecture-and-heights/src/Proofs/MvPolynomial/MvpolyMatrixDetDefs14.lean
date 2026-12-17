import Proofs.MvPolynomial.MvpolyMatrixRingHomIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure AuxNs165 : Prop where
  aux_sym_1247 : AuxNs459
  a2 : aux_sym_10
  m1 : auxDef_11792
  aux_sym_1112 : auxDef_12460
  aux_sym_9946 : auxDef_13014
  aux_sym_3185 : auxDef_11251

theorem aux_sym_4863 {G : ℕ} (γ : AuxNs196 G ℤ) (T : aux_sym_3628 G) : aux_sym_47 γ T = complexDef_601 (aux_sym_345 γ) T := by
  have : (aux_sym_345 γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by ext i j; simp [aux_sym_345]
  rw [complexDef_601, this]; rfl
theorem aux_eq_lem_14072 {R : Type} [Field R] (γ : AuxNs196 g R) (b : aux_sym_8656 g r R) (c : AuxNs4330 r R) (i : aux_sym_6975 g) (j : Fin r) :
    aux_sym_175 γ b c (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j))) = b i j := by simp [aux_sym_175, aux_sym_7739]
theorem aux_eq_lem_13202 {R : Type} [Field R] (γ : AuxNs196 g R) (b : aux_sym_8656 g r R) (c : AuxNs4330 r R) (i j : Fin r) :
    aux_sym_175 γ b c (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j))) = (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) i j := by
  simp [aux_sym_175, aux_sym_7739]
theorem AuxNs3229.mul {γ δ : aux_sym_5458 (g + r)} (a : AuxNs3229 γ) (b : AuxNs3229 δ) : AuxNs3229 (γ * δ) := fun j => by
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, ← Matrix.mulVec_mulVec, b j, a j]
theorem AuxNs3229.aux_decl_130 {γ : aux_sym_5458 (g + r)} (a : AuxNs3229 γ) : AuxNs3229 γ⁻¹ := fun j => by
  conv_lhs => rw [← a j, Matrix.mulVec_mulVec, aux_sym_918.aux_eq_lem_1484, Matrix.one_mulVec]
theorem AuxNs3229.aux_sym_62 : AuxNs3229 (1 : aux_sym_5458 (g + r)) := fun _ => Matrix.one_mulVec _
def aux_sym_6010 {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map Int.cast
structure AuxNs998 (γ : aux_sym_5458 (g + r)) (γ₀ : aux_sym_5458 g) (b : aux_sym_8656 g r ℤ) (c : AuxNs4330 r ℚ) : Prop where
  aux_sym_5410 : AuxNs3229 γ
  aux_sym_4960 : c.IsSymm
  eq : aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) (aux_sym_6010 b) c
def aux_sym_76 (γ₀ : AuxNs196 g ℚ) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) (v : aux_sym_8656 g r ℝ) : AuxNs4330 r ℝ := aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ₀ * v)
theorem aux_lem_20493 {S : AuxNs4330 r ℝ} (h : S.IsSymm) : (aux_sym_267 S).IsSymm := h.map _
theorem eq_zero_of_matrix_lem_11 {m n : Type} (S : Matrix m n ℝ) : (aux_sym_267 S).map im = 0 := by ext i j; simp [aux_sym_267]
theorem AuxNs998.hb {γ : aux_sym_5458 (g + r)} {γ₀ b c} (d : AuxNs998 γ γ₀ b c) (i j) :
    b i j = γ.1 (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j))) :=
  Int.cast_injective (α := ℚ) ((aux_eq_lem_14072 _ (aux_sym_6010 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm)
theorem AuxNs998.aux_decl_427 {γ : aux_sym_5458 (g + r)} {γ₀ b c} (d : AuxNs998 γ γ₀ b c) (i j) :
    (c - (2 : ℚ)⁻¹ • ((aux_sym_6010 b)ᵀ * J (Fin g) ℚ * aux_sym_6010 b)) i j = γ.1 (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j))) :=
  (aux_eq_lem_13202 _ (aux_sym_6010 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm

namespace AuxNs165
variable (H : AuxNs165)
include H
theorem aux_lem_28118 (γ : aux_sym_5458 g) : aux_sym_345 γ.1 ∈ symplecticGroup (Fin g) ℚ := ((H.aux_sym_1247 g).2.1 γ).1
theorem aux_eq_lem_10275 {γ : aux_sym_5458 (g + r)} {γ₀ b c} (d : AuxNs998 γ γ₀ b c) : aux_sym_8626 γ.1 = γ₀.1 :=
  aux_sym_918.aux_sym_5009 ((congrArg aux_sym_8626 d.eq).trans (((H.aux_sym_1112 g r).1 ℚ).2.2 _ (H.aux_lem_28118 γ₀) _ _).1)
theorem aux_decl_456 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) : ∃ γ₀ b c, AuxNs998 γ γ₀ b c := by
  obtain ⟨aux_sym_9366, γ₀, b, c, -, e⟩ := (H.aux_sym_1112 g r).2.2.1 γ h
  obtain ⟨γ', -, b', c', aux_sym_4960, e'⟩ := (((H.aux_sym_1112 g r).1 ℚ).1 _).1 aux_sym_9366
  have k := e.symm.trans e'
  have aux_sym_8738 : b.map (Int.cast : ℤ → ℚ) = b' := by
    ext i j; exact (aux_eq_lem_14072 _ _ _ i j).symm.trans ((congrFun (congrFun k _) _).trans (aux_eq_lem_14072 _ _ _ i j))
  have aux_sym_4538 : (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c' := sub_left_injective (b := (2 : ℚ)⁻¹ • (b'ᵀ * J (Fin g) ℚ * b')) (by
    ext i j; simp only []; rw [← aux_eq_lem_13202 γ' b' c', ← k, aux_eq_lem_13202, aux_sym_8738])
  exact ⟨γ₀, b, c', h, aux_sym_4960, aux_sym_4538 ▸ e⟩
theorem aux_sym_8502 (γ₀ : aux_sym_5458 g) (b : aux_sym_8656 g r ℤ) {c : AuxNs4330 r ℚ} (aux_sym_4960 : c.IsSymm)
    (h : ∀ i j, ∃ n : ℤ, (c - (2 : ℚ)⁻¹ • ((aux_sym_6010 b)ᵀ * J (Fin g) ℚ * aux_sym_6010 b)) i j = n) : ∃ γ, AuxNs998 γ γ₀ b c := by
  obtain ⟨γ, p, c', e, aux_sym_2926⟩ := (H.aux_sym_1112 g r).2.2.2 γ₀ b (-aux_sym_4062 c) (Matrix.IsSymm.neg (aux_sym_4960.map _))
  refine ⟨γ, p, aux_sym_4960, e.trans (congrArg _ (Matrix.ext fun i j => ?_))⟩
  obtain ⟨n, hn⟩ := h i j
  have a : (c' - (2 : ℚ)⁻¹ • ((aux_sym_6010 b)ᵀ * J (Fin g) ℚ * aux_sym_6010 b)) i j = ((γ.1 _ _ : ℤ) : ℚ) :=
    (aux_eq_lem_13202 _ (aux_sym_6010 b) c' i j).symm.trans (congrFun (congrFun e _) _).symm
  generalize γ.1 _ _ = n' at a
  rw [Matrix.sub_apply] at a hn
  have e1 : c' i j = c i j + ((n' - n : ℤ) : ℚ) := by push_cast; linarith
  have := aux_sym_2926 i j
  simp only [aux_sym_4062, Matrix.neg_apply, Matrix.map_apply, e1, Rat.cast_add, neg_add_cancel_left, Rat.cast_intCast] at this
  have z : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := this.trans_lt (by norm_num)
    exact_mod_cast this)
  rw [e1, z, Int.cast_zero, add_zero]
theorem aux_lem_8711 (γ₀ : AuxNs196 g ℚ) (b : aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ} (aux_sym_4960 : c.IsSymm) (v : aux_sym_8656 g r ℝ) : (aux_sym_76 γ₀ b c v).IsSymm :=
  Matrix.IsSymm.add (aux_sym_4960.map _) ((((H.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1).smul _)
theorem rep {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : ∃ τ ∈ aux_sym_5808 g, ∃ (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r), s.IsSymm ∧ T = aux_sym_283 τ v s :=
  ⟨_, h.2, _, _, ((H.aux_sym_9946 g r).1 T h).2.1, ((H.aux_sym_9946 g r).1 T h).1.symm⟩
section
variable {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_8656 g r ℝ) {s : aux_sym_3628 r} (hs : s.IsSymm)
include hτ hs
theorem aux_sym_208 : aux_sym_283 τ v s ∈ aux_sym_10858 g r := ((H.aux_sym_9946 g r).2.1 τ hτ v s hs).1
theorem aux_eq_lem_6941 : aux_sym_358 (aux_sym_283 τ v s) = τ := ((H.aux_sym_9946 g r).2.1 τ hτ v s hs).2.1
theorem aux_eq_lem_12786 : aux_sym_4028 (aux_sym_283 τ v s) = v := ((H.aux_sym_9946 g r).2.1 τ hτ v s hs).2.2.1
theorem aux_eq_lem_5798 : aux_sym_9323 (aux_sym_283 τ v s) = s := ((H.aux_sym_9946 g r).2.1 τ hτ v s hs).2.2.2.1
theorem aux_eq_lem_15556 (S : aux_sym_3628 r) : aux_sym_283 τ v (s + S) = aux_sym_283 τ v s + aux_sym_161 g S := by
  rw [((H.aux_sym_9946 g r).1 _ (H.aux_sym_208 hτ v hs)).2.2.2 S, H.aux_eq_lem_6941 hτ v hs, H.aux_eq_lem_12786 hτ v hs, H.aux_eq_lem_5798 hτ v hs]
theorem aux_lem_22877 {γ : aux_sym_5458 (g + r)} {γ₀ b c} (d : AuxNs998 γ γ₀ b c) : aux_sym_47 γ.1 (aux_sym_283 τ v s) =
    aux_sym_283 (aux_sym_47 γ₀.1 τ) (toR (aux_sym_345 γ₀.1) * v + aux_sym_4062 (aux_sym_6010 b)) (s + aux_sym_267 (aux_sym_76 (aux_sym_345 γ₀.1) (aux_sym_6010 b) c v)) := by
  rw [aux_sym_4863, aux_sym_4863, d.eq]; exact ((H.aux_sym_9946 g r).2.1 τ hτ v s hs).2.2.2.2 _ (H.aux_lem_28118 γ₀) _ _ d.aux_sym_4960
end
variable {γ δ : aux_sym_5458 (g + r)} {T : aux_sym_3628 (g + r)}
theorem aux_sym_7798 (h : AuxNs3229 γ) (hT : T ∈ aux_sym_10858 g r) : aux_sym_47 γ.1 T ∈ aux_sym_10858 g r := by
  rw [aux_sym_4863]; exact ((H.aux_sym_3185 g r T hT).2.2.2 _ ((H.aux_sym_1112 g r).2.2.1 γ h).1).1
theorem aux_lem_31527 (h : AuxNs3229 γ) (h' : AuxNs3229 δ) (hT : T ∈ aux_sym_10858 g r) : aux_sym_47 (δ * γ).1 T = aux_sym_47 δ.1 (aux_sym_47 γ.1 T) := by
  simp only [aux_sym_4863]
  rw [show aux_sym_345 (δ * γ).1 = aux_sym_345 δ.1 * aux_sym_345 γ.1 from aux_sym_918.aux_sym_2869 _ _]
  exact ((H.aux_sym_3185 g r T hT).2.2.2 _ ((H.aux_sym_1112 g r).2.2.1 γ h).1).2.2 _ ((H.aux_sym_1112 g r).2.2.1 δ h').1
theorem aux_eq_lem_10667 {γ₀ b c} (d : AuxNs998 γ γ₀ b c) (hT : T ∈ aux_sym_10858 g r) : aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_358 T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.aux_lem_22877 hτ v hs d, H.aux_eq_lem_6941 hτ v hs,
    H.aux_eq_lem_6941 (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ) _ (hs.add (aux_lem_20493 (H.aux_lem_8711 _ _ d.aux_sym_4960 v)))]
theorem aux_lem_137 {γ₀ b c} (d : AuxNs998 γ γ₀ b c) (T : aux_sym_3628 (g + r)) : (den γ.1 T).det = (den γ₀.1 (aux_sym_358 T)).det := by
  rw [(H.aux_sym_9946 g r).2.2.1 γ d.aux_sym_5410, H.aux_eq_lem_10275 d]
theorem aux_sym_8781 (h : AuxNs3229 γ) (hT : T ∈ aux_sym_10858 g r) : (den γ.1 T).det ≠ 0 := by
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 h
  rw [H.aux_lem_137 d]; exact (((H.aux_sym_1247 g).2.1 γ₀).2 _ hT.2).1
theorem aux_eq_lem_6043 (h : AuxNs3229 γ) (h' : AuxNs3229 δ) : aux_sym_8626 (δ * γ).1 = aux_sym_8626 δ.1 * aux_sym_8626 γ.1 := by
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 h
  obtain ⟨δ₀, b', c', d'⟩ := H.aux_decl_456 h'
  refine aux_sym_918.aux_sym_5009 ?_
  change aux_sym_8626 (aux_sym_345 (δ.1 * γ.1)) = _
  rw [H.aux_eq_lem_10275 d, H.aux_eq_lem_10275 d', aux_sym_918.aux_sym_2869, aux_sym_918.aux_sym_2869, d.eq, d'.eq, (((H.aux_sym_1112 g r).1 ℚ).2.2 _ (H.aux_lem_28118 δ₀) _ _).2.1]
  exact (((H.aux_sym_1112 g r).1 ℚ).2.2 _ (mul_mem (H.aux_lem_28118 δ₀) (H.aux_lem_28118 γ₀)) _ _).1
theorem det_eq_lem (h : AuxNs3229 γ) (h' : AuxNs3229 δ) (hT : T ∈ aux_sym_10858 g r) :
    (den (δ * γ).1 T).det = (den δ.1 (aux_sym_47 γ.1 T)).det * (den γ.1 T).det := by
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 h
  obtain ⟨δ₀, b', c', d'⟩ := H.aux_decl_456 h'
  rw [(H.aux_sym_9946 g r).2.2.1 _ (AuxNs3229.mul h' h), H.aux_eq_lem_6043 h h', H.aux_eq_lem_10275 d, H.aux_eq_lem_10275 d', H.aux_lem_137 d, H.aux_lem_137 d',
    H.aux_eq_lem_10667 d hT, ← Matrix.det_mul]
  exact congrArg _ ((((H.aux_sym_1247 g).2.1 γ₀).2 _ hT.2).2 δ₀)
theorem det_norm_eq_of_finset_lem_2 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (l : AuxNs5727 g M 𝒯) (h : AuxNs3229 γ) (hT : T ∈ aux_sym_10858 g r) (k : ℕ) :
    ‖aux_sym_9136 M (aux_sym_358 (aux_sym_47 γ.1 T))‖ ^ (2 * k) = ‖(den γ.1 T).det‖ ^ k * ‖aux_sym_9136 M (aux_sym_358 T)‖ ^ (2 * k) := by
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 h
  rw [H.aux_eq_lem_10667 d hT, H.aux_lem_137 d, pow_mul, pow_mul, (H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ₀ (aux_sym_358 T) hT.2, mul_pow]
theorem aux_lem_16850 (h : AuxNs3229 γ) (hT : T ∈ aux_sym_10858 g r) : (aux_sym_9323 (aux_sym_47 γ.1 T)).map im = (aux_sym_9323 T).map im := by
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 h
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.aux_lem_22877 hτ v hs d, H.aux_eq_lem_5798 hτ v hs,
    H.aux_eq_lem_5798 (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ) _ (hs.add (aux_lem_20493 (H.aux_lem_8711 _ _ d.aux_sym_4960 v)))]
  ext i j; simp [aux_sym_267]
theorem aux_sym_3150 (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) : T + aux_sym_161 g S ∈ aux_sym_10858 g r ∧
    aux_sym_358 (T + aux_sym_161 g S) = aux_sym_358 T ∧ aux_sym_9323 (T + aux_sym_161 g S) = aux_sym_9323 T + S ∧
    ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → aux_sym_47 γ.1 (T + aux_sym_161 g S) = aux_sym_47 γ.1 T + aux_sym_161 g S ∧
      (den γ.1 (T + aux_sym_161 g S)).det = (den γ.1 T).det := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.aux_eq_lem_15556 hτ v hs]
  have e : aux_sym_358 (aux_sym_283 τ v (s + S)) = aux_sym_358 (aux_sym_283 τ v s) := by rw [H.aux_eq_lem_6941 hτ v hs, H.aux_eq_lem_6941 hτ v (hs.add hS)]
  refine ⟨H.aux_sym_208 hτ v (hs.add hS), e, by rw [H.aux_eq_lem_5798 hτ v hs, H.aux_eq_lem_5798 hτ v (hs.add hS)], fun γ h => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 h
  rw [H.aux_lem_137 d, H.aux_lem_137 d, e, H.aux_lem_22877 hτ v hs d, H.aux_lem_22877 hτ v (hs.add hS) d, add_right_comm,
    H.aux_eq_lem_15556 (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ) _ (hs.add (aux_lem_20493 (H.aux_lem_8711 _ _ d.aux_sym_4960 v)))]
  exact ⟨rfl, rfl⟩
end AuxNs165

theorem aux_lem_184 (N : ℕ) (hN : 0 < N) (P : aux_sym_5458 (g + r) → Prop) : ∃ G : Set (aux_sym_5458 (g + r)), G.Finite ∧
    ∀ γ, P γ → ∃ γ' ∈ G, P γ' ∧ AuxNs1940 N (γ'⁻¹ * γ).1 1 ∧ AuxNs1940 N (γ * γ'⁻¹).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have : ∀ x : AuxNs196 (g + r) (ZMod N), ∃ γ' : aux_sym_5458 (g + r), ∀ γ, P γ → aux_sym_918.aux_sym_3555 N γ.1 = x → P γ' ∧ aux_sym_918.aux_sym_3555 N γ'.1 = x := fun x => by
    by_cases h : ∃ γ, P γ ∧ aux_sym_918.aux_sym_3555 N γ.1 = x
    · exact h.imp fun _ a _ _ _ => a
    · exact ⟨1, fun γ a b => absurd ⟨γ, a, b⟩ h⟩
  choose f hf using this
  refine ⟨_, Set.finite_range f, fun γ h => ⟨_, ⟨_, rfl⟩, (hf _ γ h rfl).1, ?_, ?_⟩⟩
  · have := aux_sym_918.aux_sym_10034 (aux_sym_918.aux_sym_7878 N (f (aux_sym_918.aux_sym_3555 N γ.1))⁻¹.1) (aux_sym_918.aux_sym_4059.2 (hf _ γ h rfl).2.symm)
    rwa [aux_sym_918.aux_eq_lem_1484] at this
  · have := aux_sym_918.aux_sym_10034 (aux_sym_918.aux_sym_4059.2 (hf _ γ h rfl).2.symm) (aux_sym_918.aux_sym_7878 N (f (aux_sym_918.aux_sym_3555 N γ.1))⁻¹.1)
    rwa [aux_sym_918.aux_eq_lem_14113] at this

section
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {s : Set E}
theorem det_complex_of_matrix_lem_6 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s) :
    DifferentiableOn ℂ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  have p : ∀ (σ : n → n) (u : Finset n), DifferentiableOn ℂ (fun x => ∏ i ∈ u, A x (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp only [Finset.prod_insert ha]; exact (h _ _).mul ih
  exact DifferentiableOn.fun_sum fun σ _ => (p σ _).const_mul _
theorem complex_deriv_of_matrix_lem_5 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) : DifferentiableOn ℂ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_complex_of_matrix_lem_6 h).inv h0).mul (det_complex_of_matrix_lem_6 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [differentiableOn_const _, h a b]
end
theorem matrix_complex_lem_9 {G : ℕ} (P Q : aux_sym_3628 G) (s : Set (Fin G → Fin G → ℂ)) (i j : Fin G) :
    DifferentiableOn ℂ (fun T : Fin G → Fin G → ℂ => (P * Matrix.of T + Q) i j) s := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem matrix_complex_of_det_lem_3 {G : ℕ} (γ : AuxNs196 G ℤ) {s : Set (Fin G → Fin G → ℂ)} (h : ∀ T ∈ s, (den γ (Matrix.of T)).det ≠ 0) :
    DifferentiableOn ℂ (fun (T : Fin G → Fin G → ℂ) i j => aux_sym_47 γ (Matrix.of T) i j) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  simp only [aux_sym_47, Matrix.mul_apply (N := (den γ _)⁻¹)]
  exact DifferentiableOn.fun_sum fun k _ => (matrix_complex_lem_9 _ _ s i k).mul (complex_deriv_of_matrix_lem_5 (matrix_complex_lem_9 _ _ s) h k j)

end aux_sym_2832.aux_sym_220
