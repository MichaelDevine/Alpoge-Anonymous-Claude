import Proofs.Convex.ConvexMatrixDet2
import Proofs.Matrix.MatrixLinearMapLocalizationEq

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31.aux_sym_6599
open Matrix aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxNs2056
open aux_sym_9078 (AuxNs196 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_345 toR)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_175 aux_sym_7739 aux_sym_7858 aux_sym_8656 AuxNs4330 auxDef_2505 auxDef_11792 auxDef_12460 auxDef_11251 low AuxNs3229 aux_sym_237 aux_sym_8626 aux_sym_10858 toC)
variable {g r : ℕ} {c c' t : ℚ} {a a' : AuxNs196 g ℚ} {v v' u b : aux_sym_8656 g r ℚ} {S S' : AuxNs4330 r ℚ}

theorem aux_lem_7641 (j : Fin r) (h : ∀ u : aux_sym_8656 g r ℚ, a * u = a' * u) : a = a' := by
  ext i k
  simpa using congrFun₂ (h (single k j 1)) i j
theorem aux_sym_115 (h : ∀ q : aux_sym_8656 g r ℚ, (vᵀ * J (Fin g) ℚ * q).trace = (v'ᵀ * J (Fin g) ℚ * q).trace) : v = v' := by
  have := congrArg (· * J (Fin g) ℚ) (ext_iff_trace_mul_right.2 h)
  simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj, transpose_inj] using this
theorem aux_decl_19 (h : S.IsSymm) (p q : aux_sym_8656 g r ℚ) : (S * aux_sym_6869 p q).trace = -2 * ((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
  have e : (S * (qᵀ * J (Fin g) ℚ * p)).trace = -((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
    rw [trace_mul_comm, ← trace_transpose, Matrix.mul_assoc, transpose_mul, transpose_mul qᵀ, J_transpose, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [aux_sym_6869, Matrix.mul_sub, trace_sub, e, transpose_mul, h.eq]
  simp only [Matrix.mul_assoc]
  ring
theorem aux_sym_378 (j : Fin r) (α : aux_sym_8656 g r ℚ →ₗ[ℚ] aux_sym_8656 g r ℚ) (h : ∀ m : AuxNs4330 r ℚ, m.IsSymm → ∀ p, α (p * m) = α p * m) (p : aux_sym_8656 g r ℚ) :
    α p = (of fun i k => α (single k j 1) i j : AuxNs196 g ℚ) * p := by
  have s : ∀ (k : Fin r) (p : aux_sym_8656 g r ℚ), α (p * (single j k 1 : AuxNs4330 r ℚ)) = α p * (single j k 1 : AuxNs4330 r ℚ) := fun k p => by
    by_cases e : j = k
    · exact h _ (by simp [IsSymm, e]) p
    · have : (single j k 1 : AuxNs4330 r ℚ) = single j j 1 * (single j k 1 + single k j 1) := by simp [mul_add, e]
      rw [this, ← Matrix.mul_assoc, h _ (by simp [IsSymm, add_comm]), h _ (by simp [IsSymm]),   Matrix.mul_assoc]
  induction p using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => rw [map_add, a, b, Matrix.mul_add]
  | h_std_basis i k x =>
    have : (single i k x : aux_sym_8656 g r ℚ) = x • ((single i j 1 : aux_sym_8656 g r ℚ) * (single j k 1 : AuxNs4330 r ℚ)) := by simp
    conv_lhs => rw [this, map_smul, s]
    ext a b
    by_cases e : b = k <;> simp [e, mul_comm]
def aux_sym_2167 : AuxNs196 (g + r) ℚ →ₗ[ℚ] aux_sym_8656 g r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => aux_sym_7858 g r (.inl i)) fun j => aux_sym_7858 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pS : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs4330 r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => aux_sym_7858 g r (.inr (.inl i))) fun j => aux_sym_7858 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem aux_eq_lem_13071 : aux_sym_2167 (aux_sym_241 c a v S) = v := by ext; change aux_sym_241 c a v S _ _ = _; simp [aux_sym_241, aux_sym_7739]
theorem aux_eq_lem_11589 : pS (aux_sym_241 c a v S) = S := by ext; change aux_sym_241 c a v S _ _ = _; simp [aux_sym_241, aux_sym_7739]
theorem aux_lem_25542 : aux_sym_6869 v 0 = 0 := by simp [aux_sym_6869]
theorem aux_decl_149 : aux_sym_2941 (0 : AuxNs196 g ℚ) := by simp [aux_sym_2941]
structure aux_sym_10576 (φ : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ) : Prop where
  par : ∀ A, auxDef_2505 A → auxDef_2505 (φ A)
  aux_sym_1028 : ∀ A B, auxDef_2505 A → auxDef_2505 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A
  aux_sym_625 : ∀ B, auxDef_2505 B → ∃ A, auxDef_2505 A ∧ φ A = B
  fix : ∀ S : AuxNs4330 r ℚ, S.IsSymm → φ (aux_sym_241 0 0 0 S) = aux_sym_241 0 0 0 S
section
variable (M : auxDef_11792)
include M
theorem inj : aux_sym_241 c a v S = aux_sym_241 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1
theorem aux_sym_4960 (v v' : aux_sym_8656 g r ℚ) : (aux_sym_6869 v v').IsSymm := ((M g r).1 ℚ 0 0 0 0 0 v v' 0 0).2.2.2.1
theorem aux_sym_1028 (p : aux_sym_2941 a) (p' : aux_sym_2941 a') : aux_sym_241 c a v S * aux_sym_241 c' a' v' S' - aux_sym_241 c' a' v' S' * aux_sym_241 c a v S =
    aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S') :=
  ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p'
theorem aux_sym_8407 (p : aux_sym_2941 a) : aux_sym_241 t a v S * aux_sym_241 0 0 u S' - aux_sym_241 0 0 u S' * aux_sym_241 t a v S = aux_sym_241 0 0 (a * u - t • u) (aux_sym_6869 v u - (2 * t) • S') := by
  rw [aux_sym_1028 M p aux_decl_149]; simp
theorem aux_sym_6691 (p : aux_sym_2941 a) : aux_sym_241 t a v S * aux_sym_241 1 0 b S' - aux_sym_241 1 0 b S' * aux_sym_241 t a v S =
    aux_sym_241 0 0 (a * b + v - t • b) (aux_sym_6869 v b + (2 : ℚ) • S - (2 * t) • S') := by
  rw [aux_sym_1028 M p aux_decl_149]; simp
theorem add : aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 ℚ c c' 1 a a' v v' S S').1
theorem smul : t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) := by
  have z : aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) (0 : aux_sym_8656 g r ℚ) 0 = 0 := by simpa using ((M g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simpa [z] using ((M g r).1 ℚ 0 c t 0 a 0 v 0 S).1
theorem aux_sym_187 {A : AuxNs196 (g + r) ℚ} : auxDef_2505 A ↔ ∃ c a v S, aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_241 c a v S :=
  ⟨fun ⟨p, c, q⟩ => ⟨-c, ((M g r).2.1 ℚ A (-c)).1 ⟨p, by simpa using q⟩⟩,
    fun ⟨c, q⟩ => let ⟨p, q⟩ := ((M g r).2.1 ℚ A c).2 q; ⟨p, _, q⟩⟩
theorem P (c : ℚ) (v : aux_sym_8656 g r ℚ) (p : aux_sym_2941 a) (q : S.IsSymm) : auxDef_2505 (aux_sym_241 c a v S) := (aux_sym_187 M).2 ⟨c, a, v, S, p, q, rfl⟩
def linearMapDef_93 : aux_sym_8656 g r ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ :=
  ⟨⟨fun v => aux_sym_241 0 0 v 0, fun v w => by rw [add M]; simp⟩, fun t v => by rw [smul M]; simp⟩
variable (j : Fin r) {φ : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} (h : aux_sym_10576 φ)
include j h
theorem E (c : ℚ) (v : aux_sym_8656 g r ℚ) (p : aux_sym_2941 a) (q : S.IsSymm) : ∃ a' v' S', aux_sym_2941 a' ∧ S'.IsSymm ∧ φ (aux_sym_241 c a v S) = aux_sym_241 c a' v' S' := by
  obtain ⟨c', a', v', S', p', q', e⟩ := (aux_sym_187 M).1 (h.par _ (P M c v p q))
  have := h.aux_sym_1028 _ _ (P M c v p q) (P M 0 0 aux_decl_149 isSymm_one)
  rw [e, h.fix _ isSymm_one, aux_sym_8407 M p, aux_sym_8407 M p'] at this
  simp only [Matrix.mul_zero, smul_zero, sub_zero, aux_lem_25542, zero_sub] at this
  rw [h.fix _ (isSymm_one.smul _).neg, inj M] at this
  obtain rfl : c = c' := by simpa using congrFun₂ this.2.2.2 j j
  exact ⟨a', v', S', p', q', e⟩
theorem aux_sym_3759 (v : aux_sym_8656 g r ℚ) : ∃ v' S', φ (aux_sym_241 0 0 v 0) = aux_sym_241 0 0 v' S' := by
  obtain ⟨a, v', S', p, q, e⟩ := E M j h 0 v aux_decl_149 isSymm_zero
  have D : ∀ b (u : aux_sym_8656 g r ℚ), aux_sym_2941 b → (b * a - a * b) * a - a * (b * a - a * b) = 0 ∧
      (b * a - a * b) * v' - a * (b * v' - a * u) = 0 := fun b u pb => by
    obtain ⟨y, aux_sym_10818, aux_sym_5223⟩ := h.aux_sym_625 _ (P M 0 u pb isSymm_zero)
    obtain ⟨t, a₀, v₀, S₀, p₀, q₀, rfl⟩ := (aux_sym_187 M).1 aux_sym_10818
    have aux_sym_5336 := h.aux_sym_1028 _ _ aux_sym_10818 (P M 0 v aux_decl_149 isSymm_zero)
    rw [aux_sym_8407 M p₀, smul_zero, sub_zero] at aux_sym_5336
    have aux_sym_5555 := h.aux_sym_1028 _ _ (P M 0 (a₀ * v - t • v) aux_decl_149 (aux_sym_4960 M v₀ v)) (P M 0 v aux_decl_149 isSymm_zero)
    rw [aux_sym_8407 M aux_decl_149, aux_sym_5336, aux_sym_5223, e, aux_sym_1028 M pb p, aux_sym_1028 M (aux_lem_4959 pb p) p] at aux_sym_5555
    simp only [Matrix.zero_mul, zero_smul, sub_zero, add_zero, mul_zero, smul_zero] at aux_sym_5555
    rw [h.fix _ (aux_sym_4960 M _ _), inj M] at aux_sym_5555
    exact ⟨aux_sym_5555.2.1.symm, aux_sym_5555.2.2.1.symm⟩
  have a2 : a * a = 0 := aux_lem_7641 j fun u => by
    rw [Matrix.mul_assoc, Matrix.zero_mul]
    simpa using (D 0 u aux_decl_149).2
  obtain rfl : a = 0 := aux_decl_794 fun u => by
    have k : a * (a * AuxNs2056.aux_sym_273 u u - AuxNs2056.aux_sym_273 u u * a) - (a * AuxNs2056.aux_sym_273 u u - AuxNs2056.aux_sym_273 u u * a) * a = 0 := by
      rw [← (D _ 0 (aux_lem_31940 u u)).1]; noncomm_ring
    have z : AuxNs2056.aux_sym_273 0 u = 0 := by simp [AuxNs2056.aux_sym_273]
    rw [aux_eq_lem_13465 p, mul_add, add_mul, add_sub_add_comm, aux_eq_lem_13465 p, aux_eq_lem_13465 p, mulVec_mulVec, a2, zero_mulVec, aux_sym_6298 u, z] at k
    rw [zero_mulVec]
    exact by_contra fun n => n (aux_eq_zero_lem_1750 n (by linear_combination (norm := module) (2 : ℚ)⁻¹ • k))
  exact ⟨v', S', e⟩
theorem aux_sym_10678 : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ σ : aux_sym_8656 g r ℚ → AuxNs4330 r ℚ, ∀ v S, S.IsSymm →
    φ (aux_sym_241 0 0 v S) = aux_sym_241 0 0 (γ * v) (σ v + S) := by
  obtain ⟨α, hα⟩ : ∃ α : aux_sym_8656 g r ℚ →ₗ[ℚ] aux_sym_8656 g r ℚ, ∀ v, ∃ S', φ (aux_sym_241 0 0 v 0) = aux_sym_241 0 0 (α v) S' :=
    ⟨aux_sym_2167 ∘ₗ φ ∘ₗ linearMapDef_93 M, fun v => by
      obtain ⟨v', S', e⟩ := aux_sym_3759 M j h v
      exact ⟨S', by rw [show (aux_sym_2167 ∘ₗ φ ∘ₗ linearMapDef_93 M) v = v' from (congrArg aux_sym_2167 e).trans aux_eq_lem_13071]; exact e⟩⟩
  choose σ hα using hα
  have aux_sym_1797 : ∀ m : AuxNs4330 r ℚ, m.IsSymm → ∀ p q, ((α p * m)ᵀ * J (Fin g) ℚ * α q).trace = ((p * m)ᵀ * J (Fin g) ℚ * q).trace :=
    fun m hm p q => by
      have k := h.aux_sym_1028 _ _ (P M 0 p aux_decl_149 isSymm_zero) (P M 0 q aux_decl_149 isSymm_zero)
      rw [hα, hα, aux_sym_8407 M aux_decl_149, aux_sym_8407 M aux_decl_149] at k
      simp only [Matrix.zero_mul, zero_smul, sub_zero, mul_zero] at k
      rw [h.fix _ (aux_sym_4960 M _ _), inj M] at k
      have := aux_decl_19 hm (α p) (α q)
      rw [← k.2.2.2, aux_decl_19 hm] at this
      linarith
  have aux_sym_3143 := aux_sym_1797 1 isSymm_one
  simp only [Matrix.mul_one] at aux_sym_3143
  have aux_sym_6786 : Function.Surjective α := LinearMap.surjective_of_injective fun p p' e => aux_sym_115 fun q => by rw [← aux_sym_3143, e, aux_sym_3143]
  obtain ⟨γ, e⟩ : ∃ γ : AuxNs196 g ℚ, ∀ p, α p = γ * p :=
    ⟨_, aux_sym_378 j α fun m hm p => aux_sym_115 fun q => by obtain ⟨q, rfl⟩ := aux_sym_6786 q; rw [aux_sym_3143, aux_sym_1797 m hm]⟩
  refine ⟨γ, SymplecticGroup.mem_iff'.2 (transpose_injective (aux_lem_7641 j fun p => transpose_injective ?_)), σ, fun v S q => ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul _ p, transpose_transpose]
    exact ext_iff_trace_mul_right.2 fun q => by simpa only [e, transpose_mul, Matrix.mul_assoc] using aux_sym_3143 p q
  · rw [show aux_sym_241 0 0 v S = aux_sym_241 0 0 v 0 + aux_sym_241 0 0 0 S by rw [add M]; simp, map_add, hα, h.fix S q, add M]
    simp [e]
theorem aux_sym_7269 (M2 : auxDef_12460) : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ b S₀, S₀.IsSymm ∧ φ (aux_sym_237 g r) = aux_sym_241 1 0 b S₀ ∧
    (∀ v, aux_sym_2167 (φ (aux_sym_241 0 0 v 0)) = γ * v) ∧ ∀ A, auxDef_2505 A → φ A * aux_sym_175 γ b ((2 : ℚ)⁻¹ • S₀) = aux_sym_175 γ b ((2 : ℚ)⁻¹ • S₀) * A := by
  obtain ⟨γ, s, σ, N⟩ := aux_sym_10678 M j h
  have A1 : ∀ {t a v S a' v' S'}, aux_sym_2941 a → S.IsSymm → aux_sym_2941 a' → φ (aux_sym_241 t a v S) = aux_sym_241 t a' v' S' → a' = γ * a * γ⁻¹ :=
    fun {t a v S a' v' S'} p q p' e => by
      have : a' * γ = γ * a := aux_lem_7641 j fun u => by
        have := h.aux_sym_1028 _ _ (P M t v p q) (P M 0 u aux_decl_149 isSymm_zero)
        rw [e, N _ _ isSymm_zero, aux_sym_8407 M p, aux_sym_8407 M p', smul_zero, sub_zero, N _ _ (aux_sym_4960 M _ _), inj M] at this
        have := this.2.2.1
        rw [Matrix.mul_sub, Matrix.mul_smul, sub_left_inj] at this
        rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
      rw [← this, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  obtain ⟨a₀, b, S₀, p₀, q₀, e₀⟩ := E M j h 1 0 aux_decl_149 isSymm_zero
  obtain rfl : a₀ = 0 := by simpa using A1 aux_decl_149 isSymm_zero p₀ e₀
  have A2 : ∀ {t a v S a' v' S'}, aux_sym_2941 a → S.IsSymm → aux_sym_2941 a' → φ (aux_sym_241 t a v S) = aux_sym_241 t a' v' S' →
      γ * v = a' * b + v' - t • b ∧ σ v + (2 : ℚ) • S = aux_sym_6869 v' b + (2 : ℚ) • S' - (2 * t) • S₀ :=
    fun {t a v S a' v' S'} p q p' e => by
      have := h.aux_sym_1028 _ _ (P M t v p q) (P M 1 0 aux_decl_149 isSymm_zero)
      rw [e, e₀, aux_sym_6691 M p, aux_sym_6691 M p'] at this
      simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, aux_lem_25542] at this
      rw [N _ _ (q.smul _), inj M] at this
      exact this.2.2
  refine ⟨γ, s, b, S₀, q₀, e₀, fun v => by rw [N _ _ isSymm_zero, aux_eq_lem_13071], fun A aux_sym_2443 => ?_⟩
  obtain ⟨t, a, v, S, p, q, rfl⟩ := (aux_sym_187 M).1 aux_sym_2443
  obtain ⟨a', v', S', p', -, e⟩ := E M j h t v p q
  have aux_sym_5270 := (A2 aux_decl_149 isSymm_zero aux_decl_149 (N v 0 isSymm_zero)).2
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := A2 p q p' e
  rw [e, (((M2 g r).1 ℚ).2.2 γ s b _).2.2 t a v S p, ← A1 p q p' e]
  generalize γ * v = x at aux_sym_5270 aux_sym_5336 aux_sym_5555 ⊢
  generalize a' * b = z at aux_sym_5336 ⊢
  obtain rfl : v' = x - z + t • b := by rw [aux_sym_5336]; abel
  congr 2
  simp only [aux_sym_6869, transpose_add, transpose_sub, transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at aux_sym_5270 aux_sym_5555 ⊢
  linear_combination (norm := module) (-(2 : ℚ)⁻¹) • aux_sym_5555 + (-(2 : ℚ)⁻¹) • aux_sym_5270
end
end AuxNs1671.AuxNs31.aux_sym_6599
