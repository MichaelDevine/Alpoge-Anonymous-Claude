import Proofs.Matrix.MatrixSubmoduleRingHom4
import Proofs.Measure.MeasureMatrixSubmodule2
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def aux_sym_8258 (N : ℕ) (τ : aux_sym_3628 g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((aux_sym_9701 G * τ).trace / (2 * N ^ 2))
theorem eq_of_matrix_lem_29 (τ : aux_sym_3628 g) (G G' : Matrix (Fin g) (Fin g) ℤ) : aux_sym_8258 N τ (G + G') = aux_sym_8258 N τ G * aux_sym_8258 N τ G' := by
  simp [aux_sym_8258, add_mul, add_div, aux_lem_32162]
def aux_sym_447 (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : aux_sym_3628 g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ aux_sym_5808 g,
      HasSum (fun ξ => b ξ * aux_sym_8258 N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * aux_sym_8258 N τ (G ξ)) (F' τ)
theorem of_complex_lem_870 (c : ℂ) : aux_sym_447 (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [aux_sym_8258, aux_eq_lem_5043] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem aux_sym_447.add {F F' H H' : aux_sym_3628 g → ℂ} (h : aux_sym_447 N σ F F') (h' : aux_sym_447 N σ H H') :
    aux_sym_447 N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_step_14826, G', b', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h'
  refine ⟨Ξ ⊕ h_step_14826, Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, aux_sym_8407], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (aux_sym_5404 τ hτ).1, HasSum.sum (a3 τ hτ).2 (aux_sym_5404 τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((aux_sym_6691 C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem aux_lem_15246 {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem aux_lem_21163 {Ξ h_step_14826 : Type} {f : Ξ → ℂ} {f' : h_step_14826 → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × h_step_14826 => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem aux_sym_447.mul {F F' H H' : aux_sym_3628 g → ℂ} (h : aux_sym_447 N σ F F') (h' : aux_sym_447 N σ H H') :
    aux_sym_447 N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_step_14826, G', b', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h'
  refine ⟨Ξ × h_step_14826, fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (aux_sym_8407 _).2⟩,
    fun C => ((a2 C).prod (aux_sym_6691 C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (aux_sym_8407 _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (aux_sym_8407 p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [eq_of_matrix_lem_29, mul_mul_mul_comm (b _)] using aux_lem_21163 (a3 τ hτ).1 (aux_sym_5404 τ hτ).1
  · simpa only [eq_of_matrix_lem_29, map_mul, mul_mul_mul_comm (σ (b _))] using aux_lem_21163 (a3 τ hτ).2 (aux_sym_5404 τ hτ).2
theorem ring_hom_complex_of_mvpoly_lem {κ : Type} {f f' : aux_sym_3628 g → κ → ℂ} (h : ∀ c, aux_sym_447 N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : aux_sym_447 N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using of_complex_lem_870 c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem aux_sym_447.aux_sym_256 (hN : 0 < N) {F F' : aux_sym_3628 g → ℂ} (h : aux_sym_447 N σ F F') (h0 : ∀ τ ∈ aux_sym_5808 g, F τ = 0) {τ : aux_sym_3628 g}
    (hτ : τ ∈ aux_sym_5808 g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := eq_of_complex_norm_lem_3 (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : aux_sym_3628 g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ aux_sym_5808 g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, aux_sym_8258, aux_sym_8258, ← aux_lem_32162]
    congr 2
    have e1 : (aux_sym_9701 (G ξ) * S).trace = (aux_sym_9701 (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← eq_of_matrix_lem_410, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (aux_sym_9701 (G ξ) * Sᵀ).trace = aux_sym_7755 (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ aux_decl_24 t := by
      simp [trace, mul_apply, dotProduct, aux_eq_lem_4516, aux_decl_24, S, eq_of_matrix_lem_860, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * aux_sym_8258 N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * aux_sym_8258 N τ G₀)).2 ?_
      refine aux_lem_15246 (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show aux_sym_8258 N τ G₀ ≠ 0 from aux_ne_zero_lem_866 _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * aux_sym_8258 N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine aux_lem_15246 h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def aux_sym_92 (g : ℕ) (k : ℤ) : AuxNs196 g ℤ := fromBlocks (k • 1) 0 0 1
theorem aux_eq_lem_4110 (k : ℤ) (y : aux_sym_6975 g → ℤ) : (aux_sym_92 g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [aux_sym_92, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem aux_eq_lem_3545 (k : ℤ) (y : aux_sym_6975 g → ℤ) : (aux_sym_92 g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [aux_sym_92, fromBlocks_mulVec]
theorem aux_lem_22058 : aux_sym_92 g 1 = 1 := by simp [aux_sym_92]
theorem complex_lem_46 (hN : 0 < N) (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • aux_sym_7755 (aux_sym_92 g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        aux_sym_8258 N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • aux_sym_7755 (aux_sym_92 g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • aux_sym_7755 (y ∘ .inl) := by
    rw [← complex_eq_lem_731, ← aux_eq_lem_4110]; rfl
  have e2 : ((N : ℂ)⁻¹ • aux_sym_7755 (aux_sym_92 g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • aux_sym_7755 (y ∘ .inr) := by rw [← aux_eq_lem_3545 k y]; rfl
  have aux_sym_7858 : aux_sym_7755 n - (N : ℂ)⁻¹ • aux_sym_7755 (y ∘ .inr) = (N : ℂ)⁻¹ • aux_sym_7755 ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, complex_eq_lem_731, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, aux_sym_7858, aux_sym_8258, ← aux_lem_32162]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have aux_sym_755 : (aux_sym_9701 (vecMulVec w w) * τ).trace = aux_sym_7755 w ⬝ᵥ τ *ᵥ aux_sym_7755 w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, aux_eq_lem_4516, eq_of_matrix_lem_860, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  congr 1
  simp only [aux_sym_755, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, aux_eq_lem_15892]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem complex_lem_173 (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : aux_sym_6975 g → ℤ) :
    aux_sym_447 N σ (fun τ => auxDef_12410 τ ((N : ℂ)⁻¹ • aux_sym_7755 y)) fun τ => auxDef_12410 τ ((N : ℂ)⁻¹ • aux_sym_7755 (aux_sym_92 g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (norm_of_complex_lem_19 hτ ((N : ℂ)⁻¹ • aux_sym_7755 y)).of_norm.hasSum
    refine aux_lem_15246 this fun n => ?_
    have := complex_lem_46 hN τ y 1 n
    rwa [aux_lem_22058, one_mulVec, Int.cast_one] at this
  · have := (norm_of_complex_lem_19 hτ ((N : ℂ)⁻¹ • aux_sym_7755 (aux_sym_92 g k *ᵥ y))).of_norm.hasSum
    refine aux_lem_15246 this fun n => ?_
    rw [complex_lem_46 hN, eq_of_ring_hom_complex_lem_13 hk]

end aux_sym_9078.AuxNs6879
