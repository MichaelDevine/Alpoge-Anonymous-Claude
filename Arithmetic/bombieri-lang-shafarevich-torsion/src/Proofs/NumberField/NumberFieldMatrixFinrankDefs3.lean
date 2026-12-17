import Proofs.Matrix.MatrixZmodComplexEq2
import Proofs.NumberField.NumberFieldMatrixLinearMapNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixMem2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff
import Proofs.Matrix.MatrixSubmoduleLinearMap28

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs3812
open Matrix aux_sym_1701 AuxNs2092.K aux_sym_9917 AuxNs1944 AuxNs372 aux_sym_4240 aux_sym_4240.aux_sym_7528 Module
open aux_sym_9078 (aux_sym_6975)
variable {K M : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ AuxStruct232 A e} {t : (α → ℚ) →+ AuxNs372.AuxStruct92 A}

variable (P j v t) in
structure aux_decl_789 : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, aux_sym_3628.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ AuxStruct232 A e), RingHomComplexDerivStruct (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem aux_eq_lem_6890 (b : aux_sym_3305 A X π) (y : aux_decl_789 P j v t) : ∃ (T : aux_sym_9092 (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ aux_sym_5201 X.Ω (aux_sym_152 a) := by
  obtain ⟨j', tr, hπ⟩ := b.aux_sym_5420
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ aux_sym_5201 X.Ω (aux_sym_152 a)) = aux_sym_3628.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ aux_sym_5201 X.Ω (aux_sym_152 a) := fun a => by
    obtain ⟨d, d0, hd⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ aux_sym_5201 X.Ω (aux_sym_152 a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [aux_sym_5201, aux_sym_152, AuxNs2092.K.aux_sym_822, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => injective_of_ring_hom_lem_3 A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ aux_sym_1701.AuxStruct291 _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, aux_iff_lem_1416] at this
  obtain ⟨m, hm⟩ := this
  exact aux_sym_8482 n _ (congrFun hm i)

theorem aux_sym_216 [NumberField K] [NumberField M] (aux_sym_2648 : aux_sym_655) {W : aux_sym_9078.aux_sym_3628 h} {φ : Fin 8 → aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin g)}
    (z : aux_sym_3254 X π W φ l) {k : aux_sym_9078.aux_sym_7320.AuxStruct297} (L : aux_sym_10109 (aux_sym_9716.aux_sym_4831 k) α) (y : aux_decl_789 P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : aux_sym_9716.aux_sym_4831 k → AuxNs181 K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (aux_sym_4565 : ∀ σ, aux_sym_10258 ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      aux_sym_3555 N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : aux_sym_7954 k L := by
  obtain ⟨T, N₀, hT⟩ := aux_eq_lem_6890 z.aux_sym_8675 y
  obtain ⟨c, θ, aux_sym_5355, lw⟩ := z.aux_decl_3
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, aux_sym_1531, aux_sym_6809⟩ := aux_sym_6671.aux_sym_4958.lt_of_matrix_lem_5 (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := aux_sym_6809.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1531.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (aux_sym_6975 h) ℤ, ∀ i x, aux_sym_364 ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : aux_sym_364 ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB aux_sym_6809
  obtain ⟨S, hS⟩ : ∃ S : Matrix (aux_sym_6975 g) α ℚ, ∀ i x, co ((S * aux_sym_364 ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact aux_decl_156 fun x x' => by simpa only [← aux_eq_lem_10864, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact aux_sym_378 z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, complex_eq_lem_102, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (aux_sym_4565 σ)
  obtain ⟨u, mk, hu⟩ := aux_sym_6215 aux_sym_5355 (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (MvpolyMatrixNs52.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift aux_sym_2648 mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => aux_sym_307 hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (aux_mem_lem_1631 dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : aux_sym_6975 h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← eq_of_matrix_lem_169]
  rw [← hu N N.2.ne', ← eq_of_matrix_lem_169, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : AuxNs372.dim A = g) : ∃ k : aux_sym_9078.aux_sym_7320.AuxStruct297, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : AuxNs181 K, (∀ x, e x ∈ k → γ.1 x = x) → aux_sym_4240.aux_sym_7528.aux_sym_4831 A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, -⟩ := AuxNs5712.number_field_finrank_le_lem_18 (K := K) (by norm_num) one
  have h_step_21241 : 8 ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A h_step_21241
  obtain ⟨K₂, _, le₂, aux_sym_5474, h_step_37264⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le₁)) fin (d ▸ (aux_sym_1701.aux_sym_199 _ A _ h_step_21241).2.le)
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact aux_sym_5474.trans (Nat.mul_le_mul_left _ aux_sym_3360)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(h_step_37264 ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end aux_sym_9716.P.AuxNs3812
