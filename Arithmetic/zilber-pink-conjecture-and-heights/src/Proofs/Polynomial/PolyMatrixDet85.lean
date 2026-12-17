import Proofs.Matrix.MatrixTraceSubmoduleEq20

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_5183.S
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT.M
open W (aux_sym_816 aux_sym_1372 auxDef_2239 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985)
open LT.A (aux_sym_5908 aux_sym_360)
open Top.U (aux_sym_10744 aux_sym_3042)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : aux_sym_6424} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ}
  {z : aux_sym_5046 m ℝ} {n : aux_sym_5908 → ℤ} {K : AuxStruct41 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : aux_sym_5908 → aux_sym_9930 ι} {c : aux_sym_5046 m ℂ}

theorem aux_lem_2213 (M : aux_sym_6412 J E h ν 𝔪 ρ β ϱ ψ a z n) {G G' : aux_sym_9930 ι} (o : aux_decl_474 E h ν 𝔪 G G') (R : aux_sym_3135 D J E h ν 𝔪 (aux_sym_4629 ρ G G')) :
    aux_sym_6412 J E h ν 𝔪 (aux_sym_4629 ρ G G') (G' * β) ϱ ψ a z n := by
  obtain ⟨K, γ, α, δ, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940⟩ := M.fr
  obtain ⟨i, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  refine ⟨⟨R, M.aux_sym_8374.2⟩, ⟨K, γ * G, α, δ, matrix_complex_aux_2 aux_sym_6212 aux_sym_8407, matrix_complex_aux_2 aux_sym_6691 aux_sym_9003, fun t u => ?_, ?_, ?_, ?_, aux_sym_3940⟩, fun j => ?_, fun σ =>
    ⟨(M.aux_sym_9462 σ).1.imp fun c e => ?_, ?_⟩, M.aux_sym_9261⟩
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), aux_sym_5404]
    split_ifs with d
    · rw [d, one_mul, aux_eq_lem_2437, aux_eq_lem_2437, ← map_mul, i', map_one]
    · simp
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · have : G'ᴴ * diagonal (δ • h) * G' = diagonal (δ • h) := by
      rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
      conv_lhs => rw [← aux_sym_2337, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc _ G, i, conjTranspose_one, one_mul, mul_one]
    rwa [conjTranspose_mul, Matrix.mul_assoc βᴴ, ← Matrix.mul_assoc _ G', Matrix.mul_assoc βᴴ, this]
  · rw [aux_sym_10910, Matrix.mul_assoc, aux_sym_4226]; simp
  · rw [aux_sym_10910, Matrix.mul_assoc, M.aux_sym_7793 j, show aux_sym_4629 ρ G G' _ = G' * (ρ (Pi.single j 1) * G) from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.mul_assoc, e, Matrix.mul_smul]
  · have u : G' * aux_sym_92 (ν σ) = aux_sym_92 (ν σ) * G' := by
      linear_combination (norm := noncomm_ring) i' * aux_sym_92 (ν σ) * G' - G' * aux_sym_92 (ν σ) * i - G' * o.aux_sym_1126 σ * G'
    rw [Matrix.map_mul, Matrix.mul_assoc, (M.aux_sym_9462 σ).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext p q
    have := congrArg σ (congrFun₂ u p q)
    simp only [aux_sym_92, ← diagonal_smul, mul_diagonal, diagonal_mul, map_mul, map_intCast, map_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    push_cast
    linear_combination -2 * I * this
theorem mem_of_complex_lem_94 (R : aux_sym_3135 D J E h ν 𝔪 ρ) (K : AuxStruct41 E) {ω ω' : aux_sym_5046 D.n ℚ} {f f' : ℂ} (b : ∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x)
    (b' : ∀ x, ρ (aux_sym_9701 ω' *ᵥ x) = f' • ρ x) (u : f ∈ E) (u' : f' ∈ E) (e : ∀ σ τ : aux_sym_5908, σ f = τ f → σ f' = τ f') :
    ω' ∈ Algebra.adjoin ℚ {ω} := by
  obtain ⟨p, k⟩ := aux_sym_6831 fun t u => e (K.s t) (K.s u)
  refine aux_decl_209 (p := p) (ext_iff_mulVec.2 fun x => aux_eq_lem_15423 R fun σ => show aux_sym_68 ρ σ (aux_sym_9701 ω' *ᵥ x) = aux_sym_68 ρ σ (p.aeval (aux_sym_9701 ω) *ᵥ x) from ?_)
  obtain ⟨t, d⟩ := K.aux_sym_5928 σ
  rw [aux_sym_68, eq_of_matrix_lem_363, b', aux_eq_lem_11609, d _ u', ← k, ← d _ u, ← aux_sym_68]
  clear k
  induction p using Polynomial.induction_on generalizing x with
  | C w => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, aux_sym_68, aux_sym_68, aux_sym_3502, map_smul, aux_eq_lem_11609,
      σ.apply_symm_apply, Polynomial.eval_C]
  | add p q v w => rw [Polynomial.eval_add, add_smul, v, w, map_add, add_mulVec]; simp only [sum_eq_lem_801, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  | monomial j w v => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, ← v, aux_sym_68, aux_sym_68, eq_of_matrix_lem_363, b, aux_eq_lem_11609,
      smul_smul, Polynomial.eval_mul_X]
theorem aux_sym_9246 (aux_sym_5619 : auxDef_3992) (cut : AuxNs4361) : auxDef_4768 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M => by
  obtain ⟨K, γ, α, δ, k⟩ := aux_decl_203 M
  have R := M.aux_sym_8374.1
  have s := R.mem.2.1.2.2
  have := R.mem.2.1.1
  have := aux_nonempty_lem_105 R
  obtain ⟨w, aux_sym_6386⟩ := k.aux_sym_6386
  obtain ⟨-, c1, c2⟩ := aux_sym_5619 D J E ι h ν 𝔪 ρ R
  obtain ⟨ω, aux_sym_9003, aux_sym_6212⟩ := c2 _ (mul_mem k.al.1 k.al.1) (by rw [star_mul', k.al.2, neg_mul_neg])
  have aux_sym_6198 : ∀ σ, aux_sym_2528 σ α = -σ α := fun σ => (s σ α k.al.1).2.symm.trans (by rw [k.al.2, map_neg])
  refine ⟨fun G G' o => aux_lem_2213 M o ((cut D J E ι h ν 𝔪 ρ R).1 G G' o), fun _ => k.f.matrix_complex_eq_lem_10, fun i j => ⟨aux_lem_16628 ?_, aux_lem_16628 ?_, aux_lem_16628 ?_⟩,
    ⟨aux_lem_16628 ?_, fun d => ?_, aux_lem_16628 ?_, (k.f.aux_lem_22144 k.al.1 k.pr k.aux_sym_4055).1, aux_lem_7522 ?_, ?_, ω, aux_sym_9003, fun i => aux_lem_16628 ?_, fun ω' o => ?_⟩,
    fun d => ?_, fun c u v => ?_, k.f.exp_of_matrix_ring_hom_lem ((aux_eq_lem_13068 ψ).trans k.aux_sym_6886) k.sd k.aux_sym_9685 k.sg⟩
  · rw [aux_eq_lem_8378, aux_eq_lem_11993, aux_eq_lem_11993, complex_sum_eq_lem_19, ← aux_eq_lem_15482, ← aux_eq_lem_15482, ← k.aux_decl_27]
    exact congrArg _ (funext fun l => (aux_eq_lem_8107 i j l).trans (Rat.cast_intCast _).symm)
  · rw [aux_eq_lem_9344, aux_eq_lem_11993, aux_eq_lem_11993, aux_eq_lem_2924, aux_eq_zero_lem_1476, ← aux_eq_lem_15482, k.aux_sym_3752]
  · rw [aux_eq_lem_11993, aux_eq_lem_11993, ← aux_eq_lem_15482, k.aux_sym_43 k.aux_sym_4055 (k.aux_sym_4062 _)]
  · rw [show aux_sym_9701 ψᵀ = (aux_sym_9701 ψ)ᴴ from Matrix.ext fun _ _ => (star_ratCast _).symm, show aux_sym_9701 (-ψ) = -aux_sym_9701 ψ from
      Matrix.map_neg _ Rat.cast_neg _, k.aux_sym_6886, aux_eq_lem_8685, ← add_eq_zero_iff_eq_neg, aux_eq_lem_2619]
    simp only [AuxNs4330, diagonal_conjTranspose, diagonal_add, Pi.star_apply, k.sd, neg_add_cancel, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Finset.sum_const_zero]
  · have := congrArg det (k.f.sum_eq_lem_22 (X := fun σ => diagonal fun p => (σ (δ * h p))⁻¹) (Y := fun σ => diagonal fun p => σ (δ * h p))
      fun σ => by simp only [diagonal_mul_diagonal, inv_mul_cancel₀ (k.aux_decl_271 σ _), diagonal_one])
    rw [← k.aux_sym_6886, det_mul, show (aux_sym_9701 ψ).det = _ from ((Rat.castHom ℂ).map_det ψ).symm, d] at this
    simp at this
  · rw [aux_eq_lem_9344, aux_eq_lem_11993, aux_eq_lem_11993, aux_eq_lem_2924, aux_eq_zero_lem_1476, k.aux_sym_6886]
    exact aux_eq_zero_lem_1443 k.aux_sym_4055 fun σ => by simp [aux_sym_6198]
  · rw [map_add, map_mul, map_mul, aux_lem_8939, aux_eq_lem_13068, map_zero, k.aux_sym_6886]
    exact aux_eq_zero_lem_1443 aux_sym_6386 fun σ => by
      rw [k.f.aux_lem_29 aux_sym_6386 σ, show (((I * w σ) • (1 : aux_sym_9930 ι)).map star)ᵀ = _ from conjTranspose_smul (I * w σ) (1 : aux_sym_9930 ι)]; simp
  · obtain ⟨p, e⟩ := k.f.aux_decl_80 k.pr k.aux_sym_4055 aux_sym_6386 fun t => ⟨_, rfl⟩
    exact aux_decl_209 (p := p) (e.trans (congrArg (p.aeval ·) (aux_eq_lem_13068 a).symm))
  · rw [complex_sum_eq_lem_19, aux_eq_lem_11993, aux_eq_lem_11993, ← aux_eq_lem_15482]
    refine k.f.ext (k.aux_sym_4062 _) ((k.aux_sym_4055.mul k.aux_sym_4055).mul (k.aux_sym_4062 _)) fun σ => ?_
    rw [show (aux_sym_10744 ℂ fun l => ω l i) = aux_sym_9701 ω *ᵥ Pi.single i 1 from (mulVec_single_one (aux_sym_9701 ω) i).symm, aux_sym_68, aux_sym_68, eq_of_matrix_lem_363, aux_sym_6212, aux_eq_lem_11609]
    simp [smul_smul]
  · obtain ⟨f, f1, f2, aux_sym_2616⟩ := c1 ω' o
    refine mem_of_complex_lem_94 R K aux_sym_6212 aux_sym_2616 (mul_mem k.al.1 k.al.1) f1 fun σ τ e => ?_
    rw [map_mul, map_mul, mul_self_eq_mul_self_iff, ← aux_sym_6198] at e
    exact e.elim (k.pr _ _ · f f1) fun e => (k.pr _ _ e f f1).trans ((s τ f f1).2.symm.trans (congrArg τ f2))
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := R.mem.2.1.2.1
    have : α = 0 := (smul_eq_zero.1 (k.f.inj k.aux_sym_4055 .aux_sym_256 ((congrArg aux_sym_9701 d).trans aux_eq_zero_lem_1476) (.refl ℂ))).resolve_right one_ne_zero
    exact aux_sym_6691 (conj_eq_iff_im.1 (k.pr starRingAut (.refl ℂ) (by simp [this]) b aux_sym_8407))
  · obtain ⟨X, q⟩ := k.aux_sym_8218 (c := aux_sym_9701 c) (by rw [← aux_eq_lem_11993, u, aux_eq_lem_11993])
    obtain ⟨p, e⟩ := k.f.aux_decl_80 k.pr k.aux_sym_4055 q fun t => k.aux_sym_5608 q (fun x => by
      simp only [aux_sym_4416, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← aux_eq_lem_11993, v]) _
    exact aux_decl_209 e
end aux_sym_6671.aux_sym_5183.S
