import Proofs.Galois.GaloisNumberFieldMatrix31
import Proofs.Matrix.MatrixComplexDerivEq2
import Proofs.Polynomial.PolyMatrixDetEq6

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594.I
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Matrix ι ι ℤ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ aux_sym_2771 : (ι → ℂ) → ℂ}

theorem proj (D : aux_sym_2482 Ω χ J Θ) {f : (ι → ℂ) → ℂ} (hf : f ∈ aux_decl_241 Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (aux_sym_7755 (((2 * E : ℕ) : ℤ) • m)) f = f) :
    ∃ (c : ℂ) (n : (ι → Fin (2 * E)) → ℤ) (y : (ι → Fin (2 * E)) → ι → ℤ), c ≠ 0 ∧
      c • Θ = ∑ μ, ex (n μ / (2 * (2 * E : ℕ))) • L Ω (((2 * E : ℕ) : ℂ)⁻¹ • aux_sym_7755 (y μ)) f := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (aux_sym_7755 m) with hM
  have h_step_24407 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 Ω (aux_mem_lem_2402 m) (aux_mem_lem_2402 m')
    simp only [hM, LinearMap.smul_apply, map_smul, eq_of_matrix_complex_lem_171 D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← aux_lem_32162, add_halves, aux_lem_5761]
    have h2 := D.aux_eq_lem_7460 m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let aux_sym_2528 : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + aux_sym_2528 m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + aux_sym_2528 m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, aux_sym_2528, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + aux_sym_2528 m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.aux_eq_lem_14586, one_smul]
    rw [h_step_24407, h1, ← h_step_24407, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.aux_lem_30418, eq_of_matrix_complex_lem_135, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have h_step_11737 : ∀ m, ψ (k ⬝ᵥ aux_sym_2528 m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (aux_sym_2528 m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := aux_sym_9701 (-Ω) *ᵥ ((e : ℂ)⁻¹ • aux_sym_7755 (lift k)) with hx
  have hψ : ∀ m, ψ (k ⬝ᵥ aux_sym_2528 m) = ex (aux_sym_165 Ω (aux_sym_7755 m) x) := fun m => by
    have : k ⬝ᵥ aux_sym_2528 m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, aux_sym_2528]
    rw [this, hx, D.form.aux_decl_343, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, aux_eq_lem_4516, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ aux_decl_241 Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_of_matrix_complex_lem_19 D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (mem_of_matrix_complex_lem_19 D.form hGH x) fun m => by
    conv_rhs => rw [← h_step_11737 m]
    simp only [hM, LinearMap.smul_apply, map_smul, eq_of_matrix_complex_lem_171 D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (aux_sym_165 Ω (aux_sym_7755 m) x) * ex (aux_sym_165 Ω x (aux_sym_7755 m) / 2) = ex (aux_sym_165 Ω (aux_sym_7755 m) x / 2) := by
      rw [← aux_lem_32162]; congr 1; linear_combination (1 / 2) * D.form.aux_lem_290 x (aux_sym_7755 m)
    linear_combination -this - ex (aux_sym_165 Ω (aux_sym_7755 m) x) * ex (aux_sym_165 Ω x (aux_sym_7755 m) / 2) * D.aux_sym_6061 m
  have hc0 : c ≠ 0 := fun h => ne_zero_of_matrix_complex_lem_9 x hk (by rw [hc, h, zero_smul])
  have : ∀ μ, ∃ (n : ℤ) (y : ι → ℤ), L Ω x (ψ (k ⬝ᵥ μ) • M (lift μ) f) =
      ex (n / (2 * e)) • L Ω ((e : ℂ)⁻¹ • aux_sym_7755 y) f := fun μ => by
    obtain ⟨p, hp⟩ := eq_of_matrix_complex_lem_115 Ω (aux_mem_lem_2402 (lift μ)) (mem_of_matrix_complex_lem_13 (-Ω) (aux_mem_lem_2402 (lift k)))
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, χ (lift μ) = ex (ε / 2) := (mul_self_eq_one_iff.1 (D.aux_sym_6061 _)).elim
      (fun h => ⟨0, by rw [h, Int.cast_zero, zero_div, AuxNs6879.aux_eq_lem_5043]⟩) fun h => ⟨1, by
        rw [h, ← exp_pi_mul_I, ex]; congr 1; push_cast; ring⟩
    have h1 := hψ (lift μ)
    have h2 := D.form.aux_lem_290 x (aux_sym_7755 (lift μ))
    rw [show aux_sym_165 Ω (aux_sym_7755 (lift μ)) x = (e : ℂ)⁻¹ * p by rw [hx, mulVec_smul, aux_eq_lem_3091, hp]] at h1 h2
    rw [show aux_sym_2528 (lift μ) = μ from funext fun i => by simp [aux_sym_2528, lift]] at h1
    refine ⟨p + ε * e, (-Ω) *ᵥ lift k + (e : ℤ) • lift μ, ?_⟩
    rw [map_add, complex_eq_lem_731, Int.cast_natCast, smul_add, inv_smul_smul₀ he0, ← eq_of_matrix_lem_315, ← mulVec_smul, ← hx]
    simp only [hM, LinearMap.smul_apply, map_smul, eq_of_matrix_complex_lem_171 D.form, smul_smul, h1, hε, ← aux_lem_32162,
      eq_neg_of_add_eq_zero_left h2]
    congr 2
    push_cast
    field_simp
    ring
  choose n y hy using this
  let q : (ι → Fin e) ≃ (ι → ZMod e) := Equiv.piCongrRight fun _ => (ZMod.finEquiv e).toEquiv
  exact ⟨c, n ∘ q, y ∘ q, hc0, by
    rw [← hc, map_sum, Finset.sum_congr rfl fun μ _ => hy μ, ← q.sum_comp]; rfl⟩

theorem aux_sym_369 (D₁ : aux_sym_2482 Ω χ J Θ) (D₂ : aux_sym_2482 Ω χ' J' aux_sym_2771) {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (aux_sym_5952 : aux_sym_1372 A * J = J' * aux_sym_1372 A) : ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι → ℤ,
    ∃ (n : (ι → Fin (2 * D)) → ℤ) (x : (ι → Fin (2 * D)) → ι → ℤ), ∀ y,
      s * L Ω ((M : ℂ)⁻¹ • aux_sym_7755 c) aux_sym_2771 ((D : ℂ)⁻¹ • aux_sym_9701 A *ᵥ y) = ∑ m, ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)) *
        L Ω (((2 * D ^ 2 * M : ℕ) : ℂ)⁻¹ • aux_sym_7755 (x m)) Θ y := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := complex_eq_of_matrix_lem_8 hD hA
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_lem_970 hF ha
  have h_step_6214 : ((D : ℂ)⁻¹ • aux_sym_9701 A) * AuxNs6879.aux_sym_267 J = AuxNs6879.aux_sym_267 J' * ((D : ℂ)⁻¹ • aux_sym_9701 A) := by
    rw [smul_mul_assoc, mul_smul_comm, ← aux_eq_lem_13068, ← map_mul, ← map_mul, aux_sym_5952]
  simp only [← smul_mulVec]
  rw [show -(aux_sym_9701 Ω * ((D : ℂ)⁻¹ • aux_sym_9701 A)ᵀ * aux_sym_9701 Ω) = (D : ℂ)⁻¹ • aux_sym_9701 (-(Ω * Aᵀ * Ω)) by simp [eq_of_matrix_lem_410]] at aux_sym_7635 aux_sym_4725
  generalize (D : ℂ)⁻¹ • aux_sym_9701 A = a, -(Ω * Aᵀ * Ω) = B at *
  have hz : ∀ m, ((D : ℂ)⁻¹ • aux_sym_9701 B) *ᵥ aux_sym_7755 m = (D : ℂ)⁻¹ • aux_sym_7755 (B *ᵥ m) := fun m => by rw [smul_mulVec, eq_of_matrix_lem_315]
  generalize (D : ℂ)⁻¹ • aux_sym_9701 B = b at *
  have hb : bᵀ * aux_sym_9701 Ω * b = aux_sym_9701 Ω := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, aux_sym_4725]
    simp
  obtain ⟨s, n, x, s0, e⟩ := proj D₂ (mem_of_matrix_complex_lem_15 hb (by
    linear_combination (norm := noncomm_ring) aux_sym_7635 * (AuxNs6879.aux_sym_267 J * b) - b * h_step_6214 * b - b * AuxNs6879.aux_sym_267 J' * aux_sym_4725) D₁.aux_sym_5811)
    (fun h => D₁.ne (funext fun y => by simpa [aux_sym_7635] using congrFun h (a *ᵥ y))) hD fun m => funext fun y => by
      rw [eq_of_matrix_complex_lem_94 hb, hz, mulVec_smul, complex_eq_lem_731, smul_smul, show (D : ℂ)⁻¹ * ((2 * D : ℕ) : ℤ) = 2 by
        push_cast; field_simp, two_smul, ← map_add, D₁.law, D₁.aux_eq_lem_14586, one_smul]
  refine ⟨s, s0, fun M hM c => ?_⟩
  have M0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  choose p hp using fun m => eq_of_matrix_complex_lem_115 Ω (aux_mem_lem_2402 c) (aux_mem_lem_2402 (x m))
  refine ⟨fun m => 2 * D ^ 3 * M * (n m * M + p m), fun m => B *ᵥ ((2 * D : ℤ) • c + (M : ℤ) • x m), fun y => ?_⟩
  have := congrFun (congrArg (L Ω ((M : ℂ)⁻¹ • aux_sym_7755 c)) e) (a *ᵥ y)
  simp only [map_smul, map_sum, eq_of_matrix_complex_lem_171 hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq_of_matrix_complex_lem_94 hb, mulVec_mulVec, aux_sym_7635,
    one_mulVec, aux_eq_lem_3684, aux_eq_lem_3091, hp, ← mul_assoc, ← aux_lem_32162, mulVec_add, mulVec_smul, hz] at this
  refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 3
  · push_cast
    field_simp
  · simp only [mulVec_add, mulVec_smul, map_add, complex_eq_lem_731, smul_add, smul_smul]
    push_cast
    congr 3 <;> field_simp

theorem eq_of_matrix_lem_871 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (i j) :
    (aux_sym_2926 κ A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [aux_sym_2926, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem sum_eq_lem_702 (x y : ι × κ → ℂ) : aux_sym_165 (aux_sym_2926 κ Ω) x y = ∑ j, aux_sym_165 Ω (fun i => x (i, j)) fun i => y (i, j) := by
  rw [aux_sym_165, show aux_sym_9701 (aux_sym_2926 κ Ω) = aux_sym_2926 κ (aux_sym_9701 Ω) from blockDiagonal_map _ _ (map_zero _), dotProduct,
    Fintype.sum_prod_type_right]
  simp only [eq_of_matrix_lem_871]
  rfl

theorem aux_lem_14433 (c : ℂ) (x y : ι × κ → ℂ) :
    ex (c * aux_sym_165 (aux_sym_2926 κ Ω) x y) = ∏ j, ex (c * aux_sym_165 Ω (fun i => x (i, j)) fun i => y (i, j)) := by
  simp only [ex, sum_eq_lem_702, Finset.mul_sum, exp_sum]

theorem prod_of_complex_lem_6 (x y : ι × κ → ℂ) : L (aux_sym_2926 κ Ω) x (fun y => ∏ j, Θ fun i => y (i, j)) y =
    ∏ j, L Ω (fun i => x (i, j)) Θ fun i => y (i, j) := by
  simp only [AuxNs6879.eq_of_matrix_complex_lem, div_eq_inv_mul, ← neg_mul_comm, aux_lem_14433, Finset.prod_mul_distrib]
  rfl

theorem pow (D : aux_sym_2482 Ω χ J Θ) : aux_sym_2482 (aux_sym_2926 κ Ω) (fun m => ∏ j, χ fun i => m (i, j)) (aux_sym_2926 κ J)
    fun y => ∏ j, Θ fun i => y (i, j) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have sq : ∀ {R : Type} [CommRing R] {A : Matrix ι ι R}, A * A = -1 → aux_sym_2926 κ A * aux_sym_2926 κ A = -1 := fun h => by
    rw [aux_sym_2926, ← blockDiagonal_mul, h, ← blockDiagonal_one, ← blockDiagonal_neg]; rfl
  have aux_sym_7358 : ∀ v : ι × κ → ℂ, AuxNs6879.aux_sym_267 (aux_sym_2926 κ J) *ᵥ v = I • v ↔ ∀ j, (AuxNs6879.aux_sym_267 J *ᵥ fun i => v (i, j)) = I • fun i => v (i, j) :=
    fun v => by
      rw [show AuxNs6879.aux_sym_267 (aux_sym_2926 κ J) = aux_sym_2926 κ (AuxNs6879.aux_sym_267 J) from blockDiagonal_map _ _ (map_zero _), funext_iff, Prod.forall,
        forall_comm]
      simp only [eq_of_matrix_lem_871, funext_iff, Pi.smul_apply]
  refine ⟨⟨by rw [aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_neg, D.form.aux_sym_3752]; rfl, sq D.form.sq⟩, sq D.sq, ?_,
    fun m => by simp only [← Finset.prod_mul_distrib, D.aux_sym_6061, Finset.prod_const_one], ⟨?_, fun v aux_sym_6589 y => ?_⟩,
    fun m => funext fun y => ?_, Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩,
    fun f hf hl => ?_⟩
  · rw [show aux_sym_1372 (aux_sym_2926 κ Ω) = aux_sym_2926 κ (aux_sym_1372 Ω) from blockDiagonal_map _ _ (map_zero _), aux_sym_2926, aux_sym_2926, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_zero]
    exact congrArg _ (funext fun _ => D.sp)
  · have := fun j : κ => D.aux_sym_5811.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0
    simp only [add_zero] at this
    exact ⟨continuous_finsetProd _ fun j _ => (this j).1, fun p q =>
      Differentiable.fun_finsetProd fun j _ => (this j).2 p q⟩
  · simp only [div_eq_inv_mul, ← neg_mul_comm, aux_lem_14433, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (D.aux_sym_5811.2 _ ((aux_sym_7358 v).1 aux_sym_6589 j) fun i => y (i, j)).trans (by
      rw [neg_div, div_eq_inv_mul, ← neg_mul])
  · rw [prod_of_complex_lem_6, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law fun i => m (i, j)) _
  have h1 : ∀ j (z : ι × κ → ℂ), ∃ c : ℂ, (fun y => f fun p => if p.2 = j then y p.1 else z p) = c • Θ := fun j z => by
    have o : ∀ v y : ι → ℂ, aux_sym_165 (aux_sym_2926 κ Ω) (fun p => if p.2 = j then v p.1 else 0)
        (fun p => if p.2 = j then y p.1 else z p) = aux_sym_165 Ω v y := fun v y => by
      rw [sum_eq_lem_702, Finset.sum_eq_single j (fun l _ h => by simp only [if_neg h]; exact aux_eq_zero_lem_1988 _ _) (by simp)]
      simp
    have a : ∀ v y : ι → ℂ, (fun p : ι × κ => if p.2 = j then (y + v) p.1 else z p) =
        (fun p => if p.2 = j then y p.1 else z p) + fun p => if p.2 = j then v p.1 else 0 := fun v y =>
      funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
    refine D.uniq _ ⟨?_, fun v aux_sym_6589 y => ?_⟩ fun m => iff_of_complex_lem_82.2 fun y => ?_
    · convert hf.1.comp (LinearMap.pi fun p : ι × κ => if p.2 = j then LinearMap.proj p.1 else 0)
        (fun p => if p.2 = j then 0 else z p) using 3
      ext p
      simp only [Pi.add_apply, LinearMap.pi_apply]
      split_ifs <;> simp
    · simp only [a, ← o]
      refine hf.2 _ ((aux_sym_7358 _).2 fun l => ?_) _
      by_cases h : l = j
      · simpa only [if_pos h] using aux_sym_6589
      · simp only [if_neg h]
        exact (mulVec_zero _).trans (smul_zero _).symm
    · have := iff_of_complex_lem_82.1 (hl fun p => if p.2 = j then m p.1 else 0) fun p => if p.2 = j then y p.1 else z p
      rw [show aux_sym_7755 (fun p : ι × κ => if p.2 = j then m p.1 else 0) = fun p => if p.2 = j then aux_sym_7755 m p.1 else 0 from
        funext fun p => by simp [aux_eq_lem_4516], o, ← a, Finset.prod_eq_single j (fun l _ h => by
          simp only [if_neg h]; exact D.aux_lem_30418) (by simp)] at this
      simpa only [if_true] using this
  have h2 : ∀ (s : Finset κ) z, f z * Θ y₀ ^ s.card =
      (∏ j ∈ s, Θ fun i => z (i, j)) * f fun p => if p.2 ∈ s then y₀ p.1 else z p := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := h1 j fun p => if p.2 ∈ s then y₀ p.1 else z p
      have e1 : (f fun p => if p.2 ∈ s then y₀ p.1 else z p) = c * Θ fun i => z (i, j) :=
        (congrArg f (funext fun p => by
          by_cases h : p.2 = j
          · subst h; simp [hj]
          · simp [h])).trans (congrFun hc _)
      have e2 : (f fun p => if p.2 ∈ insert j s then y₀ p.1 else z p) = c * Θ y₀ :=
        (congrArg f (funext fun p => by by_cases h : p.2 = j <;> simp [h])).trans (congrFun hc _)
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ, ← mul_assoc, ih, e1, e2]
      ring
  exact ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card κ, funext fun z => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy), mul_comm _ (∏ _, _)]
    simpa using h2 Finset.univ z⟩

theorem aux_lem_30529 {g : ℕ} (τ : aux_sym_3628 g) (N : ℕ) (a : aux_sym_6975 g → ℤ) (y : aux_sym_6975 g → ℝ) :
    aux_sym_2859.aux_sym_1065 (-Matrix.J (Fin g) ℤ) (aux_sym_2859.aux_sym_53 N a) (aux_sym_7320.auxDef_4665 τ) y =
      L (Matrix.J (Fin g) ℤ) ((N : ℂ)⁻¹ • aux_sym_7755 a) (auxDef_12410 τ) (aux_decl_24 y) := by
  rw [aux_sym_2859.aux_sym_1065, AuxNs6879.eq_of_matrix_complex_lem, aux_sym_7320.aux_eq_lem_7025, show (N : ℂ)⁻¹ • aux_sym_7755 a = aux_decl_24 (aux_sym_2859.aux_sym_53 N a) from funext fun i => by
    simp [aux_decl_24, aux_sym_2859.aux_sym_53, aux_eq_lem_4516, div_eq_inv_mul], show aux_decl_24 (y + aux_sym_2859.aux_sym_53 N a) = aux_decl_24 y + aux_decl_24 (aux_sym_2859.aux_sym_53 N a) from
      funext fun i => ofReal_add _ _, aux_sym_2859.aux_sym_2758, ex]
  generalize Matrix.J (Fin g) ℤ = E
  congr 3
  simp [aux_sym_2859.aux_sym_165, aux_sym_165, dotProduct, mulVec, aux_decl_24, eq_of_matrix_lem_860, -Fintype.sum_sum_type]

theorem aux_lem_17798 (A : Matrix ι ι ℤ) (D : ℕ) (y : ι → ℝ) :
    aux_decl_24 ((D : ℝ)⁻¹ • aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 A) *ᵥ y) = (D : ℂ)⁻¹ • aux_sym_9701 A *ᵥ aux_decl_24 y := funext fun i => by
  simp [aux_decl_24, aux_sym_2859.aux_sym_4062, aux_sym_2859.aux_sym_3395, mulVec, dotProduct, eq_of_matrix_lem_860]

theorem aux_sym_10871 (l1 : AuxNs382) : aux_sym_6067 := by
  have q : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ), aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 A) = aux_sym_1372 A := fun A =>
    Matrix.ext fun i j => Rat.cast_intCast _
  refine ⟨fun g A D hD hA τ hτ τ' hτ' aux_sym_5952 => ?_, fun g τ hτ κ _ _ A D ⟨hD, hA, aux_sym_5952⟩ => ?_⟩
  · obtain ⟨s, s0, H⟩ := aux_sym_369 (aux_sym_3970 l1 hτ) (aux_sym_3970 l1 hτ') hD hA (q A ▸ aux_sym_5952)
    obtain ⟨n, x, e⟩ := H 1 one_pos 0
    refine ⟨s, n, x, s0, fun y => ?_⟩
    have := e (aux_decl_24 y)
    rw [map_zero, smul_zero, eq_of_matrix_complex_lem_135, ← aux_lem_17798, ← aux_sym_7320.aux_eq_lem_7025, mul_one] at this
    refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [aux_lem_30529, aux_sym_2832.aux_sym_2758, ex]
    congr 4
    push_cast
    ring
  · have n : ∀ {R : Type} [CommRing R] (X : AuxNs196 g R), aux_sym_2926 κ (-X) = -aux_sym_2926 κ X := fun X => blockDiagonal_neg fun _ => X
    replace aux_sym_5952 : aux_sym_2926 κ (-aux_sym_822 τ) * _ = _ * aux_sym_2926 κ (-aux_sym_822 τ) := aux_sym_5952
    rw [n, mul_neg, neg_mul, smul_neg, neg_inj] at hA
    rw [n, mul_neg, neg_mul, neg_inj, q] at aux_sym_5952
    obtain ⟨s, s0, H⟩ := aux_sym_369 (pow (aux_sym_3970 l1 hτ)) (pow (aux_sym_3970 l1 hτ)) hD hA aux_sym_5952.symm
    refine ⟨s, s0, fun M hM c => ?_⟩
    obtain ⟨n, x, e⟩ := H M hM c
    refine ⟨fun m => ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)), x, fun m => by
      rw [← zpow_natCast, ← eq_of_complex_lem_256, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by positivity)),
        aux_lem_5761], fun y => ?_⟩
    have := e (aux_decl_24 y)
    simp only [← aux_lem_17798, prod_of_complex_lem_6] at this
    simp only [aux_lem_30529]
    exact this

end aux_sym_2832.aux_sym_2594.I
