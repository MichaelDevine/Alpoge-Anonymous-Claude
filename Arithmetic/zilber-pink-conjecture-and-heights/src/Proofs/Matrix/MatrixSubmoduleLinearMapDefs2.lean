import Proofs.Matrix.MatrixSubmoduleLinearMapEq3
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure aux_sym_2482 (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : AuxNs781 Ω
  sq : J * J = -1
  sp : Jᵀ * aux_sym_1372 Ω + aux_sym_1372 Ω * J = 0
  aux_sym_6061 : ∀ m, χ m * χ m = 1
  aux_sym_5811 : Θ ∈ aux_decl_241 Ω J
  law : ∀ m, L Ω (aux_sym_7755 m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ aux_decl_241 Ω J, (∀ m, L Ω (aux_sym_7755 m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem AuxNs781.self (h : AuxNs781 Ω) (x : ι → ℂ) : aux_sym_165 Ω x x = 0 := by linear_combination (1 / 2) * h.aux_lem_290 x x
theorem iff_of_complex_lem_82 {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (aux_sym_165 Ω x y / 2) * f y := by
  have key : ∀ y, ex (aux_sym_165 Ω x y / 2) * ex (-aux_sym_165 Ω x y / 2) = 1 := fun y => by
    rw [← aux_lem_32162, ← aux_eq_lem_5043]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [eq_of_matrix_complex_lem, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (aux_sym_165 Ω x y / 2) * this - f (y + x) * key y
  · simp only [eq_of_matrix_complex_lem, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem eq_of_complex_lem_667 (aux_sym_5952 : J * J = -1) (q : ι → ℂ) : aux_sym_267 J *ᵥ (aux_sym_267 J *ᵥ q + I • q) = I • (aux_sym_267 J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, aux_sym_5952, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace aux_sym_2482
variable (D : aux_sym_2482 Ω χ J Θ)
include D
theorem aux_eq_lem_7460 (m m' : ι → ℤ) : χ m * χ m' = ex (aux_sym_165 Ω (aux_sym_7755 m) (aux_sym_7755 m') / 2) * χ (m + m') := by
  have := eq_of_matrix_complex_lem_171 D.form (aux_sym_7755 m) (aux_sym_7755 m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem aux_eq_lem_14586 (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.aux_eq_lem_7460 m m
  rw [D.aux_sym_6061, D.form.self, zero_div, aux_eq_lem_5043, one_mul] at this; exact this.symm
theorem aux_lem_30418 : χ 0 = 1 := by simpa using D.aux_eq_lem_14586 0
theorem aux_eq_lem_1977 (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.aux_eq_lem_7460 m (m' + m')
  obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 Ω (aux_mem_lem_2402 m) (aux_mem_lem_2402 m')
  rw [D.aux_eq_lem_14586, map_add, aux_eq_lem_13934, hn, add_self_div_two, aux_lem_5761] at this
  simpa using this.symm
theorem eq_of_complex_lem_723 (m : ι → ℤ) (y : ι → ℂ) : Θ (y + aux_sym_7755 m) = χ m * ex (aux_sym_165 Ω (aux_sym_7755 m) y / 2) * Θ y := iff_of_complex_lem_82.1 (D.law m) y
theorem aux_decl_825 {v : ι → ℂ} (aux_sym_6589 : v ∈ aux_sym_1357 ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (aux_sym_165 Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := aux_sym_6589
  rw [two_smul, ← map_add, D.eq_of_complex_lem_723, D.aux_eq_lem_14586, map_add, aux_eq_lem_9143, add_self_div_two, one_mul]
theorem aux_sym_5201 {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ aux_sym_1357 ι) (aux_sym_6589 : v ∈ aux_sym_1357 ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 Ω aux_sym_6589 hy
  rw [mul_smul, D.aux_decl_825 (complex_mem_lem_73 N aux_sym_6589), aux_eq_lem_3684, ← aux_eq_lem_3091, hn, aux_lem_5761, one_mul]
theorem norm_eq_of_complex_lem_34 {y v : ι → ℂ} (hy : aux_sym_5734 y) (aux_sym_6589 : v ∈ aux_sym_1357 ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := eq_zero_of_matrix_complex_lem_14 Ω (of_complex_lem_716 aux_sym_6589).aux_sym_74 hy
  obtain ⟨m, rfl⟩ := aux_sym_6589
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.aux_sym_6061 m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.eq_of_complex_lem_723, norm_mul, norm_mul, h2, aux_lem_1349]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, aux_sym_5734 r ∧ aux_sym_267 J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨aux_decl_24 ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, aux_lem_20546 _, eq_of_complex_lem_667 D.sq (aux_decl_24 fun i => (y i).im), ?_⟩
  rw [eq_of_matrix_lem_619]; ext i; apply Complex.ext <;> simp [aux_decl_24]

theorem eq_of_complex_norm_lem_2 {p : ι → ℂ} (hp : aux_sym_5734 p) (h : ∀ y, aux_sym_3382 y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.aux_sym_5811.1.1
  have hf := mem_of_matrix_complex_lem_19 D.form D.aux_sym_5811 p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, aux_sym_6589, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := of_complex_lem_91 (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v aux_sym_6589, D.aux_sym_5811.2 v aux_sym_6589, norm_mul, norm_mul, hfd, eq_of_matrix_complex_lem, norm_mul, this, aux_lem_1349 (-aux_sym_165 Ω p r / 2)]
    simp [eq_zero_of_matrix_complex_lem_14 Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.aux_sym_5811.1.2 y q
    have aux_sym_8036 : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (aux_sym_8036.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (aux_sym_8036.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, aux_sym_8036] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, eq_of_matrix_complex_lem, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (aux_sym_7755 m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.aux_sym_6061 m)
  rw [hfd, eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, add_right_comm, D.eq_of_complex_lem_723, D.eq_of_complex_lem_723] at h5
  obtain ⟨n, hn⟩ := aux_eq_lem_10596 (a := -aux_sym_165 Ω p (y + aux_sym_7755 m) / 2 + aux_sym_165 Ω (aux_sym_7755 m) (y + p) / 2)
    (b := -aux_sym_165 Ω p y / 2 + aux_sym_165 Ω (aux_sym_7755 m) y / 2) (by
      rw [aux_lem_32162, aux_lem_32162]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have aux_sym_10106 : aux_sym_165 Ω p (aux_sym_7755 m) = p i := by
    rw [← eq_of_matrix_lem_315, D.form.aux_decl_343]; simp [dotProduct, aux_eq_lem_4516, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [aux_eq_lem_13934] at hn
  push_cast; linear_combination -hn - aux_sym_10106 + (1 / 2) * D.form.aux_lem_290 p (aux_sym_7755 m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ aux_decl_241 Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (aux_sym_7755 (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, aux_sym_3382 x ∧ h = L Ω x f} := by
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
  have hxq : aux_sym_3382 x := ((of_complex_lem_716 (aux_mem_lem_2402 _)).aux_decl_448 (NeZero.pos e)).mul _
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
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, eq_of_matrix_complex_lem_171 D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (of_complex_lem_716 (aux_mem_lem_2402 _)), rfl⟩)))
end aux_sym_2482

theorem eq_of_complex_lem_372 (x y : ι ⊕ ι → ℂ) :
    aux_sym_165 (fromBlocks Ω 0 0 Ω) x y = aux_sym_165 Ω (x ∘ .inl) (y ∘ .inl) + aux_sym_165 Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [aux_sym_165, dotProduct, mulVec, eq_of_matrix_lem_860]
theorem iff_of_complex_lem_39 (v : ι ⊕ ι → ℂ) : aux_sym_267 (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    aux_sym_267 J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ aux_sym_267 J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, eq_of_matrix_lem_385]
theorem aux_sym_2482.aux_decl_100 (D : aux_sym_2482 Ω χ J Θ) : aux_sym_2482 (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have h_step_37784 : aux_sym_1372 (fromBlocks Ω 0 0 Ω) = fromBlocks (aux_sym_1372 Ω) 0 0 (aux_sym_1372 Ω) := by
    ext (i | i) (j | j) <;> simp [eq_of_matrix_lem_579]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v aux_sym_6589 y => ?_⟩, fun m => iff_of_complex_lem_82.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.aux_sym_3752, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [h_step_37784, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.aux_sym_6061 (m ∘ .inl) + D.aux_sym_6061 (m ∘ .inr)
  · have := (D.aux_sym_5811.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.aux_sym_5811.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (iff_of_complex_lem_39 v).1 aux_sym_6589
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.aux_sym_5811.2 _ h1, D.aux_sym_5811.2 _ h2, eq_of_complex_lem_372, neg_add, add_div, aux_lem_32162]; ring
  · change Θ (y ∘ .inl + aux_sym_7755 (m ∘ .inl)) * Θ (y ∘ .inr + aux_sym_7755 (m ∘ .inr)) = _
    rw [D.eq_of_complex_lem_723, D.eq_of_complex_lem_723, eq_of_complex_lem_372, add_div, aux_lem_32162]
    change _ = _ * (ex (aux_sym_165 Ω (aux_sym_7755 (m ∘ .inl)) _ / 2) * ex (aux_sym_165 Ω (aux_sym_7755 (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v aux_sym_6589 y => ?_⟩ fun m => iff_of_complex_lem_82.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((iff_of_complex_lem_39 _).2 ⟨aux_sym_6589, by simp⟩) (Sum.elim y z)
        rw [eq_of_complex_lem_372] at this
        simpa [aux_eq_zero_lem_1988, ← Sum.elim_add_add] using this
      · have := iff_of_complex_lem_82.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : aux_sym_7755 (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (aux_sym_7755 m) 0 := by ext (i | i) <;> simp [aux_eq_lem_4516]
        rw [h, eq_of_complex_lem_372] at this
        simpa [aux_eq_zero_lem_1988, ← Sum.elim_add_add, D.aux_lem_30418] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v aux_sym_6589 y => ?_⟩ fun m => iff_of_complex_lem_82.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((iff_of_complex_lem_39 _).2 ⟨by simp, aux_sym_6589⟩) (Sum.elim y₀ y)
        rw [eq_of_complex_lem_372] at this
        simpa [aux_eq_zero_lem_1988, ← Sum.elim_add_add] using this
      · have := iff_of_complex_lem_82.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : aux_sym_7755 (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (aux_sym_7755 m) := by ext (i | i) <;> simp [aux_eq_lem_4516]
        rw [h, eq_of_complex_lem_372] at this
        simpa [aux_eq_zero_lem_1988, ← Sum.elim_add_add, D.aux_lem_30418] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end aux_sym_9078.AuxNs6879
