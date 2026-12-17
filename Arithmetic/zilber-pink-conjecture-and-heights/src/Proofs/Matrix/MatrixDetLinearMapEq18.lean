import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.Matrix.MatrixDetRingHomNeZero5
import Proofs.General.AuxLemmas1610

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.AuxNs5249 AuxNs6218
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_9036)
open aux_sym_2832 (aux_sym_6869 aux_sym_267 aux_sym_241 auxDef_11792)
section
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ x : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
theorem aux_sym_10918 (a : AuxStruct182) (o : AuxNs49 D ℂ *ᵥ x = 0) : ∃ S, aux_sym_4416 e x = aux_sym_241 0 0 (aux_sym_5049 e x) S := by
  obtain ⟨v, S, h⟩ := aux_decl_137 e a.l.aux_sym_1008 (aux_sym_341 x)
  obtain ⟨S', h'⟩ := aux_decl_48 e a.l.aux_sym_1008 (aux_sym_1112 x)
  have : aux_sym_4416 e x = aux_sym_241 0 0 v (S + S') := by
    conv_lhs => rw [← aux_decl_456 (D := D) x, o, zero_add, map_add, h, h', eq_of_complex_lem_1066 _ _ _ _ a.l.aux_sym_1008]
    simp
  exact ⟨_, eq_of_complex_lem_316 e this ▸ this⟩
theorem det_linear_map_of_matrix_lem_2 {q d : ℕ} (ε : Fin r → Fin q) (M : auxDef_11792) {lam : aux_sym_3628 (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
    {aux_sym_1951 : aux_sym_3583 g ℂ →ₗ[ℂ] Fin q → aux_sym_3583 n ℂ} (hm : ∀ b, (∀ t, aux_sym_1951 b t ∈ G D ℂ 1) ∧
      aux_sym_139 e ε (aux_sym_1951 b) = fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : aux_sym_3628 (g + r)) {Γ : aux_sym_5046 n ℂ} {δ : aux_sym_5046 B.D.n ℂ} {γ : AuxNs196 g ℂ} (ha : aux_sym_3042 ℂ e.α * Γ = δ * aux_sym_3042 ℂ e.α)
    (hr : ∀ x ∈ G D ℂ 1, ∃ S, aux_sym_4416 e (Γ *ᵥ x) = aux_sym_241 0 0 (γ * aux_sym_5049 e x) S) (h2 : ∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) :
    LinearMap.det (aux_sym_8611 e ε lam (K * aux_sym_3042 ℂ e.α) T ∘ₗ aux_decl_406 q Γ ∘ₗ auxDef C₁ aux_sym_1951) =
      (K * δ * (aux_sym_3042 ℂ e.α * C₁)).det ^ q * (aux_sym_9036 (aux_sym_2832.aux_sym_358 T) * γ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g)).det := by
  rw [det_eq_lem_16 _ (aux_decl_406 q (K * δ * (aux_sym_3042 ℂ e.α * C₁))), det_eq_lem_33, det_eq_lem_16 _ (toLin' (aux_sym_9036 (aux_sym_2832.aux_sym_358 T) * γ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (aux_sym_3583 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (aux_sym_1951 0 t + c t)))) = c t
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, h2 _ (c t).2, hl]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (aux_sym_1951 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S aux_sym_6589 using fun t => aux_decl_137 e M ((hm b).1 t)
    choose S' hS using fun t => aux_decl_48 e M (c t).2
    choose S'' hT using fun t => hr _ ((hm b).1 t)
    rw [← mulVec_mulVec, ← (hm b).2, sum_eq_of_matrix_complex_lem_15 e ε aux_sym_6589]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, aux_sym_8968, mulVec_add, h2 _ (c _).2, map_add, hT, hS, eq_of_complex_lem_1066 _ _ _ _ M, add_zero, add_zero, add_zero, aux_eq_lem_6114,
      Matrix.mul_assoc, eq_of_complex_lem_316 e (aux_sym_6589 _)]
  · refine fun x y => funext fun t => ?_
    change (K * aux_sym_3042 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (aux_sym_1951 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, complex_eq_zero_lem_31 e ((hm _).1 _), complex_eq_zero_lem_31 e (y.2 t).2, mulVec_zero, add_zero]
end

theorem aux_sym_2804 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1524 : auxDef_11238) : AuxNs6120 := fun n D μ₀ h₀ g r B 𝔲 e => by
  obtain ⟨aux_sym_1090, M2, aux_sym_7414, aux_sym_9823, l1, aux_sym_1247, hc⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨a.l.aux_sym_1008, a.l.fld_164, a.l.fld_558, a.l.aux_sym_8447, a.G.f.fld_267, a.G.f.fld_1768, x.hc⟩
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), (0 < q ∧ q ≤ r + 1) ∧ Function.Injective ε ∧
      ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, ⟨one_pos, le_rfl⟩, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, ⟨r.succ_pos, Nat.le_succ _⟩, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, c₀, c0, -, ⟨C, hC⟩, fr⟩ := x.aux_sym_4794 B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := matrix_complex_eq_lem_36 e
  obtain ⟨aux_sym_1951, hm⟩ := linear_map_complex_eq_lem_4 e ε hε
  obtain ⟨lam, hl⟩ := aux_lem_29281 e aux_sym_1090
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (aux_sym_6671.aux_sym_3558 B.D.L B.D.y₀)) ℂ) (δ δ' : aux_sym_5046 B.D.n ℂ), δᵀ * aux_sym_9261 B.D.L ℂ * δ = aux_sym_9261 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * aux_sym_9261 B.D.L ℂ * δ * (aux_sym_3042 ℂ e.α * (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : aux_sym_9261 B.D.L ℂ * δ = δ'ᵀ * aux_sym_9261 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (aux_sym_3042 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_7 B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * AuxStruct23.aux_sym_304 B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : AuxStruct23.aux_sym_304 B.D B₀ y = AuxStruct23.aux_sym_304 B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ aux_sym_94 D μ₀, LinearMap.det (aux_sym_8611 e ε lam ((AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ).2)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α) (e.σ μ).1 ∘ₗ
      auxDef (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)) aux_sym_1951) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (auxDef _ _), show LinearMap.id = aux_decl_406 q (1 : aux_sym_5046 n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, det_linear_map_of_matrix_lem e ε aux_sym_1090 hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, aux_sym_6869]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (aux_sym_3351 e h).2.1, aux_sym_9036]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : AuxNs564 D μ₀ μ F) => det_linear_map_eq_lem_3 (aux_decl_406 q (of F)ᵀ) _ _ (fun p =>
    (aux_eq_lem_9693 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨aux_decl_406 q R p, funext fun t => by rw [eq_of_matrix_complex_lem_34, eq_of_matrix_complex_lem_34, mulVec_mulVec, a, one_mulVec]⟩)
    (complex_iff_lem_12 e ε aux_sym_1090 hl aux_sym_9823 l1 hc aux_sym_1524 h₀ hs f (fr _ (aux_sym_3351 e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  obtain ⟨κ⟩ := let ⟨_, l, _⟩ := (aux_lem_16291 a x aux_sym_1524 n D μ₀ h₀ g r B 𝔲 e _ (mem_connectedComponentIn h₀)).2; (A _ _ l).1
  obtain ⟨s, ev⟩ := aux_sym_5331 (κ := Fin n × Fin (aux_sym_3558 D μ₀))
    { toFun c := aux_decl_406 q (of fun i j => c (i, j))ᵀ ∘ₗ auxDef (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)) aux_sym_1951 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, aux_sym_8367 s F = LinearMap.det (aux_decl_406 q Fᵀ ∘ₗ auxDef (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)) aux_sym_1951 ∘ₗ κ.toLinearMap) := fun _ => ev _
  choose c k using fun μ F f => (A μ F f).2 κ
  have h1 : ∀ μ F f, 1 = c μ F f * aux_sym_8367 s (of F) := fun μ F f => ((d0 μ f.1).symm.trans (k μ F f LinearMap.id)).trans (by rw [ev]; rfl)
  have key : ∀ μ F, AuxNs564 D μ₀ μ F → ∀ (Γ : aux_sym_5046 n ℂ) (δ δ' : aux_sym_5046 B.D.n ℂ) (γ : AuxNs196 g ℂ), aux_sym_3042 ℂ e.α * Γ = δ * aux_sym_3042 ℂ e.α → δ * δ' = 1 → aux_sym_10576 B.D.L δ →
      (∀ x ∈ G D ℂ 1, ∃ S, aux_sym_4416 e (Γ *ᵥ x) = aux_sym_2832.aux_sym_241 0 0 (γ * aux_sym_5049 e x) S) → (∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) → aux_sym_8367 s (Γᵀ * of F) =
        (C * (δ' * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ).2)).det ^ q * (aux_sym_9036 (aux_sym_2832.aux_sym_358 (e.σ μ).1) * γ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g)).det * aux_sym_8367 s (of F) :=
    fun μ F f Γ δ δ' γ ha i hδ hr h2 => by
      have h2 := (det_linear_map_of_matrix_lem_2 e ε aux_sym_1090 hl hm _ _ _ ha hr h2).symm.trans (k μ F f (aux_decl_406 q Γ))
      rw [← LinearMap.comp_assoc, ← aux_lem_31598, ← transpose_transpose Γ, ← transpose_mul, ← ev, top _ _ _ (hδ.aux_sym_9261 i) i] at h2
      exact (fun (a b c X : ℂ) (u : 1 = c * a) (v : X = c * b) => show b = X * a by linear_combination b * u - a * v) _ _ _ _ (h1 μ F f) h2
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, aux_lem_31598, LinearMap.comp_assoc, LinearMap.det_comp, det_eq_lem_33, det_transpose],
    fun μ F f z => by simpa [z] using h1 μ F f, fun μ F f => ?_, fun μ F f t m => ?_, fun μ F f => ?_⟩
  · rintro γ β' δ aux_sym_6129 hδ ha hr μ' h' (rfl : μ = aux_sym_7426 ℂ γ *ᵥ μ')
    replace h1 := h1 _ F f
    replace k := k _ F f
    generalize c _ F f = c at h1 k
    obtain ⟨aux_sym_1403, ha, γ₀, b₀, hr, h4⟩ := aux_sym_8472 e M2 aux_sym_7414 aux_sym_9823 aux_sym_1247 aux_sym_6129 hδ ha hr h'
    have h2 := (det_linear_map_of_matrix_lem e ε aux_sym_1090 hl hm _ _ _ ha hr).symm.trans (k (aux_decl_406 q (aux_sym_7426 ℂ γ)))
    rw [← LinearMap.comp_assoc, ← aux_lem_31598, ← transpose_transpose (aux_sym_7426 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
      top _ _ _ (aux_eq_lem_15457 hδ) (aux_eq_lem_10532 δ).1, aux_sym_1403] at h2
    have my := (aux_sym_3351 e h').2.1
    have h_step_470 : aux_sym_47 δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
    obtain ⟨-, u, -, b, du⟩ := (fr _ h_step_470).2.2.2.2.2 (aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2 :) ⟨h_step_470, by
      change (ad B.D.L ℝ (aux_sym_47 δ (e.σ μ').2)).map ofReal * (aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2) = I • (aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2)
      rw [← complex_eq_lem_106, aux_eq_lem_8134, ← Matrix.mul_assoc, ← aux_eq_lem_13218 hδ, Matrix.mul_assoc, complex_eq_lem_106, ← Matrix.mul_smul]
      exact congrArg _ (fr _ my).1.2.1,
      (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (aux_eq_lem_10532 δ).1)).trans (fr _ my).1.2.2⟩
    replace b : aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2 = AuxStruct23.aux_sym_304 B.D B₀ (aux_sym_47 δ (e.σ μ').2) * u := b
    have h3 : (C * (aux_sym_7426 ℂ δ⁻¹ * AuxStruct23.aux_sym_304 B.D B₀ (aux_sym_47 δ (e.σ μ').2))).det * B.D.aux_sym_9256 (aux_sym_7426 ℂ δ) (e.σ μ').2 = 1 := by
      rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (aux_sym_7426 ℂ δ⁻¹), (aux_eq_lem_10532 δ).2,
        Matrix.one_mul, d1 _ my]
    have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
      fun s s' c X j m t h1 h2 h3 h4 => by
        have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
        linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
    exact ⟨aux_sym_1403, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  · rw [key μ F f _ 1 1 1 (by rw [Matrix.mul_add, complex_eq_lem_326, complex_eq_zero_lem_31 e (k := 1) m, aux_eq_zero_lem_1359]; simp) (one_mul _) (fun _ => by simp)
      (fun x u => by rw [add_mulVec, one_mulVec, aux_sym_2068 m u, add_zero, Matrix.one_mul]; exact aux_sym_10918 e a (aux_lem_15571 u).1)
      (fun x u => by rw [add_mulVec, one_mulVec, aux_sym_6960 m u, add_zero]), Matrix.one_mul, d1 _ (aux_sym_3351 e f.1).2.1, aux_sym_9036]
    simp [fromCols_mul_fromRows]
  rintro A h μ' h' (rfl : μ = aux_sym_267 A *ᵥ μ')
  obtain ⟨δ, δ', ha, i, hδ, re⟩ := aux_sym_310 e h₀ h
  obtain ⟨γ, g1, g2, aux_sym_8244⟩ := aux_sym_9676 e a (aux_sym_10918 e a) h₀ h
  have my := (aux_sym_3351 e h').2.1
  have h_step_470 := (aux_sym_3351 e f.1).2.1
  have aux_sym_5223 : aux_sym_135 (e.σ (aux_sym_267 A *ᵥ μ')).2 = δ *ᵥ aux_sym_135 (e.σ μ').2 := by
    rw [((e.pt _ _).1 ⟨f.1, rfl⟩).2.1, ((e.pt _ _).1 ⟨h', rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (I • · *ᵥ μ') ha
  have m := det_norm_eq_lem_2 l1 (τ := aux_sym_2832.aux_sym_358 (e.σ (aux_sym_267 A *ᵥ μ')).1) (τ' := aux_sym_2832.aux_sym_358 (e.σ μ').1) (aux_sym_3351 e f.1).1.2 (aux_sym_3351 e h').1.2 g1 (aux_sym_8244 _ h')
  erw [key _ F f (aux_sym_267 A) δ δ' (aux_sym_267 γ) ha i hδ (fun x u => g2 x (aux_lem_15571 u).1 ▸ aux_sym_10918 e a (aux_sym_8999 h₀ h (aux_lem_15571 u).1)) fun _ => S.aux_sym_10901 h.2.2.1]
  generalize (e.σ (aux_sym_267 A *ᵥ μ')) = z at *
  obtain ⟨-, u, -, b, -⟩ := (fr _ h_step_470).2.2.2.2.2 (δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2 :) ⟨h_step_470, by
    change (ad B.D.L ℝ z.2).map ofReal * (δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2) = I • (δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2)
    rw [← complex_eq_lem_106, aux_sym_5223, ← Matrix.mul_assoc, ← hδ, Matrix.mul_assoc, complex_eq_lem_106, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)).trans (fr _ my).1.2.2⟩
  replace b : δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2 = AuxStruct23.aux_sym_304 B.D B₀ z.2 * u := b
  have h3 : ‖(C * (δ' * AuxStruct23.aux_sym_304 B.D B₀ z.2)).det‖ * ‖u.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc δ', mul_eq_one_comm.1 i,
      Matrix.one_mul, d1 _ my, norm_one]
  have h4 : aux_sym_10665.aux_decl_156 B.D (e.σ μ').2 = ‖u.det‖ ^ 2 * aux_sym_10665.aux_decl_156 B.D z.2 := mul_left_cancel₀ c0.ne' (by
    rw [mul_left_comm, ← (fr _ my).2.2.2.1, ← (fr _ h_step_470).2.2.2.1]
    conv_lhs => rw [← hδ.aux_sym_9261 i]
    rw [← re, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc _ δ, b, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    ring)
  rw [h4, aux_sym_5730, aux_sym_5730, ← m, norm_mul, norm_mul, norm_pow]
  exact (fun (X m S Y U γ : ℝ) (h : (X * U) ^ (2 * q) = 1) => show (X ^ q * m * S) ^ 2 * (Y * (U ^ 2 * γ) ^ q) = S ^ 2 * (m ^ 2 * Y * γ ^ q) by
    linear_combination (m ^ 2 * S ^ 2 * Y * γ ^ q) * h) _ _ _ _ _ _ (by rw [h3, one_pow])
end AuxNs5875.AuxNs399
