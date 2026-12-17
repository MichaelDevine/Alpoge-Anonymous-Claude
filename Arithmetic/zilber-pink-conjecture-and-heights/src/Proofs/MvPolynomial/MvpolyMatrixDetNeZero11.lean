import Proofs.Matrix.MatrixSubmoduleLinearMap124

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs5249
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs6218
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_9036 aux_sym_1179)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_8656 AuxNs4330 auxDef_11792 auxDef_12460 auxDef_13014 auxDef_11251 aux_sym_7858 aux_sym_267)
variable {n g r k : ℕ} {D : aux_sym_2482 n} {μ₀ μ x y s s' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)

section
variable (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D)
include aux_sym_1524 h₀
theorem det_complex_ne_zero_lem_3 {F F' : aux_sym_2504 D μ₀} (f : AuxNs564 D μ₀ μ F) (f' : AuxNs564 D μ₀ μ F') :
    ∃ u : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u := by
  have k : ∀ {F F' : aux_sym_2504 D μ₀}, AuxNs564 D μ₀ μ F → AuxNs564 D μ₀ μ F' → ∃ (R : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) ℂ) (u : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ),
      (of F)ᵀ * R = 1 ∧ of F' = of F * u := fun {F F'} f f' => by
    obtain ⟨R, a⟩ := aux_eq_lem_9693 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)
    refine ⟨R, ((of F')ᵀ * R)ᵀ, a, transpose_injective (aux_eq_lem_4159 fun x => ?_)⟩
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, complex_iff_lem_46 aux_sym_1524 h₀ f',
      ← complex_iff_lem_46 aux_sym_1524 h₀ f, mulVec_sub, mulVec_mulVec ((of F)ᵀ *ᵥ x), a, one_mulVec, sub_self]
  obtain ⟨R, u, a, b⟩ := k f f'
  obtain ⟨-, u', -, b'⟩ := k f' f
  replace a := congrArg transpose a
  rw [transpose_mul, transpose_transpose, transpose_one] at a
  exact ⟨u, (isUnit_det_of_right_inverse (B := u') (by
    rw [← one_mul u, ← a, Matrix.mul_assoc Rᵀ, ← b, Matrix.mul_assoc, ← b'])).ne_zero, b⟩
theorem aux_lem_5061 (h : μ ∈ aux_sym_94 D μ₀) : ∃ F, AuxNs564 D μ₀ μ F := by
  have : Module.finrank ℂ (LinearMap.ker (ad D.L ℂ μ + 1)ᵀ.mulVecLin) = aux_sym_3558 D μ₀ := by
    have a := (ad D.L ℂ μ + 1)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have b := aux_sym_332 aux_sym_1524 h₀ h
    rw [← rank_transpose] at b
    rw [Module.finrank_fin_fun] at a
    unfold rank at b
    omega
  let b := Module.finBasisOfFinrankEq ℂ _ this
  refine ⟨fun i j => (b j).1 i, h, Matrix.ext fun i j => eq_neg_of_add_eq_zero_left ?_, (rank_transpose _).symm.trans
    ((LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _))⟩
  have : ∀ z, (ad D.L ℂ μ + 1)ᵀ *ᵥ z = 0 → (ad D.L ℂ μ)ᵀ *ᵥ z + z = 0 := fun z a => by
    rwa [transpose_add, transpose_one, add_mulVec, one_mulVec] at a
  exact congrFun (this _ (b j).2) i
theorem mvpoly_matrix_eq_lem_17 (aux_sym_9823 : auxDef_11251) (hc : Lie.aux_sym_8163) (aux_sym_4794 : AuxStruct23.auxDef_9268) (h : μ ∈ aux_sym_94 D μ₀) :
    ∃ L : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) (MvPolynomial (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n) ℂ),
      AuxNs564 D μ₀ μ (L.map (MvPolynomial.eval (aux_decl_368 (e.σ μ))) :) ∧ ∀ ν ∈ aux_sym_94 D μ₀,
        (ad D.L ℂ ν)ᵀ * L.map (MvPolynomial.eval (aux_decl_368 (e.σ ν))) = -L.map (MvPolynomial.eval (aux_decl_368 (e.σ ν))) := by
  obtain ⟨B₀, _, _, _, -, -, -, fr⟩ := aux_sym_4794 B.D
  obtain ⟨F, f⟩ := aux_lem_5061 aux_sym_1524 h₀ h
  let T := fun c : aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ => (of fun i j => c (.inl (i, j)) : aux_sym_3628 (g + r))
  let N := fun c : aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ => fromRows ((B.D.e2 (c ∘ .inr) * of B₀)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α)
    (of fun (p : aux_sym_2832.AuxNs119 (g + r)) a => Y e (T c) (Pi.single a 1) p.1 p.2)
  have ap : ∀ ν x, N (aux_decl_368 (e.σ ν)) *ᵥ x = Sum.elim (((AuxStruct23.aux_sym_304 B.D B₀ (e.σ ν).2)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α) *ᵥ x)
      fun p => Y e (e.σ ν).1 x p.1 p.2 := fun ν x => (fromRows_mulVec _ _ _).trans (congrArg _ (funext fun p => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  have n0 : ∀ ν ∈ aux_sym_94 D μ₀, N (aux_decl_368 (e.σ ν)) * (ad D.L ℂ ν + 1) = 0 := fun ν m => aux_eq_lem_4159 fun z => by
    have : (AuxStruct23.aux_sym_304 B.D B₀ (e.σ ν).2)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α * (ad D.L ℂ ν + 1) = 0 := complex_eq_zero_lem_28 e m (fr _ (aux_sym_3351 e m).2.1).1
    rw [← mulVec_mulVec, ap, mulVec_mulVec, this, complex_eq_zero_lem_47 e aux_sym_9823 m]
    ext (i | i) <;> simp
  obtain ⟨k, hk⟩ := aux_sym_111 (toLin' (of F)ᵀ) (toLin' (N (aux_decl_368 (e.σ μ)))) fun x z => by
    obtain ⟨x', w, a, rfl⟩ := split e aux_sym_9823 h x
    rw [toLin'_apply, mulVec_add, mulVec_mulVec, n0 μ h, zero_mulVec, add_zero, ap] at z
    rw [aux_lem_31333 e (eq_zero_of_complex_lem_113 e aux_sym_9823 h a (Matrix.ext fun i j => congrFun z (.inr (i, j))))
      (complex_eq_zero_lem_50 e h (fr _ (aux_sym_3351 e h).2.1).1 hc a (funext fun i => congrFun z (.inl i))), zero_add]
    exact (complex_iff_lem_46 aux_sym_1524 h₀ f).2 ⟨w, rfl⟩
  have pa : aux_sym_5904 fun c : aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ => ad B.D.L ℂ (c ∘ .inr) :=
    (aux_sym_5904.aux_sym_378 (aux_sym_5248 B.D.L ℂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)).congr fun c => (aux_eq_lem_15803 _).symm
  have aux_sym_9551 : aux_sym_5904 fun c : aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ => B.D.e2 (c ∘ .inr) :=
    (((aux_sym_5904.k 1).add pa).add ((aux_sym_5904.k ((2 : ℂ)⁻¹ • 1)).mul (pa.mul pa))).congr fun c => by rw [AuxStruct54.e2, smul_one_mul, pow_two]
  have aux_sym_1102 : aux_sym_5904 fun c => aux_sym_9036 (T c) := .aux_sym_6188 (by
    rintro i (j | j)
    exacts [⟨.C ((1 : aux_sym_3628 _) i j), fun _ => MvPolynomial.eval_C _⟩, ⟨-.X (.inl (i, j)), fun _ => by simp [aux_sym_9036, T]⟩])
  have aux_sym_4631 : aux_sym_5904 fun c => aux_sym_1179 (T c) := .aux_sym_6188 (by
    rintro (i | i) j
    exacts [⟨.X (.inl (i, j)), fun _ => MvPolynomial.eval_X _⟩, ⟨.C ((1 : aux_sym_3628 _) i j), fun _ => MvPolynomial.eval_C _⟩])
  have aux_sym_1137 : aux_sym_5904 N := .aux_sym_6188 (by
    rintro (i | p) a
    exacts [(((aux_sym_9551.mul (.k (of B₀))).aux_sym_79.mul (.k (aux_sym_9261 B.D.L ℂ))).mul (.k (aux_sym_3042 ℂ e.α))).mvpoly_eval_eq_lem_39 i a,
      ((aux_sym_1102.mul (.k (aux_sym_4416 e (Pi.single a 1)))).mul aux_sym_4631).mvpoly_eval_eq_lem_39 p.1 p.2])
  obtain ⟨L, hL⟩ := ((aux_sym_5904.k (LinearMap.toMatrix' k)).mul aux_sym_1137).aux_sym_79
  refine ⟨L, ?_, fun ν m => ?_⟩
  · have : (of F)ᵀ = LinearMap.toMatrix' k * N (aux_decl_368 (e.σ μ)) := aux_eq_lem_4159 fun x => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact hk x
    rw [hL]; beta_reduce; rw [← this]; exact f
  · have := n0 ν m
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_zero_iff_eq_neg] at this
    rw [hL, ← transpose_mul, Matrix.mul_assoc, this, Matrix.mul_neg, transpose_neg]
end
theorem aux_sym_4440 {a b E : Type} [Fintype a] [Fintype b] [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : Matrix a b ℂ →ₗ[ℂ] E) :
    ∃ K, 0 ≤ K ∧ ∀ m : Matrix a b ℝ, ‖Λ (aux_sym_267 m)‖ ≤ K * ∑ i, ∑ j, |m i j| := by
  classical
  refine ⟨∑ p : a × b, ‖Λ (single p.1 p.2 1)‖, by positivity, fun m => ?_⟩
  rw [matrix_eq_sum_single (aux_sym_267 m), map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← mul_one (aux_sym_267 m i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun p : a × b => ‖Λ (single p.1 p.2 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (i, j))) (norm_real _).le (norm_nonneg _) (by positivity)
theorem of_complex_lem_855 (h : s ∈ G D ℂ k) : re ∘ s ∈ G D ℝ k ∧ im ∘ s ∈ G D ℝ k := by
  rw [aux_iff_lem_718, ← aux_eq_lem_2979 ofRealHom] at h
  refine ⟨aux_iff_lem_718.2 (funext fun i => ?_), aux_iff_lem_718.2 (funext fun i => ?_)⟩
  · simpa [mulVec, dotProduct] using congrArg re (congrFun h i)
  · simpa [mulVec, dotProduct] using congrArg im (congrFun h i)
theorem aux_sym_10901 {a : aux_sym_5046 n ℝ} (h : auxDef_4889 D μ₀ a) (m : s ∈ G D ℂ 2) : a.map ofReal *ᵥ s = s := by
  rw [aux_lem_30934 s, mulVec_add, mulVec_smul, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, h.2.2.1 _ (of_complex_lem_855 m).1, h.2.2.1 _ (of_complex_lem_855 m).2]
theorem aux_eq_lem_7830 (t : aux_sym_3583 n ℝ) : (1 + ad D.L ℝ t).map ofReal = 1 + ad D.L ℂ (aux_sym_135 t) := by
  rw [Matrix.map_add _ ofReal_add, Matrix.map_one _ ofReal_zero ofReal_one, complex_eq_lem_106]
theorem aux_sym_2470 (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D) {t : aux_sym_3583 n ℝ} (m : t ∈ G D ℝ 2) : auxDef_4889 D μ₀ (1 + ad D.L ℝ t) := by
  have c : aux_sym_135 t ∈ G D ℂ 2 := aux_sym_5801 ofRealHom m
  refine ⟨(isUnit_det_of_right_inverse (aux_eq_lem_2291 m).2).ne_zero, (aux_eq_lem_2291 m).1, fun s q => by
    rw [add_mulVec, one_mulVec, aux_sym_6960 m q, add_zero], ?_⟩
  rw [aux_eq_lem_7830]
  exact (Set.image_subset_iff.2 fun μ q => ((aux_sym_1524 n D μ₀ h₀).2.1 μ q).1 _ c).antisymm fun μ q =>
    ⟨_, ((aux_sym_1524 n D μ₀ h₀).2.1 μ q).1 _ (neg_mem c), (mulVec_mulVec _ _ _).trans (by rw [(aux_eq_lem_2291 c).2, one_mulVec])⟩
theorem aux_eq_lem_472 {m : ℕ} (t : aux_sym_3583 m ℝ) : star (aux_sym_135 t) = aux_sym_135 t := funext fun _ => conj_ofReal _
section
variable (aux_sym_1090 : auxDef_11792) (aux_sym_9823 : auxDef_11251) (l1 : aux_sym_9078.AuxNs382)
include aux_sym_1090 aux_sym_9823 l1
theorem aux_sym_5578 (h : μ ∈ aux_sym_94 D μ₀) : aux_sym_4416 e (ad D.L ℂ μ *ᵥ star μ) = aux_sym_241 0 0 0 ((2 * I) • aux_sym_267 ((aux_sym_2832.aux_sym_9323 (e.σ μ).1).map im)) ∧
    ad D.L ℂ μ *ᵥ star μ ∈ G D ℂ 2 := by
  have a : aux_sym_3042 ℂ e.α *ᵥ ad D.L ℂ μ *ᵥ star μ = 0 := by
    rw [complex_eq_lem_214, show aux_sym_3042 ℂ e.α *ᵥ star μ = star (aux_sym_3042 ℂ e.α *ᵥ μ) by ext; simp [aux_sym_3042, mulVec, dotProduct], (aux_sym_3351 e h).2.2.1, star_smul,
      aux_eq_lem_472, aux_sym_8511, smul_mulVec, mulVec_smul, aux_sym_6513, smul_zero, smul_zero]
  refine (and_iff_left_of_imp fun b => inj e ((aux_sym_637 e aux_sym_1090 aux_sym_8210 b).trans ?_) ?_).2 ?_
  · rw [map_smul, b, aux_eq_lem_11169 _ _ _ _ aux_sym_1090]; simp
  · rw [W, complex_eq_lem_214, mulVec_smul, a, mulVec_zero, smul_zero]
  have c : -(2 * I) • aux_sym_4416 e (star μ) = (aux_sym_2832.aux_sym_8744 (e.σ μ).1).map (starRingEnd ℂ) := by
    rw [(aux_sym_3351 e h).2.2.2]; ext; simp [aux_sym_4416, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_2832.toC, map_ofNat]
  refine smul_right_injective _ aux_sym_10340 (smul_right_injective _ (neg_ne_zero.2 aux_sym_10340) ?_)
  have p := aux_lem_17665 e l1 h
  have q := (aux_sym_9823 g r _ (aux_sym_3351 e h).1).2.2.1
  beta_reduce
  rw [← aux_eq_lem_10648 e h, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, c, aux_eq_lem_11169 _ _ _ _ aux_sym_1090, aux_eq_lem_11169 _ _ _ _ aux_sym_1090]
  generalize (e.σ μ).1 = T at *
  have q' : (aux_sym_2832.aux_sym_8744 T).map (starRingEnd ℂ) = aux_sym_241 (-I) (aux_sym_267 (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 T))) (-I • aux_sym_267 (aux_sym_2832.aux_sym_4028 T) - aux_sym_267 (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 T) * aux_sym_2832.aux_sym_4028 T))
      (-(2 * I) • (aux_sym_2832.aux_sym_9323 T - (2 * I) • aux_sym_267 ((aux_sym_2832.aux_sym_9323 T).map im)) - (2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_6869 (aux_sym_2832.aux_sym_4028 T) (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 T) * aux_sym_2832.aux_sym_4028 T))) := by
    rw [q, aux_eq_lem_12282, conj_I]
    congr 1 <;> ext i j <;> simp [aux_sym_267, map_ofNat]
    linear_combination (norm := (push_cast; ring1)) -sub_conj (aux_sym_2832.aux_sym_9323 T i j)
  rw [q', q, ((aux_sym_1090 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p, show aux_sym_267 (aux_sym_6869 _ _) = aux_sym_6869 (aux_sym_267 _) (aux_sym_267 _) from aux_eq_lem_7659 ofRealHom _ _,
    show aux_sym_267 (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 T) * aux_sym_2832.aux_sym_4028 T) = aux_sym_267 _ * aux_sym_267 _ from eq_of_matrix_lem_941 _ _]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
  · simp only [aux_sym_6869, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]; module
theorem linear_map_complex_le_lem (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D) : ∃ (l : AuxNs196 (g + r) ℂ × aux_sym_3583 B.D.n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ) (C : ℝ), ∀ μ ∈ aux_sym_94 D μ₀,
    μ = l (aux_sym_2832.aux_sym_8744 (e.σ μ).1, aux_sym_135 (e.σ μ).2) ∧ ∃ a t, auxDef_4889 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • aux_sym_135 t ∧
      ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(aux_sym_2832.aux_sym_9323 (e.σ μ).1 i j).im|) ∧ ∀ F, AuxNs564 D μ₀ μ₀ F → AuxNs564 D μ₀ (a.map ofReal *ᵥ μ₀)
        ((a⁻¹.map ofReal)ᵀ * of F :) ∧ AuxNs564 D μ₀ μ ((1 + ad D.L ℂ (-(I • aux_sym_135 t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :) := by
  obtain ⟨l, hl⟩ := (LinearMap.prod ((2 * I) • aux_sym_4416 e) (I • (aux_sym_3042 ℂ e.α).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => aux_lem_31333 e ((smul_eq_zero.1 (congrArg Prod.fst z)).resolve_left aux_sym_10340)
      ((smul_eq_zero.1 (congrArg Prod.snd z)).resolve_left I_ne_zero))
  replace hl : ∀ x, l ((2 * I) • aux_sym_4416 e x, I • aux_sym_3042 ℂ e.α *ᵥ x) = x := LinearMap.congr_fun hl
  let E : AuxNs4330 r ℂ →ₗ[ℂ] AuxNs196 (g + r) ℂ :=
    { toFun S := aux_sym_241 0 0 0 ((2 * I) • S)
      map_add' _ _ := by simp [eq_of_complex_lem_1066 _ _ _ _ aux_sym_1090]
      map_smul' t _ := by simp [aux_eq_lem_11169 _ _ _ _ aux_sym_1090, smul_comm t] }
  let Λ := l ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ E
  obtain ⟨K, K0, hK⟩ := aux_sym_4440 Λ
  have m₀ : μ₀ ∈ aux_sym_94 D μ₀ := mem_connectedComponentIn h₀
  have nu : ∀ ν ∈ aux_sym_94 D μ₀, ∀ s ∈ G D ℂ 2, (1 + ad D.L ℂ s) *ᵥ ν = ν + s := fun ν m s q => by
    rw [add_mulVec, one_mulVec, aux_eq_lem_10312, aux_decl_131 e aux_sym_9823 m aux_sym_1090 l1 q, neg_neg]
  refine ⟨l, K + ‖Λ (aux_sym_267 ((aux_sym_2832.aux_sym_9323 (e.σ μ₀).1).map im))‖, fun μ h => ⟨?_, ?_⟩⟩
  · rw [(aux_sym_3351 e h).2.2.2, ((e.pt μ _).1 ⟨h, rfl⟩).2.1]; exact (hl μ).symm
  obtain ⟨a, t, p, q, o⟩ : ∃ a t, auxDef_4889 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • aux_sym_135 t := by
    obtain ⟨a, s, p, q, o⟩ := ((aux_sym_1524 n D μ₀ h₀).2.1 μ h).2.1
    refine ⟨_, _, ((aux_sym_1524 n D μ₀ h₀).1 _ _ (aux_sym_2470 aux_sym_1524 h₀ (of_complex_lem_855 q).1) p).1, (of_complex_lem_855 q).2, ?_⟩
    rw [eq_of_matrix_lem_941, aux_eq_lem_7830, ← mulVec_mulVec, nu _ (p.2.2.2.subset ⟨_, m₀, rfl⟩) (aux_sym_135 _) (aux_sym_5801 ofRealHom (of_complex_lem_855 q).1), add_assoc, ← aux_lem_30934, o,
      ← mulVec_mulVec, nu _ m₀ _ q, mulVec_add, aux_sym_10901 p q]
  have m : a.map ofReal *ᵥ μ₀ ∈ aux_sym_94 D μ₀ := p.2.2.2.subset ⟨_, m₀, rfl⟩
  have c : aux_sym_135 t ∈ G D ℂ 2 := aux_sym_5801 ofRealHom q
  refine ⟨a, t, p, q, o, ?_, fun F f => ⟨of_complex_lem_661 (aux_eq_lem_3967 p) f m, ?_⟩⟩
  swap
  · rw [← nu _ m _ (Submodule.smul_mem _ I c)] at o
    subst o
    exact of_complex_lem_661 (aux_eq_lem_2291 (Submodule.smul_mem _ I c)) (of_complex_lem_661 (aux_eq_lem_3967 p) f m) h
  have z : (2 * I) • aux_sym_135 t = ad D.L ℂ μ *ᵥ star μ - ad D.L ℂ μ₀ *ᵥ star μ₀ := by
    have b := aux_decl_131 e aux_sym_9823 m aux_sym_1090 l1 c
    rw [← aux_sym_10901 p (aux_sym_5578 e aux_sym_1090 aux_sym_9823 l1 m₀).2, (aux_eq_lem_3967 p).1.aux_sym_1028, show a.map ofReal *ᵥ star μ₀ = star (a.map ofReal *ᵥ μ₀) by
      ext; simp [mulVec, dotProduct], o]
    generalize a.map ofReal *ᵥ μ₀ = ν at b ⊢
    have b' : ad D.L ℂ (aux_sym_135 t) *ᵥ star ν = aux_sym_135 t := by
      rw [show ad D.L ℂ (aux_sym_135 t) *ᵥ star ν = star (ad D.L ℂ (aux_sym_135 t) *ᵥ ν) by rw [complex_eq_lem_106]; ext; simp [mulVec, dotProduct], aux_eq_lem_10312, b,
        neg_neg, aux_eq_lem_472]
    simp only [star_add, star_smul, aux_eq_lem_472, aux_sym_5935, aux_sym_8511, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, b, b', aux_sym_6513,
      star_def, conj_I]
    module
  have w : aux_sym_135 t = Λ (aux_sym_267 ((aux_sym_2832.aux_sym_9323 (e.σ μ).1).map im)) - Λ (aux_sym_267 ((aux_sym_2832.aux_sym_9323 (e.σ μ₀).1).map im)) := by
    rw [← hl (aux_sym_135 t), complex_eq_zero_lem_31 e c, smul_zero, ← map_smul, z, map_sub, (aux_sym_5578 e aux_sym_1090 aux_sym_9823 l1 h).1, (aux_sym_5578 e aux_sym_1090 aux_sym_9823 l1 m₀).1, ← map_sub]
    exact congrArg (fun X => l (X, 0)) (map_sub E _ _).symm
  have b : ‖t‖ ≤ ‖aux_sym_135 t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_real _).ge.trans (norm_le_pi_norm (aux_sym_135 t) i)
  have aux_sym_8407 := hK ((aux_sym_2832.aux_sym_9323 (e.σ μ).1).map im)
  have aux_sym_6691 : 0 ≤ ∑ i, ∑ j, |(aux_sym_2832.aux_sym_9323 (e.σ μ).1 i j).im| := by positivity
  simp only [map_apply] at aux_sym_8407
  rw [w] at b
  nlinarith [b.trans (norm_sub_le _ _), mul_nonneg (norm_nonneg (Λ (aux_sym_267 ((aux_sym_2832.aux_sym_9323 (e.σ μ₀).1).map im)))) aux_sym_6691]
end
end AuxNs1671.AuxNs5249
