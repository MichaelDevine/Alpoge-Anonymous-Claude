module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom19
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq7
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq14

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open MvPolynomial aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037.AuxNs3435
open Fintype (card)
open scoped Matrix

namespace AuxNs3566

theorem det_sum_eq_of_matrix_lem_28 {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

def mvpolyPolySumDef (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem mvpoly_coeff_eq_of_poly_lem_6 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (mvpolyPolySumDef k f).coeff n = pderiv k (f.coeff n) := by
  simp only [mvpolyPolySumDef, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem of_mvpoly_poly_lem_7 {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : AuxNs4315 g f) : AuxNs4315 g' f :=
  ⟨hf.1.trans hg, fun k => aux_sym_6714 hg (hf.2 k)⟩

omit [Fintype γ] in
theorem of_mvpoly_poly_lem_90 {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : AuxNs4315 g f)
    (k : γ ⊕ Fin s) : AuxNs4315 (2 * g) (mvpolyPolySumDef k f) := by
  refine ⟨?_, fun n => by rw [mvpoly_coeff_eq_of_poly_lem_6]; exact mvpoly_lem_307 (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [mvpoly_coeff_eq_of_poly_lem_6, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem aux_lem_27481 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact aux_lem_33424 hP (aux_lem_16499 hQ)

def aux_sym_1845 (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (mvpolyPolySumDef k (𝒮.A l) * 𝒮.B - mvpolyPolySumDef k 𝒮.B * 𝒮.A l) -
    mvpolyPolySumDef k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def aux_decl_84 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B * mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aux_ne_zero_lem_6 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.AuxNs315 c t ϑ)
    (l : σ ⊕ Fin r) : aux_decl_84 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, aux_sym_8282⟩ := hreg
  have h := div_ne_zero_iff.1 (aux_sym_8282 l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_343 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.AuxNs315 c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ w l = (∑ k, w k * mvpolyPolyEvalDef_14 c t ϑ (aux_sym_1845 𝒮 k l)) / aux_decl_84 𝒮 c t ϑ l := by
  obtain ⟨-, hW, aux_sym_8282⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (aux_sym_8282 l)
  rw [AuxNs960.sum_eq_lem_62, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [AuxNs960.mvpolyDef_165, aux_sym_1845, aux_decl_84, mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    mvpolyPolySumDef] at hA hB hW ⊢
  field_simp
  ring

def aux_sym_9348 {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * mvpolyPolyEvalDef_14 c t ϑ (aux_sym_1845 𝒮 (.inl k) (.inl i)))
    fun j => mvpolyPolyEvalDef_14 c t ϑ (aux_sym_1845 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem sum_lem_67 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.AuxNs315 c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (aux_sym_9348 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / aux_decl_84 𝒮 c t ϑ (.inl i) := by
  rw [sum_eq_lem_343 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, aux_sym_9348, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_iff_lem_1177 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.AuxNs315 c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.aux_decl_392 c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((aux_sym_9348 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := aux_ne_zero_lem_6 𝒮 hreg
  constructor
  · intro h_step_26873
    choose y y' hy using fun i' => h_step_26873 (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have h_step_7053 : aux_sym_9348 𝒮 c t ϑ z * R = Matrix.diagonal fun i => aux_decl_84 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [sum_lem_67 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (aux_sym_9348 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have aux_sym_6395 : (aux_sym_9348 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [h_step_7053, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    apply aux_sym_6395
    rw [← Matrix.det_transpose, Matrix.transpose_mul, det_sum_eq_of_matrix_lem_28]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, aux_sym_3246 J, mul_zero]
  · rintro ⟨J, aux_sym_5952⟩ v
    set P := (aux_sym_9348 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * aux_decl_84 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : aux_sym_9348 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * aux_decl_84 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 aux_sym_5952), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [sum_lem_67 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def aux_sym_201 (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (aux_sym_1845 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (aux_sym_1845 𝒮 (.inr j) (.inl i)))

def aux_sym_10784 {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => aux_sym_201 𝒮 n i (J j)).det

theorem det_eq_lem_12 {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    mvpolyPolyEvalDef_14 (Sum.elim c fun p => z p.1 p.2) t ϑ (aux_sym_10784 𝒮 J) = ((aux_sym_9348 𝒮 c t ϑ z).submatrix id J).det := by
  rw [aux_sym_10784, aux_sym_2892.AuxNs2273.aeval_eq_of_mvpoly_option_lem_11, AlgHom.map_det]
  congr 1
  ext i j
  have aux_sym_6589 : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [aux_sym_201, aux_sym_9348, aeval_rename, aux_sym_6589, aux_sym_2892.AuxNs2273.aeval_of_mvpoly_poly_lem_2]

theorem of_mvpoly_poly_lem_100 {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : AuxNs4315 g f) : AuxNs4315 g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact aux_sym_10023 (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem aux_lem_14010 {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.AuxNs32 ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : aux_sym_388 (12 * g + 5) ((optionEquivLeft ℤ _).symm (aux_sym_1845 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have h_step_19583 : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs4315 (2 * g) f →
      aux_sym_388 (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    aux_sym_6714 (by omega) (aux_sym_2892.AuxNs2273.of_mvpoly_poly_lem_120 hf)
  have h_step_9116 := h_step_19583 _ (aux_sym_2892.AuxNs2273.poly_of_mvpoly_lem hW)
  have h_step_8017 := h_step_19583 _ (aux_sym_2892.AuxNs2273.poly_of_mvpoly_lem (hA l))
  have h_step_33835 := h_step_19583 _ (aux_sym_2892.AuxNs2273.poly_of_mvpoly_lem hB)
  have h_step_4176 := h_step_19583 _ (of_mvpoly_poly_lem_90 hW k)
  have h_step_54914 := h_step_19583 _ (of_mvpoly_poly_lem_90 (hA l) k)
  have h_step_50299 := h_step_19583 _ (of_mvpoly_poly_lem_90 hB k)
  have hA' := h_step_19583 _ (of_mvpoly_poly_lem_7 (by omega) (hA l))
  have hB' := h_step_19583 _ (of_mvpoly_poly_lem_7 (by omega) hB)
  rw [aux_sym_1845]
  simp only [map_sub, map_mul]
  exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_lem_8754 h_step_9116 (aux_lem_27481 (aux_lem_8754 h_step_54914 hB') (aux_lem_8754 h_step_50299 hA')))
    (aux_lem_8754 h_step_4176 (aux_lem_27481 (aux_lem_8754 h_step_8017 hB') (aux_lem_8754 h_step_33835 hA'))))

theorem card_of_mvpoly_lem {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.AuxNs32 ρ g)
    (J : σ → Fin n ⊕ Fin s) : AuxNs4315 (card σ * (13 * g + 6 + card σ)) (aux_sym_10784 𝒮 J) := by
  refine of_mvpoly_option_lem_19 (det_of_mvpoly_matrix_lem_9 _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine aux_sym_6714 ?_ (sum_of_mvpoly_lem_2 Finset.univ _ fun k _ =>
      aux_lem_8754 (mvpoly_lem_226 _) (aux_sym_10023 (aux_lem_14010 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact aux_sym_6714 (by omega) (aux_sym_10023 (aux_lem_14010 𝒮 hsize _ _) _)

def aux_sym_9076 {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem aux_eq_lem_15538 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (aux_sym_636 c t).comp (aux_sym_9076 z) = aux_sym_636 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [aux_sym_9076, aux_sym_636]) fun i => ?_
  rcases i with (k | p) | j <;> simp [aux_sym_9076, aux_sym_636]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem eq_of_mvpoly_poly_lem_43 {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = mvpolyPolyEvalDef_14 c t Θ W := by
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [aux_sym_636]) fun i => ?_
  rcases i with k | j <;> simp [aux_sym_636]

omit [Fintype γ] in
theorem of_mvpoly_poly_lem_66 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (aux_sym_2099 : AuxNs6735.mvpolyPolyCoeffDef c t Θ W) :
    AuxNs6735.mvpolyPolyCoeffDef (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf aux_sym_5102 k
  have hcomp := aux_eq_lem_15538 z c t
  have h1 := aux_sym_2099 (f.map (aux_sym_9076 z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_map, hcomp]; exact aux_sym_5102) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem alg_hom_ne_zero_of_mvpoly_poly_lem_2 {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (aux_sym_5102 : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T Θ W = 0)
    (aux_sym_2099 : AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {h_step_41793 : E}
    (h_step_44149 : mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ c) t₀ h_step_41793 W = 0) (hf₀ : mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ c) t₀ h_step_41793 f ≠ 0) :
    mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have aux_sym_2075 := Polynomial.modByMonic_add_div f W
  have hR : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T Θ) aux_sym_2075
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 aux_sym_5102 hf ⊢
    rw [aux_sym_5102, hf, zero_mul, add_zero] at h1
    exact h1
  have h_step_32556 : AuxNs1139 (AuxNs6735.aux_decl_31 c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have h_step_36023 : ∀ k, aux_sym_636 (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    aux_sym_2892.AuxNs2273.eq_zero_of_mvpoly_alg_hom_lem_4 c T hT _ t₀ h_step_32556
      (aux_sym_2099 _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ c) t₀ h_step_41793 (f %ₘ W) = 0 := by
    unfold mvpolyPolyEvalDef_14
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [h_step_36023 k, zero_mul]
  apply hf₀
  have h2 := congrArg (mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ c) t₀ h_step_41793) aux_sym_2075
  simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 h_step_44149 hRE ⊢
  rw [← h2, hRE, h_step_44149, zero_mul, add_zero]

theorem aux_le_lem_7571 {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ aux_sym_6031 a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have h_step_256 : (a + g + 2) ^ 9 ≤ aux_sym_6031 a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ aux_sym_6031 a g := hsplit ▸ h_step_256

theorem aux_sym_3857 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have aux_sym_6294 : ∀ b, b ≤ G b := fun b => by
    have := aux_sym_2892.AuxNs2273.aux_le_lem_253 hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((aux_sym_6294 g).trans (aux_sym_6294 (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end AuxNs3566

open AuxNs3566 in
theorem aux_lem_2376 : auxDef_4094 := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT aux_sym_5102 aux_sym_2099 E _ _ z t₀ h_step_41793 h hz
    h_step_5172 h_step_37728
  set aux_sym_5078 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_step_36346
  have aux_sym_5060 : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ aux_sym_5078 =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [h_step_36346, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, aux_sym_5952⟩ := (aux_iff_lem_1177 𝒮 h_step_5172 _).1 h_step_37728
  have hE : mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ aux_sym_5078) t₀ h_step_41793 (aux_sym_10784 𝒮 J) ≠ 0 := by
    rw [aux_sym_5060 E]
    exact (det_eq_lem_12 𝒮 _ (fun b k => (z b k : E)) t₀ h_step_41793 J).trans_ne aux_sym_5952
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_step_49586 : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ aux_sym_5078) T Θ W' = 0 := by
    rw [aux_sym_5060 K, eq_of_mvpoly_poly_lem_43]
    exact aux_sym_5102
  have h_step_45272 : AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ aux_sym_5078) T Θ W' := by
    rw [aux_sym_5060 K]
    exact of_mvpoly_poly_lem_66 z 𝒮.monic aux_sym_2099
  have h_step_25124 : mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ aux_sym_5078) t₀ h_step_41793 W' = 0 := by
    rw [aux_sym_5060 E, eq_of_mvpoly_poly_lem_43]
    exact h_step_5172.1
  have hK := alg_hom_ne_zero_of_mvpoly_poly_lem_2 aux_sym_5078 (aux_sym_10784 𝒮 J) (𝒮.monic.map _) hT h_step_49586 h_step_45272 h_step_25124 hE
  have h_step_19720 := aux_le_lem_7571 (g := g) (show card σ ≤ a by omega)
  have h_step_2695 := hG.2 g
  have hγ := hsize.1
  have h_step_10068 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_step_39649 : AuxNs4315 (G g) W' := of_mvpoly_poly_lem_7 (by nlinarith) (of_mvpoly_poly_lem_100 _ hsize.2.1)
  have hfb : AuxNs4315 (G g) (aux_sym_10784 𝒮 J) := of_mvpoly_poly_lem_7 (by omega) (card_of_mvpoly_lem 𝒮 hsize J)
  have h_step_47210 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (aux_sym_5078 k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have h_step_25255 : mvpolyPolyEvalDef_14 aux_sym_5078 t ϑ W' = 0 := by
    rw [h_step_36346, eq_of_mvpoly_poly_lem_43]
    exact hreg.1
  rcases hnorm _ s (G g) W' (aux_sym_10784 𝒮 J) aux_sym_5078 (H + |h|) K T Θ t ϑ h_step_10068 (𝒮.monic.map _) h_step_39649 hfb h_step_47210 hc' hT h_step_49586
    h_step_45272 hK h_step_25255 with hrel | aux_sym_8036
  · left
    obtain ⟨P, hP, aux_sym_8921, h_step_36023, aux_sym_398⟩ := hrel
    have aux_sym_6565 := aux_sym_3857 hG g
    refine ⟨P, hP, aux_sym_8921.trans aux_sym_6565, fun α => (h_step_36023 α).trans ?_, aux_sym_398⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_6565) (by linarith)
  · right
    exact (aux_iff_lem_1177 𝒮 hreg _).2 ⟨J, (det_eq_lem_12 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne aux_sym_8036⟩

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
