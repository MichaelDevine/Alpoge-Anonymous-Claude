import Proofs.General.AuxLemmas303
import Proofs.MvPolynomial.MvpolyPolyRingHom44
import Proofs.Valuation.ValuationMvpolyPoly6
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEq2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs4029

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem aeval_eq_of_mvpoly_alg_hom_lem_16 {R L : Type} [CommRing R] [Algebra k R] [CommRing L] [Algebra k L] (φ : R →ₐ[k]
    L)
    {N : ℕ} (S : Fin N → R) (P : MvPolynomial (Fin N) k) : φ (aeval S P) = aeval (fun i => φ (S i))
        P := by
  rw [← AlgHom.comp_apply, comp_aeval]

def mvpolyPolyAlgHomDef_10 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] K :=
  { ringHomDef_45 ξ t with
    commutes' := fun c => by
      change ringHomDef_45 ξ t (algebraMap k _ c) = _
      rw [Polynomial.algebraMap_apply, eq_of_mvpoly_poly_lem_56, poly_aeval_eq_of_mvpoly_lem_7]
      exact AlgHom.commutes _ _ }

theorem eq_of_mvpoly_poly_lem_12 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyAlgHomDef_10 ξ t S = ringHomDef_45 ξ t S := rfl

theorem aeval_eq_of_mvpoly_lem_172 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    ringHomDef_45 ξ t (Polynomial.C h) = aeval ξ h := poly_aeval_eq_of_mvpoly_lem_7 ξ t h

def lift {ι : Type} (a : Fin n → ι) (b : ι) (S : Polynomial (MvPolynomial (Fin n) k)) : MvPolynomial
    ι k :=
  S.eval₂ (rename a).toRingHom (X b)

theorem aeval_eq_of_mvpoly_lem_207 {ι L : Type} [CommRing L] [Algebra k L] (f : ι → L) (a : Fin n → ι) (b : ι)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    aeval f (lift a b S) = S.eval₂ (aeval (f ∘ a)).toRingHom (f b) := by
  change (aeval f).toRingHom (S.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun q => by simp [aeval_rename]
  · simp

variable [Algebra k ℂ]

def mvpolyPolyAlgHomDef_36 (p : AuxStruct22 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] ℂ :=
  { auxDef_11006 p with
    commutes' := fun c => by
      change auxDef_11006 p (algebraMap k _ c) = _
      simp [auxDef_11006, Polynomial.algebraMap_apply] }

theorem eq_of_mvpoly_poly_lem_63 (p : AuxStruct22 n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyAlgHomDef_36 p S = auxDef_11006 p S := rfl

theorem poly_aeval_eq_of_mvpoly_lem_24 (p : AuxStruct22 n × ℂ) (h : MvPolynomial (Fin n) k) :
    auxDef_11006 p (Polynomial.C h) = aeval p.1 h := by
  simp [auxDef_11006]

theorem alg_hom_complex_eq_of_mvpoly_lem_10 {N : ℕ} (y : AuxStruct22 N) (P : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) P) = aeval y P := by
  rw [eval_map, aeval_def]

theorem aux_ne_zero_lem_217 {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n}
    (aux_sym_5944 : AuxNs5296 ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, hdvd⟩, -⟩ := aux_sym_5944
  intro h0
  have hΔ : Δ ≠ 0 := by
    rintro rfl
    exact Z.aux_sym_2307 (by rw [hdisc, map_zero])
  have hd : P ∣ Polynomial.C Δ := (hdvd _).1 (by rw [poly_aeval_eq_of_mvpoly_lem_7]; exact h0)
  have aux_sym_8921 : P.natDegree = Z.eqn.natDegree := by
    rw [hP, aux_sym_4501, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)]
  have h := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hΔ)
  rw [Polynomial.natDegree_C, aux_sym_8921] at h
  exact Z.degree_pos.ne' (Nat.le_zero.mp h)

section aux_decl_673

variable {M : ℕ} {C : Cone (M + 1) n} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z :
    aux_sym_280 n}
  {u : AuxNs804 C Z} {x : Fin (M + 1) → K} {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n)
      k)}

omit [Algebra k ℂ] in
theorem aeval_eq_lem_60 (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * x i) (i : Fin (M + 1)) :
    ringHomDef_45 ξ t (S i) = aeval ξ Δ * x i := hS i

omit [Algebra k ℂ] in
theorem aeval_eq_of_mvpoly_lem_182 (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * x i) {e : ℕ} {P : MvPolynomial
    (Fin (M + 1)) k}
    (hP : P.IsHomogeneous e) : ringHomDef_45 ξ t (aeval S P) = aeval ξ Δ ^ e * aeval x P := by
  rw [← eq_of_mvpoly_poly_lem_12, aeval_eq_of_mvpoly_alg_hom_lem_16]
  simp only [eq_of_mvpoly_poly_lem_12, aeval_eq_lem_60 hS]
  exact aeval_lem_22 hP _ x

theorem eval_eq_of_complex_lem_22 (he : u.e = 1) (hnum : ∀ i, u.num 0 i = aux_sym_4501 (S i)) {p : AuxStruct22 n × ℂ} (hp :
    p ∈ Z.aux_sym_8060)
    (i : Fin (M + 1)) : auxDef_11006 p (S i) = eval p.1 Z.aux_sym_8326 * u.aux_sym_296 p i := by
  have h : u.aux_sym_296 p i = auxDef_11006 p (S i) / eval p.1 Z.aux_sym_8326 := by
    simp only [AuxNs804.aux_sym_296, aux_sym_280.aux_sym_177, he, pow_one, hnum, eq_of_mvpoly_poly_lem_27]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem alg_hom_complex_eq_of_mvpoly_lem_7 (he : u.e = 1) (hnum : ∀ i, u.num 0 i = aux_sym_4501 (S i)) {p : AuxStruct22 n × ℂ}
    (hp : p ∈ Z.aux_sym_8060) {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    auxDef_11006 p (aeval S P) = eval p.1 Z.aux_sym_8326 ^ e * eval (u.aux_sym_296 p) (map (algebraMap k ℂ) P) := by
  rw [← eq_of_mvpoly_poly_lem_63, aeval_eq_of_mvpoly_alg_hom_lem_16]
  simp only [eq_of_mvpoly_poly_lem_63, eval_eq_of_complex_lem_22 he hnum hp, alg_hom_complex_eq_of_mvpoly_lem_10]
  exact aeval_lem_22 hP _ _

end aux_decl_673

theorem aux_lem_593 (Y : AuxNs400 k K) {C : Cone (Y.M + 1) n} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n} {u : AuxNs804 C Z} (hC : mvpolyComplexAevalDef_18 (k := k) Y.x
        C.aux_sym_8060)
    (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = aux_sym_4501 (S i)) (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k} {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1))
        k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (h_step_24503 : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i))) (ht : t * aeval Y.x B = aeval Y.x (F
        (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : AuxStruct22 (Y.M + 1)) (hy : y ∈
        C.aux_sym_8060)
    (h_step_19676 : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) : ∃ p ∈ Z.aux_sym_8060, y = y 0 • u.aux_sym_296 p := by
  rw [alg_hom_complex_eq_of_mvpoly_lem_10] at h_step_19676
  have hy0 : y 0 ≠ 0 := fun h => h_step_19676 (by simp [h])
  have h_step_19335 : aeval y B ≠ 0 := fun h => h_step_19676 (by simp [h])
  have h_step_43167 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := Sum.elim F fun i => X
      i * B
  have hG : ∀ l, (G l).IsHomogeneous (e + 1) := by
    rintro (l | i)
    · exact hF l
    · simpa [G, add_comm] using (isHomogeneous_X k i).mul hB
  let w : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → K := fun l => aeval Y.x (G l) / aeval Y.x (X 0 * B)
  let w' : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → ℂ := fun l => aeval y (G l) / aeval y (X 0 * B)
  have tr : ∀ Q₁ Q₂ : MvPolynomial ((Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1)) k,
      aeval w Q₁ = aeval w Q₂ → aeval w' Q₁ = aeval w' Q₂ := by
    intro Q₁ Q₂ h
    have h' := aeval_eq_zero_of_complex_lem (Q₁ - Q₂) hG hB1 hC hy (by rw [h_step_43167]; exact h_step_24503) h_step_19676
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub, sub_eq_zero] at h'
  let a : Fin n → (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := fun i => .inl (.inl i)
  let b : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 0)
  let d : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 1)
  let p : AuxStruct22 n × ℂ := (w' ∘ a, w' b)
  have hwa : w ∘ a = ξ := by
    funext i
    change aeval Y.x (F (.inl i)) / aeval Y.x (X 0 * B) = ξ i
    rw [h_step_43167, ← hξ i, mul_div_cancel_right₀ _ h_step_24503]
  have hwb : w b = t := by
    change aeval Y.x (F (.inr 0)) / aeval Y.x (X 0 * B) = t
    rw [h_step_43167, ← ht, mul_div_cancel_right₀ _ h_step_24503]
  have h_step_40688 : w d = (aeval ξ Δ)⁻¹ := by
    change aeval Y.x (F (.inr 1)) / aeval Y.x (X 0 * B) = _
    rw [h_step_43167, ← hd, mul_div_cancel_right₀ _ h_step_24503]
  have aux_sym_1515 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = auxDef_7241 ξ t P := fun
      P => by rw [aeval_eq_of_mvpoly_lem_207, hwa, hwb]; rfl
  have aux_sym_2202 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = auxDef_11006 p P := fun
      P => by rw [aeval_eq_of_mvpoly_lem_207]; rfl
  obtain ⟨P, hP, -, hdvd⟩ := aux_sym_5944.2.1
  have hD := aux_ne_zero_lem_217 aux_sym_5944
  have ha : auxDef_11006 p P = 0 := by
    have h := tr (lift a b P) 0 (by rw [aux_sym_1515, map_zero]; exact (hdvd P).2 dvd_rfl)
    rwa [map_zero, aux_sym_2202] at h
  have hb' : auxDef_11006 p (Polynomial.C Δ) * w' d = 1 := by
    have h := tr (lift a b (Polynomial.C Δ) * X d) 1
      (by rw [map_mul, aux_sym_1515, aeval_X, h_step_40688, poly_aeval_eq_of_mvpoly_lem_7, map_one, mul_inv_cancel₀ hD])
    rwa [map_mul, aux_sym_2202, aeval_X, map_one] at h
  have hdisc : eval p.1 Z.aux_sym_8326 ≠ 0 := by
    rw [← aux_sym_5944.poly_eval_eq_of_complex_lem_4]
    exact left_ne_zero_of_mul_eq_one hb'
  have hc : ∀ i, auxDef_11006 p (S i) = auxDef_11006 p (Polynomial.C Δ) * (y i / y 0) := by
    intro i
    have hwx : w (.inr i) = Y.x i := by
      change aeval Y.x (X i * B) / aeval Y.x (X 0 * B) = _
      rw [h_step_43167, map_mul, aeval_X, mul_div_cancel_right₀ _ h_step_24503]
    have h_step_12392 : w' (.inr i) = y i / y 0 := by
      change aeval y (X i * B) / aeval y (X 0 * B) = _
      simp only [map_mul, aeval_X]
      exact mul_div_mul_right _ _ h_step_19335
    have h := tr (lift a b (S i)) (lift a b (Polynomial.C Δ) * X (.inr i))
      (by rw [aux_sym_1515, map_mul, aux_sym_1515, aeval_X, hwx, poly_aeval_eq_of_mvpoly_lem_7, hS i])
    rwa [aux_sym_2202, map_mul, aux_sym_2202, aeval_X, h_step_12392] at h
  refine ⟨p, ?_, ?_⟩
  · change aux_sym_636 Z.eqn p = 0 ∧ eval p.1 Z.aux_sym_8326 ≠ 0
    exact ⟨by rw [hP, ← eq_of_mvpoly_poly_lem_27]; exact ha, hdisc⟩
  · funext i
    have hu : u.aux_sym_296 p i = y i / y 0 := by
      simp only [AuxNs804.aux_sym_296, aux_sym_280.aux_sym_177, he, pow_one, hnum, ← eq_of_mvpoly_poly_lem_27, ←
          aux_sym_5944.poly_eval_eq_of_complex_lem_4]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [aux_sym_5944.poly_eval_eq_of_complex_lem_4])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem complex_norm_le_lem_52 (z : AuxStruct22 n) (i : Fin (n + 1)) :
    ‖(Fin.cons 1 z : Fin (n + 1) → ℂ) i‖ ^ 2 ≤ 1 + aux_sym_1914 z := by
  have h0 : 0 ≤ aux_sym_1914 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa using h0
  · have h := Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
    simp only [Fin.cons_succ]
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem aux_sym_385 (hBD : mvpolyPolyComplexDef_46) (Y : AuxNs400 k K) {C : Cone (Y.M + 1) n}
    {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n} {u : AuxNs804 C Z}
    (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = aux_sym_4501 (S i)) (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (h_step_6366 : AuxNs6166 k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.aux_sym_8060, ‖eval (u.aux_sym_296 p) (map (algebraMap k ℂ) A)‖ ^ 2 * aux_sym_1914 (u.aux_sym_296 p) ^ E ≤
      c * ‖eval (u.aux_sym_296 p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + aux_sym_1914 p.1) ^ j := by
  classical
  let h_step_16021 : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun l => X l
  let aux_sym_7528 : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k) := fun b => aeval S A * S b ^ E
  let G : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
    fun i => aeval S B * Polynomial.C (Δ ^ E * h_step_16021 i ^ j)
  have hcons : ∀ i, aeval ξ (h_step_16021 i) = (Fin.cons 1 ξ : Fin (n + 1) → K) i := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [h_step_16021]
  have h_step_44739 : ∀ (z : AuxStruct22 n) i, aeval z (h_step_16021 i) = (Fin.cons 1 z : Fin (n + 1) → ℂ) i := by
    intro z i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [h_step_16021]
  have hdom : ∀ b, AuxNs4911 k (fun i => ringHomDef_45 ξ t (G i)) (ringHomDef_45 ξ t (aux_sym_7528 b)) := by
    intro b
    have h := (h_step_6366 b).aux_lem_454 (aeval ξ Δ ^ (e + E) * aeval Y.x B)
    convert h using 1
    · funext i
      simp only [G, map_mul, aeval_eq_of_mvpoly_lem_182 hS hB, aeval_eq_of_mvpoly_lem_172, map_pow, hcons]
      ring
    · simp only [aux_sym_7528, map_mul, map_pow, aeval_eq_of_mvpoly_lem_182 hS hA, aeval_eq_lem_60 hS, ← hsA]
      ring
  choose c hc using fun b => hBD k K (Fin (n + 1)) n ξ t Δ Z (aux_sym_7528 b) G aux_sym_5944 (hdom b)
  refine ⟨(Y.M + 1 : ℝ) ^ E * (n + 1) * ∑ b, |c b|, fun p hp => ?_⟩
  have hD : eval p.1 Z.aux_sym_8326 ≠ 0 := hp.2
  have h_step_49276 : aeval p.1 Δ = eval p.1 Z.aux_sym_8326 := by rw [aux_sym_5944.1, alg_hom_complex_eq_of_mvpoly_lem_10]
  have h_step_34296 : ∀ b, auxDef_11006 p (aux_sym_7528 b) = eval p.1 Z.aux_sym_8326 ^ e * eval (u.aux_sym_296 p) (map (algebraMap k ℂ)
      A) *
      (eval p.1 Z.aux_sym_8326 * u.aux_sym_296 p b) ^ E := by
    intro b
    simp only [aux_sym_7528, map_mul, map_pow, alg_hom_complex_eq_of_mvpoly_lem_7 he hnum hp hA, eval_eq_of_complex_lem_22 he hnum hp]
  have h_step_15045 : ∀ i, auxDef_11006 p (G i) = eval p.1 Z.aux_sym_8326 ^ e * eval (u.aux_sym_296 p) (map (algebraMap k ℂ) B)
      *
      (eval p.1 Z.aux_sym_8326 ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, alg_hom_complex_eq_of_mvpoly_lem_7 he hnum hp hB, poly_aeval_eq_of_mvpoly_lem_24, map_pow, h_step_44739, h_step_49276]
  obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => ‖u.aux_sym_296 p b‖ ^ 2)
      Finset.univ_nonempty
  have h_step_40844 : 0 ≤ aux_sym_1914 (u.aux_sym_296 p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_step_36865 : aux_sym_1914 (u.aux_sym_296 p) ≤ (Y.M + 1 : ℝ) * ‖u.aux_sym_296 p b‖ ^ 2 := by
    calc aux_sym_1914 (u.aux_sym_296 p) ≤ ∑ _i : Fin (Y.M + 1), ‖u.aux_sym_296 p b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval (u.aux_sym_296 p) (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval (u.aux_sym_296 p) (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← eq_of_mvpoly_poly_lem_27, h_step_34296, h_step_15045, aux_sym_1914] at h1
  have hX : ‖eval p.1 Z.aux_sym_8326 ^ e * eval (u.aux_sym_296 p) (map (algebraMap k ℂ) A) * (eval p.1 Z.aux_sym_8326 *
      u.aux_sym_296 p b) ^ E‖ ^ 2
      = (‖eval p.1 Z.aux_sym_8326‖ ^ 2) ^ (e + E) * (a * (‖u.aux_sym_296 p b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.aux_sym_8326 ^ e * eval (u.aux_sym_296 p) (map (algebraMap k ℂ) B) *
      (eval p.1 Z.aux_sym_8326 ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.aux_sym_8326‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.aux_sym_8326‖ ^ 2) ^ (e + E) := by positivity
  have h2 : a * (‖u.aux_sym_296 p b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.aux_sym_8326‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + aux_sym_1914 p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + aux_sym_1914 p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (complex_norm_le_lem_52 p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have h_step_30850 : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| := Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg
      _)
    (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + aux_sym_1914 p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ h_step_30850)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have h_step_25177 : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + aux_sym_1914 p.1) ^ j := pow_nonneg (by linarith) _
  calc a * aux_sym_1914 (u.aux_sym_296 p) ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖u.aux_sym_296 p b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_40844 h_step_36865 E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖u.aux_sym_296 p b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + aux_sym_1914 p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + aux_sym_1914 p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + aux_sym_1914 p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end aux_sym_5167.AuxNs5459.AuxNs4029

namespace aux_sym_5167.AuxNs5459

open AuxNs4029 in
theorem aux_lem_5092 : auxDef_8565 := by
  intro hBD h_step_8232 k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC h_step_54397 hm hj hs h_step_6366
  classical
  obtain ⟨aux_sym_5944, he, hnum⟩ := h_step_54397
  choose S h_step_49537 hS using hnum
  obtain ⟨e, B, F, hB, hF, h_step_24503, hz⟩ := aux_lem_11871 Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have h_step_43167 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [h_step_43167]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := aux_sym_385 hBD Y aux_sym_5944 he S h_step_49537 hS h_step_6366 (hF (.inr 2)) hB1 hsA
  have aux_sym_2202 := aux_lem_593 Y hC aux_sym_5944 he S h_step_49537 hS hB hF h_step_24503 (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, h_step_43167]
    exact mul_ne_zero (mul_ne_zero hs h_step_24503) h_step_24503
  obtain ⟨S₀, h₀, hh₀, h_step_11691⟩ := aux_sym_5944.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have h_step_13117 : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀, fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by
      simpa using h)),
    fun p hp hph => h_step_8232 Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj aux_sym_2202 hc p hp
        ?_⟩
  have aux_sym_1515 : ringHomDef_45 ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      ringHomDef_45 ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, aeval_eq_of_mvpoly_lem_182 hS h_step_13117, eq_of_mvpoly_poly_lem_56 ξ t S₀, ← h_step_11691, aeval_eq_of_mvpoly_lem_172, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have h_step_32494 := aux_sym_5944.eq_of_mvpoly_poly_lem_49 aux_sym_1515 hp
  rw [map_mul (auxDef_11006 p), alg_hom_complex_eq_of_mvpoly_lem_7 he h_step_49537 hp h_step_13117, poly_aeval_eq_of_mvpoly_lem_24, map_mul (aeval p.1),
      map_pow (aeval p.1),
    show aeval p.1 Δ = eval p.1 Z.aux_sym_8326 by rw [aux_sym_5944.1, alg_hom_complex_eq_of_mvpoly_lem_10], ← alg_hom_complex_eq_of_mvpoly_lem_10 p.1 h₀,
    map_mul (map (algebraMap k ℂ))] at h_step_32494
  intro h0
  rw [h0, mul_zero, zero_mul] at h_step_32494
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph h_step_32494.symm

end aux_sym_5167.AuxNs5459
