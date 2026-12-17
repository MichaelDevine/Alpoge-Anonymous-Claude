import Proofs.WittVector.WittMvpolyMatrix63

section

noncomputable section

namespace aux_sym_4781.aux_sym_9190.AuxNs896

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open Fintype (card)

private lemma eq_of_witt_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aux_sym_8528.wittMvpolyRingHomDef p K x (rename f P) = aux_sym_8528.wittMvpolyRingHomDef p K (x ∘ f) P := by
  simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_rename]

private lemma witt_coeff_of_mvpoly_lem_6 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (aux_sym_8528.wittMvpolyRingHomDef p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_8528.wittMvpolyRingHomDef, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X]

private lemma mvpoly_matrix_eq_of_witt_lem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det = rename e (aux_sym_343 ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [wittMvpolyPrimeDef_52, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, aux_sym_343, AlgHom.map_det]
  rfl

private lemma coeff_eq_lem_184 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K a).coeff 0 = X (auxDef_8925 m a) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma coeff_eq_lem_32 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (auxDef_3207 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [aux_sym_3790, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma coeff_finsupp_eq_of_mvpoly_lem_19 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n M) (q :
        aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * aux_sym_8528.auxDef_1566 p v) * y v = eval₂ (aeval x₀).toRingHom g (η
        v))
    (hw : aux_sym_6310.AuxNs5760 (aux_sym_8528.auxDef_1566 p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvpolyCoeffFinsuppDef_6 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b)) * ∏ v ∈ b.support,
            y v ^ b v := by
  unfold mvpolyCoeffFinsuppDef_6
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have aux_sym_600 : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * aux_sym_8528.auxDef_1566 p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, aux_sym_600]
  have aux_sym_8200 : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * aux_sym_8528.auxDef_1566 p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (aux_sym_8528.auxDef_1566 p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have aux_sym_5406 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (aux_sym_8528.auxDef_1566 p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (aux_sym_8528.auxDef_1566 p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [aux_sym_8200, ← aux_sym_5406]
  ring

section Degree

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma aux_lem_8183 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_52 p dep K ω γ) :
    Q ∈ submoduleDef_52 p dep K ω γ' :=
  aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha)

private lemma aux_mem_lem_1655 : (1 : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω 0 := by
  classical
  refine aux_iff_lem_1923.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [aux_sym_377]

private lemma sum_prod_mem_of_finset_lem_38 {α : Type} (s : Finset α) (f : α → AuxStruct4 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDef_52 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ submoduleDef_52 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_mem_lem_1655 : (1 : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_mem_lem_766 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma aux_mem_lem_653 (v : aux_sym_384 dep) (c : ℕ) :
    (X v ^ c : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω (c * (ω v.1.1 * aux_sym_3308 p v)) := by
  classical
  refine aux_iff_lem_1923.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

end Degree

private lemma finsupp_sum_eq_lem_26 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [aux_sym_8528.auxDef_4189, hi']]
  simp [aux_sym_8528.auxDef_4189]

private lemma ideal_card_mem_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : aux_sym_3628 p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ submoduleDef_52 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_37899 : ∀ (k : ν) (j : Fin M),
      aux_sym_3308 p (auxDef_3207 M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [finsupp_sum_eq_lem_26] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (auxDef_3207 M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine aux_lem_8183 ?_ (sum_prod_mem_of_finset_lem_38 _ _ _ fun k _ => sum_prod_mem_of_finset_lem_38 _ _ _ fun j _ =>
      aux_mem_lem_653 (auxDef_3207 M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [h_step_37899]; simp))
  · simp only [map_prod, map_pow, aux_lem_23598, hg]
    rfl

private lemma ideal_card_mem_of_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : aux_sym_3628 p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ submoduleDef_52 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (ideal_card_mem_of_mvpoly_lem e R f g hg L b (hT b hb))

theorem aux_lem_31430 : wittMvpolyMatrixDef_8 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw h_step_17180
  set U := aux_sym_3790 p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : aux_sym_3628 p (Fin (card (σ ⊕ ν))) (aux_sym_8528.auxDef_4972 K (2 ^ l + 1) (σ ⊕ ν)) :=
      fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (aux_sym_8528.wittMvpolyRingHomDef p K x (Matrix.of
      fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff 0 =
      (aux_sym_8528.wittMvpolyRingHomDef p K U (aux_sym_343 ρ)).coeff 0 := by
    rw [mvpoly_matrix_eq_of_witt_lem, eq_of_witt_mvpoly_lem_2, hxe]
  have h_step_46560 : aeval (fun l => (x l).coeff 0) (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) =
      (aux_sym_8528.wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff 0 :=
    witt_coeff_of_mvpoly_lem_6 x _
  have hlift : (aux_sym_8528.wittMvpolyRingHomDef p K U (aux_sym_343 ρ)).coeff 0 ^ (2 * w) * mvpolyCoeffFinsuppDef_2 p K e (2 ^ l)
      D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (aux_sym_8528.wittMvpolyRingHomDef p K x (wittMvpolyPrimeDef_52 e ρ v'.1)).coeff (v'.2 + 1))
        (mvpolyCoeffFinsuppDef_6 p K D w (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) η q) := by
    rw [coeff_finsupp_eq_of_mvpoly_lem_19 D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_step_46560]; exact hη _ x v) hw, h_step_46560, hΔ]
    refine congrArg (_ * ·) ?_
    unfold mvpolyCoeffFinsuppDef_2
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_step_55918 : (aeval
        fun i => (X (auxDef_8925 (2 ^ l) (e.symm i)) :
            aux_sym_8528.auxDef_4972 K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => auxDef_8925 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, coeff_eq_lem_184, coeff_eq_lem_32, h_step_55918]
  unfold mvpolyDef_336
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine ideal_card_mem_of_mvpoly_lem_2 e
      (fun i => aux_sym_8528.wittMvpolyRingHomDef p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show wittMvpolyPrimeDef_52 e ρ (e (.inr k)) = rename e (ρ k) by simp [wittMvpolyPrimeDef_52],
      eq_of_witt_mvpoly_lem_2, hxe]
  · have aux_sym_3246 : ¬ ∃ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^
      2 ^ l :=
      fun h => (mem_support_iff.1 hb) (h_step_17180 b h)
    simp only [not_exists, not_lt] at aux_sym_3246
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (aux_sym_3246 i)

end aux_sym_4781.aux_sym_9190.AuxNs896
