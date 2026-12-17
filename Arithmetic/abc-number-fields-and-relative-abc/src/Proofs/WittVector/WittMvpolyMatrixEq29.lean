import Proofs.WittVector.WittMvpolyMatrix81
import Proofs.MvPolynomial.MvpolyMatrixDetLe32
import Proofs.MvPolynomial.MvpolyPrimeEnnrealLe
import Proofs.WittVector.WittMvpolyRingHom46

section

namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

private lemma mvpoly_aeval_eq_lem_38 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem aux_lem_29770 : mvpolyPrimeFinsuppDef := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : AuxNs536 K (m + 1) ι →ₐ[K] aux_sym_7179 (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => auxDef_8925 m (e.symm i)) (q.coeff b') *
        (∏ i, X (auxDef_8925 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (aux_sym_1715 p i) b')) *
        ∏ v ∈ b'.support, X (auxDef_3207 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_1715 p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => auxDef_8925 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert mvpoly_aeval_eq_lem_38 (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (auxDef_8925 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (aux_sym_1715 p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_1715 p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [auxDef_8925]
    have h3 :
        Φ (∏ v ∈ b'.support, X (auxDef_3207 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [auxDef_3207]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (mvpolyCoeffFinsuppDef_2 p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_1715 p i) b) := by
    unfold mvpolyCoeffFinsuppDef_2
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ aux_sym_8036
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h aux_sym_8036, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, aux_lem_572] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end aux_sym_5167.V.AuxNs391

end

section

noncomputable section

namespace aux_sym_5167.V.AuxNs391

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open Fintype (card)

private lemma eq_of_witt_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    wittMvpolyRingHomDef p K x (rename f P) = wittMvpolyRingHomDef p K (x ∘ f) P := by
  simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_rename]

private lemma witt_coeff_of_mvpoly_lem_6 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (wittMvpolyRingHomDef p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [wittMvpolyRingHomDef, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X]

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
    (η : Fin n × Fin M → aux_sym_7179 (MvPolynomial (Fin n) K) n M) (q : aux_sym_7179 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * aux_sym_10461 p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : aux_sym_6310.AuxNs5760 (aux_sym_10461 p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvpolyCoeffFinsuppDef_6 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (aux_sym_1715 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvpolyCoeffFinsuppDef_6
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have aux_sym_600 : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * aux_sym_10461 p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, aux_sym_600]
  have aux_sym_8200 : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * aux_sym_10461 p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (aux_sym_10461 p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have aux_sym_5406 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (aux_sym_10461 p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (aux_sym_10461 p) b) = aeval x₀ Δ ^ (2 * w) := by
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
    Finsupp.weight (aux_sym_1715 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [aux_sym_1715, hi']]
  simp [aux_sym_1715]

private lemma ideal_card_mem_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : aux_sym_3628 p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (aux_sym_1715 p i) b) :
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
    (T : aux_sym_7179 (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (aux_sym_1715 p i) b) :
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
  set x : aux_sym_3628 p (Fin (card (σ ⊕ ν))) (AuxNs536 K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff 0 =
      (wittMvpolyRingHomDef p K U (aux_sym_343 ρ)).coeff 0 := by
    rw [mvpoly_matrix_eq_of_witt_lem, eq_of_witt_mvpoly_lem_2, hxe]
  have h_step_46560 : aeval (fun l => (x l).coeff 0) (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) =
      (wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff 0 :=
    witt_coeff_of_mvpoly_lem_6 x _
  have hlift : (wittMvpolyRingHomDef p K U (aux_sym_343 ρ)).coeff 0 ^ (2 * w) * mvpolyCoeffFinsuppDef_2 p K e (2 ^ l) D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittMvpolyRingHomDef p K x (wittMvpolyPrimeDef_52 e ρ v'.1)).coeff (v'.2 + 1))
        (mvpolyCoeffFinsuppDef_6 p K D w (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) η q) := by
    rw [coeff_finsupp_eq_of_mvpoly_lem_19 D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_step_46560]; exact hη _ x v) hw, h_step_46560, hΔ]
    refine congrArg (_ * ·) ?_
    unfold mvpolyCoeffFinsuppDef_2
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_step_55918 : (aeval fun i => (X (auxDef_8925 (2 ^ l) (e.symm i)) : AuxNs536 K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => auxDef_8925 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, coeff_eq_lem_184, coeff_eq_lem_32, h_step_55918]
  unfold mvpolyDef_336
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine ideal_card_mem_of_mvpoly_lem_2 e (fun i => wittMvpolyRingHomDef p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show wittMvpolyPrimeDef_52 e ρ (e (.inr k)) = rename e (ρ k) by simp [wittMvpolyPrimeDef_52],
      eq_of_witt_mvpoly_lem_2, hxe]
  · have aux_sym_3246 : ¬ ∃ i, Finsupp.weight (aux_sym_1715 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
      fun h => (mem_support_iff.1 hb) (h_step_17180 b h)
    simp only [not_exists, not_lt] at aux_sym_3246
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (aux_sym_3246 i)

end aux_sym_5167.V.AuxNs391

end

end

section

namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs5246
open Fintype (card)

theorem aux_lem_25603 : auxDef_9385 := by
  intro hU h_step_50472 aux_sym_8036 h_step_17180 h_step_39156 hch h_step_40890 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (wittMvpolyPrimeDef_52 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold wittMvpolyPrimeDef_52
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, h_step_13322, h_step_50157⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (wittMvpolyPrimeDef_52 e ρ) hf
  obtain ⟨q, aux_sym_2439, hc, ht, hw, h_step_43182, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 h_step_40890 η h_step_13322 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_1715 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨mvpolyCoeffFinsuppDef_2 p K e (2 ^ l) (l + 10 * g + 10) q, aux_sym_8036 p K _ _ e _ _ q ht' aux_sym_2439,
    h_step_50472 p K _ _ e _ _ q hc ht', h_step_17180 p K σ ν ρ l y _ _ e η h_step_50157 q ht' hw hk, ?_⟩
  exact h_step_39156 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw h_step_43182

end aux_sym_5167.V.AuxNs391

end

section

namespace aux_sym_5167.V.AuxNs391

theorem aux_lem_5417 : primeDef_133 :=
  aux_lem_25603 aux_lem_27525 aux_lem_19486 aux_lem_29770
    aux_lem_31430 aux_lem_29148

end aux_sym_5167.V.AuxNs391

end
