import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly112

noncomputable section

namespace aux_sym_5167.AuxNs3700

open MvPolynomial NumberField Module Height V V.aux_sym_7037 AuxNs228 AuxNs5459 aux_sym_7962.Cone aux_sym_7962.AuxNs2938

namespace aux_sym_9432

def aux_decl_269 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem le_of_mvpoly_lem_88 {σ : Type} (p q : MvPolynomial σ ℤ) : aux_decl_269 (p + q) ≤ aux_decl_269 p + aux_decl_269 q := by
  classical
  unfold aux_decl_269
  calc ∑ d ∈ (p + q).support, ((p + q).coeff d).natAbs
      ≤ ∑ d ∈ p.support ∪ q.support, ((p + q).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ d ∈ p.support ∪ q.support, ((p.coeff d).natAbs + (q.coeff d).natAbs) := by
        gcongr with d; simpa using Int.natAbs_add_le (p.coeff d) (q.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]
        · symm; refine Finset.sum_subset Finset.subset_union_right ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]

theorem aux_lem_2979 {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : aux_decl_269 (monomial d a) ≤ a.natAbs := by
  classical
  unfold aux_decl_269
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem sum_le_of_finset_lem_11 {σ α : Type} (s : Finset α) (f : α → σ →₀ ℕ) (a : α → ℤ) :
    aux_decl_269 (∑ x ∈ s, monomial (f x) (a x)) ≤ ∑ x ∈ s, (a x).natAbs := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [aux_decl_269]
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (le_of_mvpoly_lem_88 _ _).trans (Nat.add_le_add (aux_lem_2979 _ _) ih)

theorem le_of_mvpoly_lem_60 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : aux_decl_269 (rename f P) ≤ aux_decl_269 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [rename_monomial]
  exact sum_le_of_finset_lem_11 _ _ _

def dim (M g : ℕ) : ℕ := (M + 1) * (g + 2) - 1

theorem aux_eq_lem_7440 (M g : ℕ) : dim M g + 1 = (M + 1) * (g + 2) := by
  unfold dim
  have : 0 < (M + 1) * (g + 2) := by positivity
  omega

def aux_sym_204 (M g : ℕ) (b : Fin (M + 1)) : Fin (M + 1) × Fin (g + 2) ≃ Fin (dim M g + 1) :=
  (Equiv.swap (b, 0) (0, 0)).trans (finProdFinEquiv.trans (finCongr (aux_eq_lem_7440 M g).symm))

theorem aux_eq_zero_lem_196 (M g : ℕ) (b : Fin (M + 1)) : aux_sym_204 M g b (b, 0) = 0 := by
  ext; simp [aux_sym_204]

def mono (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) : Fin (dim M g + 1) →₀ ℕ :=
  Finsupp.single (aux_sym_204 M g b (c, ⟨min (m none) (g + 1), by omega⟩)) 1 +
    ∑ i, Finsupp.single (aux_sym_204 M g b (i, 0)) (m (some i))

def aux_sym_79 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (dim M g + 1)) ℤ :=
  ∑ m ∈ P.support, monomial (mono M g b c m) (P.coeff m)

theorem le_of_mvpoly_option_lem (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aux_decl_269 (aux_sym_79 M g b c P) ≤ aux_decl_269 P :=
  sum_le_of_finset_lem_11 _ _ _

theorem mvpoly_sum_le_of_option_lem {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {m} (hm : m ∈ P.support) :
    m none + ∑ i, m (some i) ≤ P.totalDegree := by
  refine le_trans (le_of_eq ?_) (le_totalDegree hm)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Finsupp.some_apply]

theorem sum_eq_of_option_lem (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) :
    (mono M g b c m).degree = 1 + ∑ i, m (some i) := by
  simp [mono, map_sum]

theorem mvpoly_le_of_option_lem_12 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    (aux_sym_79 M g b c P).totalDegree ≤ P.totalDegree + 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have h1 := mvpoly_sum_le_of_option_lem P hm
  have h2 : ((mono M g b c m).sum fun _ => id) = (mono M g b c m).degree := rfl
  rw [h2, sum_eq_of_option_lem]
  omega

theorem of_mvpoly_option_lem_20 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) :
    (aux_sym_79 M g b c P).IsHomogeneous (e + 1) := by
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [sum_eq_of_option_lem]
  have := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
  simp [Finsupp.some_apply] at this
  omega

theorem aeval_eq_of_mvpoly_option_lem_2 {R : Type} [CommRing R] (M g : ℕ) (b c : Fin (M + 1))
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (hP : P.totalDegree ≤ g + 1)
    (z : Fin (dim M g + 1) → R) (t : R) (w : Fin (M + 1) → R)
    (hz : ∀ i l, z (aux_sym_204 M g b (i, l)) = t ^ (l : ℕ) * w i) :
    aeval z (aux_sym_79 M g b c P) = w c * aux_sym_42 t w P := by
  classical
  rw [aux_sym_79, map_sum, aux_sym_42]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hl : m none ≤ g + 1 := by have := mvpoly_sum_le_of_option_lem P hm; omega
  have hL : ((mono M g b c m).prod fun k n => z k ^ n) =
      t ^ m none * w c * ∏ i, w i ^ m (some i) := by
    rw [mono, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index, hz, min_eq_left hl]
    try ring
  have hR : (m.prod fun o n => (o.elim t w) ^ n) = t ^ m none * ∏ i, w i ^ m (some i) := by
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Finsupp.some_apply]
  rw [aeval_monomial, aeval_monomial, hL, hR]
  ring

theorem le_of_mvpoly_lem_25 {σ : Type} (p q : MvPolynomial σ ℤ) : aux_decl_269 (p - q) ≤ aux_decl_269 p + aux_decl_269 q := by
  rw [sub_eq_add_neg]
  refine (le_of_mvpoly_lem_88 _ _).trans (le_of_eq ?_)
  simp [aux_decl_269, support_neg]

theorem mvpoly_le_lem_116 {σ : Type} (a c : σ) (k l : ℕ) :
    aux_decl_269 (X a ^ k * X c ^ l : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
  simpa using aux_lem_2979 (Finsupp.single a k + Finsupp.single c l) (1 * 1)

def lift {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F) :
    Fin (dim M g + 1) → F :=
  fun k => θ ^ ((aux_sym_204 M g b).symm k).2.val * ((y b)⁻¹ • y) ((aux_sym_204 M g b).symm k).1

theorem aux_eq_lem_16473 {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F)
    (i l) :
    lift M g b θ y (aux_sym_204 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i := by
  simp [lift]

theorem le_of_number_field_lem_117 {F : Type} [Field F] [NumberField F] (M g : ℕ) (b : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F) (hb : y b ≠ 0) : logHeight y ≤ logHeight (lift M g b θ y) := by
  have h1 : ((y b)⁻¹ • y) = lift M g b θ y ∘ fun i => aux_sym_204 M g b (i, 0) := by
    funext i; simp [aux_eq_lem_16473]
  calc logHeight y = logHeight ((y b)⁻¹ • y) :=
        (logHeight_smul_eq_logHeight _ (inv_ne_zero hb)).symm
    _ = logHeight (lift M g b θ y ∘ fun i => aux_sym_204 M g b (i, 0)) := by rw [h1]
    _ ≤ _ := logHeight_comp_le _ _

theorem aux_eq_lem_9193 {R : Type} [CommRing R] {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) (t c : R)
    (w : Fin (M + 1) → R) :
    aux_sym_42 t (c • w) P = c ^ e * aux_sym_42 t w P := by
  classical
  simp only [aux_sym_42]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  simp [Finsupp.some_apply] at hw
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.some_apply, ← hw]
  ring

def rel (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) : MvPolynomial (Fin (dim M g + 1)) ℤ :=
  X (aux_sym_204 M g b (i, l)) ^ 1 * X (aux_sym_204 M g b (b, 0)) ^ (l : ℕ) -
    X (aux_sym_204 M g b (b, 1)) ^ (l : ℕ) * X (aux_sym_204 M g b (i, 0)) ^ 1

theorem aux_lem_30374 (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) :
    aux_sym_388 (g + 2) (rel M g b i l) := by
  have hl := l.isLt
  constructor
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;> simp only [totalDegree_X_pow] <;> omega
  · refine (le_of_mvpoly_lem_25 _ _).trans ?_
    have h1 := mvpoly_le_lem_116 (aux_sym_204 M g b (i, l)) (aux_sym_204 M g b (b, 0)) 1 l
    have h2 := mvpoly_le_lem_116 (aux_sym_204 M g b (b, 1)) (aux_sym_204 M g b (i, 0)) l 1
    have h3 : 2 ≤ 2 ^ (g + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by unfold aux_decl_269 at h1 h2 ⊢; omega) h3

theorem aux_lem_1077 (G G' : ℕ → ℕ) (h : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G ((g + 2) ^ (g + 3) + d) ≤ G' (g + d) := by
  obtain ⟨⟨hmono, h_step_52168⟩, aux_sym_6565⟩ := h
  have aux_sym_8526 : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (h_step_52168 x)
  have h1 : (g + 2) ^ (g + 3) + d ≤ G (g + d) := by
    refine le_trans ?_ (h_step_52168 (g + d))
    have e1 : (g + 2) ^ (g + 3) + d ^ (g + 3) ≤ (g + 2 + d) ^ (g + 3) :=
      pow_add_pow_le (by positivity) (by positivity) (by omega)
    have e2 : d ≤ d ^ (g + 3) := Nat.le_self_pow (by omega) d
    have aux_sym_7858 : (g + 2 + d) ^ (g + 3) ≤ (g + d + 2) ^ (g + d + 2) := by
      rw [show g + 2 + d = g + d + 2 by omega]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_step_16576 := hmono.monotone_iterate_of_le_map (aux_sym_8526 (g + d))
  calc G ((g + 2) ^ (g + 3) + d) ≤ G (G (g + d)) := hmono h1
    _ = G^[2] (g + d) := rfl
    _ ≤ G^[99] (g + d) := h_step_16576 (by norm_num)
    _ ≤ G' (g + d) := aux_sym_6565 _

theorem aeval_eq_of_mvpoly_option_lem_6 {F : Type} [Field F] (M g : ℕ) (b c : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {e : ℕ} (hP : AuxNs2025 g e P) :
    aeval (lift M g b θ y) (aux_sym_79 M g b c P) = (y b)⁻¹ * y c * ((y b)⁻¹ ^ e * aux_sym_42 θ y P) := by
  rw [aeval_eq_of_mvpoly_option_lem_2 M g b c P (by have := hP.2.1; omega) _ θ ((y b)⁻¹ • y)
    (fun i l => aux_eq_lem_16473 M g b θ y i l), aux_eq_lem_9193 P hP.1]
  simp

theorem sum_le_lem_135 {α : Type} (P Q : α → Prop) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hQ : {a | Q a}.Finite) (h : ∀ a, P a → Q a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ᶠ (a) (_ : Q a), f a := by
  have hP : {a | P a}.Finite := hQ.subset (fun a ha => h a ha)
  have e1 := finsum_mem_eq_finite_toFinset_sum f hP
  have e2 := finsum_mem_eq_finite_toFinset_sum f hQ
  simp only [Set.mem_ofPred_eq] at e1 e2
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro a; simpa using h a) (fun a _ _ => hf a)

theorem aux_le_lem_100 {F : Type} [Field F] [NumberField F] {M r : ℕ} (g : ℕ) (θ : 𝓞 F)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hB : ∀ j, AuxNs2025 g (e j) (B j)) (y : Fin (M + 1) → F) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (hj : ∃ j, aux_sym_42 (θ : F) y (B j) ≠ 0) :
    aux_decl_297 (fun j : Fin (r * (M + 1)) =>
        aux_sym_79 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (lift M g b (θ : F) y) ≤
        auxDef_20 (θ : F) B e y := by
  classical
  obtain ⟨aux_sym_3336, hj0⟩ := hj
  unfold aux_decl_297 auxDef_20
  refine sum_le_lem_135 _ _ _ (fun v => Real.log_natCast_nonneg _) ?_ ?_
  · refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F)
      (aux_sym_42 (θ : F) y (B aux_sym_3336))⁻¹).union (Set.finite_iUnion fun b' =>
        IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) (y b'))).subset ?_
    intro v aux_sym_6589
    obtain ⟨b', hb'⟩ := aux_sym_6589 aux_sym_3336
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, IsDedekindDomain.HeightOneSpectrum.Support,
      Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hc
    have h1 : 1 ≤ v.valuation F (aux_sym_42 (θ : F) y (B aux_sym_3336)) := by
      by_contra h; push Not at h
      have := ((v.valuation F).one_lt_val_iff (inv_ne_zero hj0)).mpr (by rwa [inv_inv])
      exact absurd hc.1 (not_le.mpr this)
    have h2 : v.valuation F (y b') ^ e aux_sym_3336 ≤ 1 := pow_le_one' (hc.2 b') _
    exact absurd (lt_of_lt_of_le hb' h2) (not_lt.mpr h1)
  · intro v aux_sym_6589 j
    set ν := v.valuation F with hν
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => ν (y c)) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := aux_sym_6589 (finProdFinEquiv (j, c))
    simp only [Equiv.symm_apply_apply] at hk
    rw [aeval_eq_of_mvpoly_option_lem_6 M g b c (θ : F) y (B j) (hB j)] at hk
    refine ⟨c, ?_⟩
    have h_step_37396 : ν (θ : F) ≤ 1 := v.valuation_le_one θ
    have hyk : ν (lift M g b (θ : F) y k) ≤ ν ((y b)⁻¹ * y c) := by
      obtain ⟨⟨i, l⟩, rfl⟩ := (aux_sym_204 M g b).surjective k
      rw [aux_eq_lem_16473]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
      calc ν (θ : F) ^ (l : ℕ) * (ν (y b)⁻¹ * ν (y i)) ≤ 1 * (ν (y b)⁻¹ * ν (y c)) :=
            mul_le_mul' (pow_le_one' h_step_37396 _) (mul_le_mul' le_rfl (hc i (Finset.mem_univ _)))
        _ = _ := one_mul _
    have hvb : ν (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ ^ e j * aux_sym_42 (θ : F) y (B j)) <
        ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ * y c) ^ e j := by
      rw [← map_mul, ← pow_succ']
      exact lt_of_lt_of_le hk (pow_le_pow_left' hyk _)
    have aux_sym_5944 : ν ((y b)⁻¹ * y c) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have h2 := (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr aux_sym_5944)).mp h1
    have hV : ν (aux_sym_42 (θ : F) y (B j)) =
        ν (y b) ^ e j * ν ((y b)⁻¹ ^ e j * aux_sym_42 (θ : F) y (B j)) := by
      rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
    have hyc : ν (y c) = ν (y b) * ν ((y b)⁻¹ * y c) := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [hV, hyc, mul_pow]
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero _ hvb))).mpr h2

def aux_sym_240 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) : AuxStruct22 (M + 1) →L[ℂ] AuxStruct22 (dim M g + 1) :=
  ContinuousLinearMap.pi fun k =>
    (t ^ ((aux_sym_204 M g b).symm k).2.val) • ContinuousLinearMap.proj ((aux_sym_204 M g b).symm k).1

theorem aux_eq_lem_552 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : AuxStruct22 (M + 1)) (k) :
    aux_sym_240 M g b t w k = t ^ ((aux_sym_204 M g b).symm k).2.val * w ((aux_sym_204 M g b).symm k).1 := by
  simp [aux_sym_240]

def aux_sym_111 (g : ℕ) (t : ℂ) : ℝ := ∑ l : Fin (g + 2), (‖t‖ ^ (l : ℕ)) ^ 2

theorem lt_of_complex_lem_3 (g : ℕ) (t : ℂ) : 0 < aux_sym_111 g t := by
  unfold aux_sym_111
  refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun l : Fin (g + 2) => (‖t‖ ^ (l : ℕ)) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (g + 2)))))
  simp

theorem eq_of_complex_lem_610 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : AuxStruct22 (M + 1)) :
    aux_sym_1914 (aux_sym_240 M g b t w) = aux_sym_111 g t * aux_sym_1914 w := by
  unfold aux_sym_1914 aux_sym_111
  rw [← (aux_sym_204 M g b).sum_comp, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [aux_eq_lem_552, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_pow, mul_pow]

theorem complex_eq_lem_650 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : AuxStruct22 (M + 1)) :
    star (aux_sym_240 M g b t u) ⬝ᵥ aux_sym_240 M g b t V = (aux_sym_111 g t : ℂ) * (star u ⬝ᵥ V) := by
  unfold aux_sym_111 dotProduct
  rw [← (aux_sym_204 M g b).sum_comp, Complex.ofReal_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [aux_eq_lem_552, Equiv.symm_apply_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul',
    star_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h : (star t) ^ (l : ℕ) * t ^ (l : ℕ) = ((‖t‖ ^ (l : ℕ)) ^ 2 : ℝ) := by
    rw [← mul_pow, Complex.star_def, Complex.conj_mul']; push_cast; ring
  calc (star t) ^ (l : ℕ) * star (u i) * (t ^ (l : ℕ) * V i)
      = ((star t) ^ (l : ℕ) * t ^ (l : ℕ)) * (star (u i) * V i) := by ring
    _ = _ := by rw [h]

theorem eq_of_complex_lem_46 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : AuxStruct22 (M + 1)) :
    aux_decl_566 (aux_sym_240 M g b t u) (aux_sym_240 M g b t V) = aux_decl_566 u V := by
  unfold aux_decl_566
  rw [eq_of_complex_lem_610, eq_of_complex_lem_610, complex_eq_lem_650, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_of_complex_lem_3 g t)]
  have h := (lt_of_complex_lem_3 g t).ne'
  rw [show aux_sym_111 g t * aux_sym_1914 u * (aux_sym_111 g t * aux_sym_1914 V) - (aux_sym_111 g t * ‖star u ⬝ᵥ V‖) ^ 2 =
      aux_sym_111 g t ^ 2 * (aux_sym_1914 u * aux_sym_1914 V - ‖star u ⬝ᵥ V‖ ^ 2) by ring,
    show (aux_sym_111 g t * aux_sym_1914 u) ^ 2 = aux_sym_111 g t ^ 2 * aux_sym_1914 u ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 h)]

theorem deriv_eq_of_complex_dist_lem (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (f : ℂ → AuxStruct22 (dim M g + 1))
    (f₀ : ℂ → AuxStruct22 (M + 1)) (hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = aux_sym_240 M g b t (f₀ z)) :
    deriv f 0 = aux_sym_240 M g b t (deriv f₀ 0) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hd : HasDerivAt f₀ (deriv f₀ 0) 0 :=
    ((hf₀ 0 (Metric.mem_ball_self one_pos)).differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt (fun z => aux_sym_240 M g b t (f₀ z)) (aux_sym_240 M g b t (deriv f₀ 0)) 0 :=
    (aux_sym_240 M g b t).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (h2.congr_of_eventuallyEq (Filter.eventually_of_mem h0 h)).deriv

theorem of_mvpoly_aeval_lem_7 {K : Type} [Field K] [CharZero K] (t : K) (H : MvPolynomial (Fin 1) ℤ)
    (hH : H ≠ 0) (h : aeval (fun _ => t) H = 0) : IsIntegral ℚ t := by
  by_contra hni
  have aux_sym_6778 : Transcendental ℤ t := fun halg =>
    hni (halg.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
  have hind : AlgebraicIndependent ℤ (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr aux_sym_6778
  exact hH (hind (by rw [map_zero]; exact h))

theorem complex_mem_of_poly_ring_hom_lem {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (t : K) (θ : F)
    (σ : F →+* ℂ) (hint : IsIntegral ℚ t)
    (h : ∀ P : Polynomial ℤ, Polynomial.aeval t P = 0 → Polynomial.aeval θ P = 0) :
    σ θ ∈ (minpoly ℚ t).aroots ℂ := by
  obtain ⟨c, hc, aux_sym_5060⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ t)
  have h1 := h _ (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ t) (minpoly.aeval ℚ t))
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h3 : Polynomial.aeval θ (minpoly ℚ t) = 0 := by
    have h2 : Polynomial.aeval θ (c • minpoly ℚ t) = 0 := by
      rw [← aux_sym_5060, Polynomial.aeval_map_algebraMap]; exact h1
    rw [map_zsmul, zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hc0)
  refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom θ (minpoly ℚ t)
  rw [h3, map_zero] at this
  exact this

theorem of_number_field_mvpoly_lem_22 {F : Type} [Field F] [NumberField F] {M r s : ℕ} (g g' : ℕ) (hg' : g + 2 ≤ g')
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hE : ∀ i, AuxNs2025 g (a i) (E i)) (hB : ∀ j, AuxNs2025 g (e j) (B j))
    (σ : F →+* ℂ) (θ : F) (hθ : aux_sym_6190 g ![θ]) (h_step_26619 : AuxNs296 (aux_decl_194 (σ θ) E B) g)
    (y : Fin (M + 1) → F) (h_step_40408 : ∀ i, aux_sym_42 θ y (E i) = 0) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (X : AuxNs2966 (dim M g)) (aux_sym_2720 : AuxNs3351 X.x (lift M g b θ y))
    (hrel : ∀ ρ, aux_sym_388 g' ρ → aeval (lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    intermediateFieldMvpolyRingHomDef_2 X (fun j : Fin (r * (M + 1)) => aux_sym_79 M g b (finProdFinEquiv.symm j).2
      (B (finProdFinEquiv.symm j).1)) g' := by
  classical
  have aux_sym_7917 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (dim M g + 1)) ℤ}, h ≤ g' → aux_sym_388 h ρ →
      aux_sym_388 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, lift M g b θ y (aux_sym_204 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    aux_eq_lem_16473 M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (aux_sym_204 M g b (b, 1)) with ht'
  have hx0 : X.x (aux_sym_204 M g b (b, 0)) = 1 := by rw [aux_eq_zero_lem_196]; exact X.one
  have hx : ∀ i l, X.x (aux_sym_204 M g b (i, l)) = t' ^ (l : ℕ) * X.x (aux_sym_204 M g b (i, 0)) := by
    intro i l
    have h := hrel (rel M g b i l) (aux_sym_7917 hg' (aux_lem_30374 M g b i l)) (by
      simp only [rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_step_8519, h_step_53716, h_step_13816⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => aux_sym_204 M g b (b, 1)) H)
      (aux_sym_7917 (by omega) ⟨(totalDegree_rename_le _ _).trans h_step_53716.1, (le_of_mvpoly_lem_60 _ _).trans h_step_53716.2⟩) (by
        have hc : (lift M g b θ y ∘ fun _ => aux_sym_204 M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_step_13816)
    rw [aeval_rename] at h
    exact of_mvpoly_aeval_lem_7 t' H h_step_8519 h
  have aux_sym_5102 : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine complex_mem_of_poly_ring_hom_lem t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (aux_sym_204 M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (lift M g b θ y))
      (MvPolynomial.X (aux_sym_204 M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := aux_sym_2720 _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, aux_sym_5102⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  refine ⟨IntermediateField.adjoin ℚ {t'}, σ'.toRingHom,
    IntermediateField.isAlgebraic_adjoin_simple hint, ?_⟩
  intro f hf hS
  have hcomp :
      (σ'.toRingHom).comp (algebraMap ℤ (IntermediateField.adjoin ℚ {t'})) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have aux_sym_2202 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = aux_sym_240 M g b (σ θ) (fun i => f z (aux_sym_204 M g b (i, 0))) ∧
        (fun i => f z (aux_sym_204 M g b (i, 0))) ∈ aux_decl_194 (σ θ) E B := by
    intro z hz
    obtain ⟨h_step_18726, h_step_37423, ⟨j', hj'⟩⟩ := hS z hz
    have h_step_40667 : ∀ i l, f z (aux_sym_204 M g b (i, l)) = (σ θ) ^ (l : ℕ) * f z (aux_sym_204 M g b (i, 0)) := by
      intro i l
      have h := h_step_37423 (MvPolynomial.X (aux_sym_204 M g b (i, l)) -
          MvPolynomial.C (IntermediateField.AdjoinSimple.gen ℚ t' ^ (l : ℕ)) *
            MvPolynomial.X (aux_sym_204 M g b (i, 0))) 1
        ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) (by
          simp only [map_sub, map_mul, aeval_X, aeval_C, map_pow,
            IntermediateField.AdjoinSimple.algebraMap_gen]
          rw [hx i l, sub_self])
      simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, eval₂_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, hσ'] at h
      exact sub_eq_zero.mp h
    have h_step_13798 : f z = aux_sym_240 M g b (σ θ) (fun i => f z (aux_sym_204 M g b (i, 0))) := by
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := (aux_sym_204 M g b).surjective k
      rw [aux_eq_lem_552, Equiv.symm_apply_apply, h_step_40667]
    have aux_sym_1515 : ∀ c (P : MvPolynomial (Option (Fin (M + 1))) ℤ), P.totalDegree ≤ g + 1 →
        aeval (f z) (aux_sym_79 M g b c P) =
          f z (aux_sym_204 M g b (c, 0)) * aux_sym_42 (σ θ) (fun i => f z (aux_sym_204 M g b (i, 0))) P :=
      fun c P hP => aeval_eq_of_mvpoly_option_lem_2 M g b c P hP (f z) (σ θ) _ h_step_40667
    have aux_sym_8036 : (fun i => f z (aux_sym_204 M g b (i, 0))) ≠ 0 := by
      intro h0; apply h_step_18726; rw [h_step_13798, h0, map_zero]
    refine ⟨h_step_13798, aux_sym_8036, ?_, ?_⟩
    · intro i
      have aux_sym_8921 : (E i).totalDegree ≤ g + 1 := by have := (hE i).2.1; omega
      have hX : aux_sym_42 t' (fun i => X.x (aux_sym_204 M g b (i, 0))) (E i) = 0 := by
        have h := hrel (aux_sym_79 M g b b (E i))
          (aux_sym_7917 (h := g + 1) (by omega)
            ⟨(mvpoly_le_of_option_lem_12 M g b b (E i)).trans (by have := (hE i).2.1; omega),
              (le_of_mvpoly_option_lem M g b b (E i)).trans
                ((hE i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩)
          (by rw [aeval_eq_of_mvpoly_option_lem_6 M g b b θ y (E i) (hE i), h_step_40408 i]; simp)
        rw [aeval_eq_of_mvpoly_option_lem_2 M g b b (E i) aux_sym_8921 X.x t' _ hx, hx0, one_mul] at h
        exact h
      obtain ⟨c, hc⟩ := Function.ne_iff.mp aux_sym_8036
      have h := h_step_37423 (MvPolynomial.map (algebraMap ℤ (IntermediateField.adjoin ℚ {t'}))
          (aux_sym_79 M g b c (E i))) (a i + 1) ((of_mvpoly_option_lem_20 M g b c (E i) (hE i).1).map _) (by
        rw [aeval_map_algebraMap, aeval_eq_of_mvpoly_option_lem_2 M g b c (E i) aux_sym_8921 X.x t' _ hx, hX, mul_zero])
      rw [eval₂_map, hcomp, ← aeval_def, aux_sym_1515 c _ aux_sym_8921] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    · refine ⟨(finProdFinEquiv.symm j').1, ?_⟩
      rw [aux_sym_1515 _ _ (by have := (hB (finProdFinEquiv.symm j').1).2.1; omega)] at hj'
      exact right_ne_zero_of_mul hj'
  have h0 := aux_sym_2202 0 (Metric.mem_ball_self one_pos)
  have aux_sym_706 : DifferentiableOn ℂ (fun z => fun i => f z (aux_sym_204 M g b (i, 0))) (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun i => differentiableOn_pi.mp hf _
  have h_step_23862 := h_step_26619 _ aux_sym_706 fun z hz => (aux_sym_2202 z hz).2
  rw [deriv_eq_of_complex_dist_lem M g b (σ θ) f _ aux_sym_706 fun z hz => (aux_sym_2202 z hz).1, h0.1, eq_of_complex_lem_46]
  exact h_step_23862.trans (by exact_mod_cast (by omega : g ≤ g'))

theorem aux_lem_23 (g M r : ℕ) (h : M + r ≤ g) : dim M g + r * (M + 1) + 0 ≤ (g + 2) ^ (g + 3) := by
  have h1 : dim M g ≤ (M + 1) * (g + 2) := Nat.sub_le _ _
  have h2 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) * (g + 2) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul_right _ (by omega)
  have h4 : r * (M + 1) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (g + 2) * (g + 2) + (g + 2) * (g + 2) ≤ (g + 2) ^ 3 := by
    have : 2 ≤ g + 2 := by omega
    calc (g + 2) * (g + 2) + (g + 2) * (g + 2) = 2 * ((g + 2) * (g + 2)) := by ring
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul_right _ this
      _ = (g + 2) ^ 3 := by ring
  calc dim M g + r * (M + 1) + 0 ≤ (g + 2) * (g + 2) + (g + 2) * (g + 2) := by
        rw [add_zero]; exact Nat.add_le_add (h1.trans h3) h4
    _ ≤ _ := h5.trans h2

end aux_sym_9432
theorem aux_sym_9432 : auxDef_9581 := by
  intro _ G G' h_step_51950 h_step_31185 g M r s E a B e hMr hE hB F _ _ σ θ hθ h_step_26619 y hy
  obtain ⟨hy0, h_step_40408, h_step_17361⟩ := hy
  obtain ⟨b, aux_sym_989⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := aux_sym_989
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have h_step_10988 : AuxStruct29 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => aux_sym_9432.aux_sym_79 M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun j => e (finProdFinEquiv.symm j).1 + 1) ![] := by
    refine ⟨aux_sym_9432.aux_lem_23 g M r hMr, fun j => ⟨aux_sym_9432.of_mvpoly_option_lem_20 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (aux_sym_9432.mvpoly_le_of_option_lem_12 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (aux_sym_9432.le_of_mvpoly_option_lem _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_step_44101 : aux_sym_9432.lift M g b (θ : F) y 0 = 1 := by
    rw [← aux_sym_9432.aux_eq_zero_lem_196 M g b, aux_sym_9432.aux_eq_lem_16473]; simp [hb]
  have h_step_6920 : ∃ j, aeval (aux_sym_9432.lift M g b (θ : F) y)
      (aux_sym_9432.aux_sym_79 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨aux_sym_3336, hj0⟩ := h_step_17361
    refine ⟨finProdFinEquiv (aux_sym_3336, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [aux_sym_9432.aeval_eq_of_mvpoly_option_lem_6 M g b b (θ : F) y (B aux_sym_3336) (hB aux_sym_3336)]
    simp [hb, hj0]
  have key := h_step_31185 ((g + 2) ^ (g + 3)) (aux_sym_9432.dim M g) (r * (M + 1)) _ _ h_step_10988 F
    (aux_sym_9432.lift M g b (θ : F) y) h_step_44101 h_step_6920 fun X _ aux_sym_2720 hrel =>
      aux_sym_9432.of_number_field_mvpoly_lem_22 g _ hg2 E a B e hE hB σ (θ : F) hθ h_step_26619 y h_step_40408 b hb X aux_sym_2720 hrel
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := aux_sym_9432.aux_lem_1077 G G' h_step_51950 g (finrank ℚ F) hd
  have hc := aux_sym_9432.aux_le_lem_100 g θ B e hB y b hb h_step_17361
  have h_step_7613 : 0 ≤ aux_decl_297 (fun j : Fin (r * (M + 1)) => aux_sym_9432.aux_sym_79 M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (aux_sym_9432.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (aux_sym_9432.lift M g b (θ : F) y) :=
        aux_sym_9432.le_of_number_field_lem_117 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := mul_le_mul (by exact_mod_cast hG) (by linarith) (by linarith) (by positivity)

end aux_sym_5167.AuxNs3700
