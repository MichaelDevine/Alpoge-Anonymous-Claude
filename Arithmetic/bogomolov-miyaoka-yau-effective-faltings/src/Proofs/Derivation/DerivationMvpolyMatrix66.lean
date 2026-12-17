import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs1633

open MvPolynomial aux_sym_5167.V.aux_sym_956

section Analysis

variable {N : ℕ}

def aux_decl_266 (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ l, eval y (pderiv l P) • ContinuousLinearMap.proj l

theorem mvpoly_eval_eq_of_complex_lem_7 (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) :
    aux_decl_266 P y v = ∑ l, eval y (pderiv l P) * v l := by
  simp [aux_decl_266]

theorem deriv_eval_of_mvpoly_lem_3 (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (aux_decl_266 P y) y := by
  induction P using MvPolynomial.induction_on
  next a =>
    have : aux_decl_266 (C a) y = 0 := ContinuousLinearMap.ext fun v => by simp [mvpoly_eval_eq_of_complex_lem_7]
    simpa [this] using hasFDerivAt_const a y
  next p q hp hq =>
    have : aux_decl_266 (p + q) y = aux_decl_266 p y + aux_decl_266 q y := ContinuousLinearMap.ext fun v => by
      simp [mvpoly_eval_eq_of_complex_lem_7, Finset.sum_add_distrib, add_mul]
    rw [this]
    exact (hp.add hq).congr_of_eventuallyEq (.of_forall fun x => by simp)
  next p k hp =>
    have : aux_decl_266 (p * X k) y = eval y p • ContinuousLinearMap.proj k + y k • aux_decl_266 p y :=
      ContinuousLinearMap.ext fun v => by
        have e : ∀ l, eval y (pderiv l (p * X k)) =
            (if k = l then eval y p else 0) + y k * eval y (pderiv l p) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
          split_ifs <;> simp
        simp only [mvpoly_eval_eq_of_complex_lem_7, e, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (hp.mul (hasFDerivAt_apply k y)).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem eval_of_mvpoly_lem_13 (P : MvPolynomial (Fin N) ℂ) :
    ContDiff ℂ 1 fun y : Fin N → ℂ => eval y P := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const
  next p q hp hq => simpa using hp.add hq
  next p k hp => simpa using hp.mul (contDiff_apply ℂ ℂ k)

theorem complex_deriv_lem_4 {m : ℕ} {Φ : (Fin N → ℂ) → Fin m → ℂ} {x : Fin N → ℂ}
    (h : DifferentiableAt ℂ Φ x) (v : Fin N → ℂ) (k : Fin m) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun x => Φ x k) x v := by
  have := ((hasFDerivAt_apply k (Φ x)).comp x h.hasFDerivAt).fderiv
  change _ = fderiv ℂ ((fun f : Fin m → ℂ => f k) ∘ Φ) x v
  rw [this]
  rfl

theorem surjective_of_lin_indep_complex_lem {m : ℕ} (f : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : LinearIndependent ℂ fun k l => f (Pi.single l 1) k) : Function.Surjective f := by
  let A := LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  have hA : A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card, Fintype.card_fin]
    convert h using 1
    ext k l
    simp [A, LinearMap.toMatrix'_apply]
  have : LinearMap.range (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e : (LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))).mulVecLin =
        (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have hA' := hA
    simp only [A, Matrix.rank] at hA'
    rw [e] at hA'
    rw [Module.finrank_fin_fun]
    exact hA'
  exact LinearMap.range_eq_top.1 this

end Analysis

section Values

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def aux_sym_177 (X : AuxNs400 L K) (b : Fin (X.M + 1)) (l : Fin (X.M + 1)) : K := X.x l / X.x b

theorem aeval_lem_22 {m e : ℕ} {P : MvPolynomial (Fin m) L} (hP : P.IsHomogeneous e)
    (c : K) (f : Fin m → K) : aeval (fun l => c * f l) P = c ^ e * aeval f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP.degree_eq_sum_deg_support hd
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← he]
  ring

theorem aux_sym_93 {m : ℕ} (D : Derivation L K K) (f : Fin m → K) (P : MvPolynomial (Fin m) L) :
    D (aeval f P) = ∑ l, aeval f (pderiv l P) * D (f l) := by
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  next p k hp =>
    have e : ∀ l, aeval f (pderiv l (p * X k)) =
        (if k = l then aeval f p else 0) + f k * aeval f (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

variable {X : AuxNs400 L K} {b : Fin (X.M + 1)} {y : Fin (X.M + 1) → L} {q : PrimeSpectrum (X.aux_sym_7565 b)}
  {ev : aux_decl_367 q →ₐ[L] L}

theorem alg_hom_lem_53 (c : L) : AuxNs2277 X (algebraMap L K c) y c :=
  ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

theorem aux_lem_7778 (hb : y b = 1) (l : Fin (X.M + 1)) : AuxNs2277 X (aux_sym_177 X b l) y (y l) :=
  ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb],
    by simp [aux_sym_177], by simp [hb]⟩

section aux_sym_9184

variable (aux_sym_398 : ∀ r v, AuxNs2277 X r y v ↔ ∃ h : r ∈ aux_decl_367 q, ev ⟨r, h⟩ = v)
include aux_sym_398

theorem aux_eq_lem_9056 {r : K} {v v' : L} (h1 : AuxNs2277 X r y v) (h2 : AuxNs2277 X r y v') : v = v' := by
  obtain ⟨_, e1⟩ := (aux_sym_398 r v).1 h1
  obtain ⟨_, e2⟩ := (aux_sym_398 r v').1 h2
  exact e1.symm.trans e2

theorem aux_lem_7514 {r s : K} {a c : L} (h1 : AuxNs2277 X r y a) (h2 : AuxNs2277 X s y c) :
    AuxNs2277 X (r + s) y (a + c) := by
  obtain ⟨m1, e1⟩ := (aux_sym_398 r a).1 h1
  obtain ⟨aux_sym_1112, e2⟩ := (aux_sym_398 s c).1 h2
  exact (aux_sym_398 _ _).2 ⟨add_mem m1 aux_sym_1112, by rw [← e1, ← e2, ← map_add]; rfl⟩

theorem aux_lem_12130 {r s : K} {a c : L} (h1 : AuxNs2277 X r y a) (h2 : AuxNs2277 X s y c) :
    AuxNs2277 X (r * s) y (a * c) := by
  obtain ⟨m1, e1⟩ := (aux_sym_398 r a).1 h1
  obtain ⟨aux_sym_1112, e2⟩ := (aux_sym_398 s c).1 h2
  exact (aux_sym_398 _ _).2 ⟨mul_mem m1 aux_sym_1112, by rw [← e1, ← e2, ← map_mul]; rfl⟩

theorem sum_mem_of_finset_lem_25 {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → L)
    (h : ∀ i ∈ s, AuxNs2277 X (f i) y (g i)) : AuxNs2277 X (∑ i ∈ s, f i) y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using alg_hom_lem_53 (X := X) (y := y) (0 : L)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact aux_lem_7514 aux_sym_398 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem aeval_eval_of_mvpoly_lem_19 (hb : y b = 1) (P : MvPolynomial (Fin (X.M + 1)) L) :
    AuxNs2277 X (aeval (aux_sym_177 X b) P) y (eval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using alg_hom_lem_53 (X := X) (y := y) a
  next p q hp hq => simpa using aux_lem_7514 aux_sym_398 hp hq
  next p k hp => simpa using aux_lem_12130 aux_sym_398 hp (aux_lem_7778 hb k)

end aux_sym_9184

end Values

end AuxNs1633

theorem AuxNs1633 : auxDef_13138 := by
  intro equations implicit aux_sym_2805 aux_sym_5148 K _ _ X n b y D z T aux_sym_6778 h_step_3637 hy hyb h_step_35907 hz h_step_14152 hT
  obtain ⟨s, r, G, hdim, hhom, h_step_31441, hloc⟩ := equations K X n aux_sym_6778 h_step_3637
  obtain ⟨μ, hind, h, hh, h_step_26873⟩ := hloc y hy
  simp only [AuxNs2277] at hz h_step_14152 hT
  choose aux_sym_6534 aux_sym_10880 aux_sym_1830 aux_sym_3994 h_step_7652 h_step_21811 h_step_25011 hzeq h_step_27208 using hz
  choose aux_sym_7406 AuxNs4987 HD aux_sym_1682 h_step_21301 h_step_21151 h_step_3758 h_step_22825 h_step_50115 using h_step_14152
  choose h_step_29664 GT aux_sym_6091 eT h_step_13020 hHT h_step_48161 h_step_54640 h_step_37996 using hT
  let aux_sym_5737 : Set (Fin (X.M + 1) → ℂ) := {y' | MvPolynomial.eval y' h ≠ 0 ∧
    (∀ i, MvPolynomial.eval y' (aux_sym_1830 i) ≠ 0) ∧ (∀ i l, MvPolynomial.eval y' (HD i l) ≠ 0) ∧
    ∀ t : T, MvPolynomial.eval y' (aux_sym_6091 t.1 t.2) ≠ 0}
  have h_step_30850 : IsOpen aux_sym_5737 := by
    have c := fun P : MvPolynomial (Fin (X.M + 1)) ℂ => MvPolynomial.continuous_eval P
    simp only [aux_sym_5737, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_ne_fun (c h) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (c _) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
        isOpen_ne_fun (c _) continuous_const).inter
      (isOpen_iInter_of_finite fun t => isOpen_ne_fun (c _) continuous_const)))
  have h_step_28130 : y ∈ aux_sym_5737 := ⟨hh, h_step_25011, h_step_3758, fun t => h_step_48161 t.1 t.2⟩
  let Φ : Fin (r + 1) → (Fin (X.M + 1) → ℂ) → ℂ :=
    Fin.cons (fun y' => y' b - 1) fun a y' => MvPolynomial.eval y' (G (μ a))
  let F : (Fin (X.M + 1) → ℂ) → Fin (r + 1) → ℂ := fun y' k => Φ k y'
  let ζ : (Fin (X.M + 1) → ℂ) → Fin n → ℂ :=
    fun y' j => MvPolynomial.eval y' (aux_sym_10880 j) / MvPolynomial.eval y' (aux_sym_1830 j)
  have hΦ : ∀ k y', HasFDerivAt (Φ k) ((Fin.cons (ContinuousLinearMap.proj b)
      (fun a => AuxNs1633.aux_decl_266 (G (μ a)) y') :
        Fin (r + 1) → ((Fin (X.M + 1) → ℂ) →L[ℂ] ℂ)) k) y' := by
    intro k y'
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [Φ] using (hasFDerivAt_apply b y').sub_const 1
    · simpa [Φ] using AuxNs1633.deriv_eval_of_mvpoly_lem_3 (G (μ a)) y'
  have h_step_47898 : ContDiff ℂ 1 F := by
    refine contDiff_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [F, Φ] using (contDiff_apply ℂ ℂ b).sub contDiff_const
    · simpa [F, Φ] using AuxNs1633.eval_of_mvpoly_lem_13 (G (μ a))
  have h_step_2633 : ContDiffOn ℂ 1 ζ aux_sym_5737 := contDiffOn_pi.2 fun j =>
    (AuxNs1633.eval_of_mvpoly_lem_13 (aux_sym_10880 j)).contDiffOn.div
      (AuxNs1633.eval_of_mvpoly_lem_13 (aux_sym_1830 j)).contDiffOn fun y' hy' => hy'.2.1 j
  have hF0 : ∀ y', F y' = 0 ↔ y' b = 1 ∧ ∀ a, MvPolynomial.eval y' (G (μ a)) = 0 := by
    intro y'
    simp [F, Φ, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  have aux_sym_2202 : ∀ y' ∈ aux_sym_5737, F y' = 0 → auxDef_6025 X y' := by
    intro y' hy' hF
    obtain ⟨hb', hG⟩ := (hF0 y').1 hF
    refine (h_step_31441 y').2 ⟨fun h0 => by simp [h0] at hb', fun j => ?_⟩
    have hle : Ideal.span (Set.range fun a => G (μ a)) ≤ RingHom.ker (MvPolynomial.eval y') :=
      Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hG a)
    have := (RingHom.mem_ker).1 (hle (h_step_26873 j))
    rw [MvPolynomial.eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hy'.1
  have key : ∀ y' ∈ aux_sym_5737, auxDef_6025 X y' → y' b = 1 → ∀ i, ∃ v : Fin (X.M + 1) → ℂ,
      fderiv ℂ F y' v = 0 ∧ fderiv ℂ ζ y' v = Pi.single i 1 ∧
        ∀ l, AuxNs2277 X (D i (X.x l / X.x b)) y' (v l) := by
    intro y' hy' h_step_32494 hb' i
    obtain ⟨q, ev, -, aux_sym_398⟩ := aux_sym_2805 ℂ K X y' b h_step_32494 (by rw [hb']; exact one_ne_zero)
    have hx : X.x = fun l => X.x b * AuxNs1633.aux_sym_177 X b l :=
      funext fun l => (mul_div_cancel₀ _ (X.x_ne b)).symm
    have aux_sym_3318 : ∀ (P : MvPolynomial (Fin (X.M + 1)) ℂ) e, P.IsHomogeneous e →
        MvPolynomial.aeval X.x P =
          X.x b ^ e * MvPolynomial.aeval (AuxNs1633.aux_sym_177 X b) P := by
      intro P e hP
      conv_lhs => rw [hx]
      exact AuxNs1633.aeval_lem_22 hP _ _
    let v : Fin (X.M + 1) → ℂ := fun l =>
      MvPolynomial.eval y' (AuxNs4987 i l) / MvPolynomial.eval y' (HD i l)
    have aux_sym_6589 : ∀ l, AuxNs2277 X (D i (AuxNs1633.aux_sym_177 X b l)) y' (v l) := fun l =>
      ⟨AuxNs4987 i l, HD i l, aux_sym_1682 i l, h_step_21301 i l, h_step_21151 i l, by simpa using hy'.2.2.1 i l, h_step_22825 i l,
        by simp [v]⟩
    have aux_sym_8159 := AuxNs1633.aeval_eval_of_mvpoly_lem_19 aux_sym_398 hb'
    have hchain : ∀ P, AuxNs2277 X (D i (MvPolynomial.aeval (AuxNs1633.aux_sym_177 X b) P)) y'
        (∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l P) * v l) := fun P => by
      rw [AuxNs1633.aux_sym_93]
      exact AuxNs1633.sum_mem_of_finset_lem_25 aux_sym_398 _ _ _ fun l _ =>
        AuxNs1633.aux_lem_12130 aux_sym_398 (aux_sym_8159 _) (aux_sym_6589 l)
    have aux_sym_6647 : AuxNs2277 X (0 : K) y' 0 := by
      simpa using AuxNs1633.alg_hom_lem_53 (X := X) (y := y') (0 : ℂ)
    have ha : ∀ a, ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (G (μ a))) * v l = 0 := by
      intro a
      obtain ⟨e, he⟩ := hhom (μ a)
      have h0 : MvPolynomial.aeval X.x (G (μ a)) = 0 :=
        (aux_sym_5148 K X).1 _ e he fun y'' h_step_23510 => by
        simpa using ((h_step_31441 y'').1 h_step_23510).2 (μ a)
      have h1 : MvPolynomial.aeval (AuxNs1633.aux_sym_177 X b) (G (μ a)) = 0 := by
        rw [aux_sym_3318 _ e he] at h0
        exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X.x_ne b))
      have := hchain (G (μ a))
      rw [h1, map_zero] at this
      exact AuxNs1633.aux_eq_lem_9056 aux_sym_398 this aux_sym_6647
    have hvb : v b = 0 := by
      have : AuxNs1633.aux_sym_177 X b b = 1 := div_self (X.x_ne b)
      have h2 := aux_sym_6589 b
      rw [this, Derivation.map_one_eq_zero] at h2
      exact AuxNs1633.aux_eq_lem_9056 aux_sym_398 h2 aux_sym_6647
    have hc : ∀ j, (if i = j then 1 else 0) * MvPolynomial.eval y' (aux_sym_1830 j) +
        ζ y' j * ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (aux_sym_1830 j)) * v l =
          ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (aux_sym_10880 j)) * v l := by
      intro j
      have aux_sym_6080 : AuxNs2277 X (z j) y' (ζ y' j) :=
        ⟨aux_sym_10880 j, aux_sym_1830 j, aux_sym_3994 j, h_step_7652 j, h_step_21811 j, by simpa using hy'.2.1 j, hzeq j, by simp [ζ]⟩
      have h_step_34586 : MvPolynomial.aeval (AuxNs1633.aux_sym_177 X b) (aux_sym_1830 j) ≠ 0 := fun h0 =>
        hy'.2.1 j (AuxNs1633.aux_eq_lem_9056 aux_sym_398 (aux_sym_8159 (aux_sym_1830 j)) (h0 ▸ aux_sym_6647))
      have heq : z j * MvPolynomial.aeval (AuxNs1633.aux_sym_177 X b) (aux_sym_1830 j) =
          MvPolynomial.aeval (AuxNs1633.aux_sym_177 X b) (aux_sym_10880 j) := by
        rw [hzeq j, aux_sym_3318 _ _ (h_step_7652 j), aux_sym_3318 _ _ (h_step_21811 j),
          mul_div_mul_left _ _ (pow_ne_zero _ (X.x_ne b)), div_mul_cancel₀ _ h_step_34586]
      have hδ : AuxNs2277 X (D i (z j)) y' (if i = j then 1 else 0) := by
        rw [h_step_35907.1 i j]
        split_ifs
        · simpa using AuxNs1633.alg_hom_lem_53 (X := X) (y := y') (1 : ℂ)
        · exact aux_sym_6647
      have hL := AuxNs1633.aux_lem_7514 aux_sym_398 (AuxNs1633.aux_lem_12130 aux_sym_398 aux_sym_6080 (hchain (aux_sym_1830 j)))
        (AuxNs1633.aux_lem_12130 aux_sym_398 (aux_sym_8159 (aux_sym_1830 j)) hδ)
      have hD := congrArg (D i) heq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      rw [hD] at hL
      have := AuxNs1633.aux_eq_lem_9056 aux_sym_398 hL (hchain (aux_sym_10880 j))
      linear_combination this
    refine ⟨v, ?_, ?_, aux_sym_6589⟩
    · have h_step_7965 : DifferentiableAt ℂ F y' := h_step_47898.differentiable one_ne_zero y'
      funext k
      rw [AuxNs1633.complex_deriv_lem_4 h_step_7965]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y' v = 0
        rw [(hΦ 0 y').fderiv]
        simpa using hvb
      · show fderiv ℂ (Φ a.succ) y' v = 0
        rw [(hΦ _ y').fderiv]
        simpa [AuxNs1633.mvpoly_eval_eq_of_complex_lem_7] using ha a
    · have h_step_2941 : DifferentiableAt ℂ ζ y' :=
        (h_step_2633.differentiableOn one_ne_zero).differentiableAt (h_step_30850.mem_nhds hy')
      funext j
      rw [AuxNs1633.complex_deriv_lem_4 h_step_2941]
      have hd : HasFDerivAt (fun x => ζ x j) (fderiv ℂ (fun x => ζ x j) y') y' :=
        (differentiableAt_pi.1 h_step_2941 j).hasFDerivAt
      have h1 := hd.mul (AuxNs1633.deriv_eval_of_mvpoly_lem_3 (aux_sym_1830 j) y')
      have h2 : HasFDerivAt (fun x => MvPolynomial.eval x (aux_sym_10880 j))
          (ζ y' j • AuxNs1633.aux_decl_266 (aux_sym_1830 j) y' +
            MvPolynomial.eval y' (aux_sym_1830 j) • fderiv ℂ (fun x => ζ x j) y') y' := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [h_step_30850.mem_nhds hy'] with x hx
        exact (div_mul_cancel₀ _ (hx.2.1 j)).symm
      have h3 := congrArg (· v) (h2.unique (AuxNs1633.deriv_eval_of_mvpoly_lem_3 (aux_sym_10880 j) y'))
      simp only [add_apply, smul_apply, smul_eq_mul,
        AuxNs1633.mvpoly_eval_eq_of_complex_lem_7] at h3
      have h4 := hc j
      have hH := hy'.2.1 j
      have h5 : MvPolynomial.eval y' (aux_sym_1830 j) *
          (fderiv ℂ (fun x => ζ x j) y' v - if i = j then 1 else 0) = 0 := by
        linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hH
      rw [sub_eq_zero] at h0
      rw [h0, Pi.single_apply]
      simp [eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ F y) := by
    apply AuxNs1633.surjective_of_lin_indep_complex_lem
    have hrows : (fun k l => fderiv ℂ F y (Pi.single l 1) k) =
        Fin.cons (fun l => (Pi.single l (1 : ℂ) : Fin (X.M + 1) → ℂ) b)
          (fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))) := by
      funext k l
      rw [AuxNs1633.complex_deriv_lem_4 (h_step_47898.differentiable one_ne_zero y)]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y _ = _
        rw [(hΦ 0 y).fderiv]
        simp
      · show fderiv ℂ (Φ a.succ) y _ = _
        rw [(hΦ _ y).fderiv]
        simp [AuxNs1633.mvpoly_eval_eq_of_complex_lem_7, Pi.single_apply]
    rw [hrows, linearIndependent_finCons]
    refine ⟨hind, fun hmem => ?_⟩
    have hE : ∀ u ∈ Submodule.span ℂ
        (Set.range fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))),
        ∑ l, u l * y l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨e, he⟩ := hhom (μ a)
        have := congrArg (MvPolynomial.eval y) he.sum_X_mul_pderiv
        simpa [map_sum, mul_comm, ((h_step_31441 y).1 hy).2 (μ a)] using this
      | zero => simp
      | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
      | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]
    have := hE _ hmem
    simp [Pi.single_apply, hyb] at this
  obtain ⟨U, W, ψ, hU, hW, h_step_4077, h_step_46169, hψ, h_step_1037, h_step_1732⟩ :=
    implicit (X.M + 1) (r + 1) n F ζ y aux_sym_5737 (by omega) h_step_30850 h_step_28130 h_step_47898.contDiffOn h_step_2633 hsurj
      (fun i => let ⟨v, h1, h2, _⟩ := key y h_step_28130 hy hyb i; ⟨v, h1, h2⟩)
  have point : ∀ w ∈ U, auxDef_6025 X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W := fun w hw =>
    ⟨aux_sym_2202 _ (h_step_46169 (h_step_1732 w hw).1) (h_step_1732 w hw).2.1, ((hF0 _).1 (h_step_1732 w hw).2.1).1, (h_step_1732 w hw).1⟩
  refine ⟨U, W, ψ, ⟨h_step_35907, ⟨hU, hW⟩, hψ, point, ?_, ?_, ?_, ?_⟩, h_step_4077, ?_⟩
  · intro y' h_step_10779 h_step_32494 hb'
    exact h_step_1037 y' h_step_10779 ((hF0 y').2 ⟨hb', fun a => ((h_step_31441 y').1 h_step_32494).2 _⟩)
  · intro C h_step_41414 hC
    have h_step_10179 : {w ∈ U | ψ w ∈ C} = ζ '' (C ∩ {y' | F y' = 0}) := by
      ext w
      constructor
      · rintro ⟨h_step_34755, h_step_52511⟩
        exact ⟨ψ w, ⟨h_step_52511, (h_step_1732 w h_step_34755).2.1⟩, (h_step_1732 w h_step_34755).2.2.1⟩
      · rintro ⟨y', ⟨h_step_26387, hF⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := h_step_1037 y' (h_step_41414 h_step_26387) hF
        rw [(h_step_1732 w hw).2.2.1]
        exact ⟨hw, h_step_26387⟩
    rw [h_step_10179]
    exact (hC.inter_right (isClosed_eq h_step_47898.continuous continuous_const)).image_of_continuousOn
      (h_step_2633.continuousOn.mono fun y' hy' => h_step_46169 (h_step_41414 hy'.1))
  · intro w hw i
    have h1 := congrFun (h_step_1732 w hw).2.2.1 i
    exact ⟨aux_sym_10880 i, aux_sym_1830 i, aux_sym_3994 i, h_step_7652 i, h_step_21811 i, by simpa using (h_step_46169 (h_step_1732 w hw).1).2.1 i, hzeq i,
      by rw [← h1]; simp [ζ]⟩
  · intro w hw i l
    obtain ⟨v, h_step_33782, h_step_37412, aux_sym_6589⟩ := key (ψ w) (h_step_46169 (h_step_1732 w hw).1) (point w hw).1 (point w hw).2.1 i
    rw [(h_step_1732 w hw).2.2.2 (Pi.single i 1) v h_step_33782 h_step_37412]
    exact aux_sym_6589 l
  · intro t ht w hw
    exact ⟨_, GT t ht, aux_sym_6091 t ht, eT t ht, h_step_13020 t ht, hHT t ht,
      by simpa using (h_step_46169 (h_step_1732 w hw).1).2.2.2 ⟨t, ht⟩, h_step_54640 t ht, rfl⟩

end aux_sym_5167.AuxNs4944
