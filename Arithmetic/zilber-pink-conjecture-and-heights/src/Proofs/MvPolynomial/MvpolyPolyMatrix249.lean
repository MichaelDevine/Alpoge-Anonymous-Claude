import Proofs.MvPolynomial.MvpolyPolyMatrixEq89

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.G
open Matrix MvPolynomial Filter Topology Set
open aux_sym_6671.G (auxDef_10212 AuxNs3740 mvpoly_ideal_eq_zero_of_analytic_lem aux_lem_16031 mvpoly_complex_ne_zero_of_ideal_lem_3 eventually_filter_eq_lem_25 hom aux_eq_lem_8349 aux_sym_1783 of_complex_lem_270 complex_aeval_of_mvpoly_lem_2 card_lem_15)
open aux_sym_9078.F (aux_sym_4243 aux_sym_138 aux_sym_3151 aux_decl_106)
open aux_sym_2281.AuxNs3645 (aux_sym_10665)
variable {N : Type} [Fintype N] [DecidableEq N]

def aux_sym_10135 {m : ℕ} (c : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) : Matrix N N ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
theorem eq_of_complex_option_lem_9 {m : ℕ} (H : Matrix N N ℂ) (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) :
    aux_sym_10135 (fun a => H * l a) η = H * aux_sym_10135 l η := by simp only [aux_sym_10135, Finset.mul_sum, mul_smul_comm]

abbrev aux_sym_4990 (σ N : Type) (m : ℕ) := (σ ⊕ (Option (Fin m) × Option (Fin m)) × N × N) ⊕ Fin m ⊕ N × N
def aux_sym_3395 {σ R : Type} [CommRing R] {m : ℕ} (z : aux_sym_4990 σ N m → R) : Matrix N N R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def aux_sym_1357 {κ σ : Type} (e : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) : Set (aux_sym_4990 σ N m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ e ∈ zeroLocus ℂ I ∧ ((1 - π) * aux_sym_3395 z = 0 ∧ aux_sym_3395 z * (of fun p q => z (.inr (.inr (p, q)))) = π) ∧
    ε * aux_sym_3395 z = aux_sym_3395 z * ε}
theorem mvpoly_complex_iff_of_ideal_lem {κ σ : Type} (e₀ : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (aux_sym_4990 σ N m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ aux_sym_1357 e₀ m I π ε := by
  let P := MvPolynomial (aux_sym_4990 σ N m) ℂ
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ e₀) '' I ∪ (((range fun p : N × N => ((1 - π).map C * aux_sym_3395 X : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (aux_sym_3395 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (ε.map C * aux_sym_3395 X - aux_sym_3395 X * ε.map C : Matrix N N P) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (aux_sym_3395 X p q) = aux_sym_3395 z p q := fun p q => by
    simp only [aux_sym_3395, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (_ * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr (and_congr Matrix.ext_iff Matrix.ext_iff) Matrix.ext_iff)

def aux_sym_4184 {κ ν : Type} (x : κ → ℂ) (H : Matrix N N ℂ) (l : ν → Matrix N N ℂ) : κ ⊕ ν × N × N → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem complex_iff_of_mvpoly_ideal_lem {κ σ : Type} {e : κ → σ} {m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π ε H : Matrix N N ℂ} {x : σ → ℂ} {l}
    {r : Fin m ⊕ N × N → ℂ} : Sum.elim (aux_sym_4184 x H l) r ∈ aux_sym_1357 e m I π ε ↔ x ∘ e ∈ zeroLocus ℂ I ∧
      ((1 - π) * (H * aux_sym_10135 l fun i => r (.inl i)) = 0 ∧ (H * aux_sym_10135 l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π) ∧
      ε * (H * aux_sym_10135 l fun i => r (.inl i)) = (H * aux_sym_10135 l fun i => r (.inl i)) * ε := by
  rw [← eq_of_complex_option_lem_9]; rfl
theorem aux_sym_4537 {H π p : Matrix N N ℂ} (d : H.det ≠ 0) (aux_sym_9368 : π * H * p = H * p) (aux_sym_9616 : p * H⁻¹ * π = H⁻¹ * π) (Q u : Matrix N N ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : Matrix N N ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨aux_sym_619, aux_sym_2634⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨aux_sym_1323, aux_sym_1492⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← aux_sym_619, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, aux_sym_9616]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], aux_sym_2634, aux_sym_9368, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← aux_sym_1323]
      _ = π * H * p * Q := by rw [aux_sym_9368]
      _ = π * (H * Q) := by rw [mul_assoc, ← aux_sym_1323, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [aux_sym_9616, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [aux_sym_1492, aux_sym_9616, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem complex_exists_of_mvpoly_det_lem {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → Matrix N N ℂ} {aux_sym_10491 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → Matrix N N (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • aux_sym_10491 k v) ∧ ∀ k, AnalyticAt ℂ (aux_sym_10491 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (aux_sym_10491 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (aux_sym_10491 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', AuxNs3740 Ω (fun (l : ν → Matrix N N ℂ) v => aux_sym_4184 (x v) (H v) l) aux_sym_10491 a' := by
  have aux_sym_5420 : ∀ l : ν → Matrix N N ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => aux_sym_4184 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, aux_sym_10665.mul (g v u).2.2.1 (aux_sym_10665.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (aux_sym_5420 l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, aux_sym_9368⟩ := g v u
    rw [fderiv_pi fun i => (aux_sym_5420 l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((aux_sym_9368 k).2.1 o).trans (aux_sym_1783 _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (aux_sym_10491 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (aux_sym_9368 k).2.2, Sum.elim_inr,
        map_sum, map_mul, aux_sym_4184, aux_sym_1783, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, aux_sym_2778, h_step_28263⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (aux_sym_1783 _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, aux_sym_2778, funext ?_⟩
    rintro (o | p)
    exacts [congrFun h_step_28263 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v aux_sym_2778).2.1.isUnit) _) _]

def AuxNs3155 (p ε Q : Matrix N N ℂ) : Prop := ((1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧ ε * Q = Q * ε
def AuxStruct76 {ι κ : Type} [Fintype ι] (O : Set (ι → ℂ)) (y : (ι → ℂ) → κ → ℂ) (p : (ι → ℂ) → Matrix N N ℂ) (π ε : Matrix N N ℂ) : Prop :=
  IsOpen O ∧ ∃ (σ : Type) (_ : Fintype σ) (e : κ → σ) (x : (ι → ℂ) → σ → ℂ) (H : (ι → ℂ) → Matrix N N ℂ) (aux_sym_10491 : ι → (ι → ℂ) → ι → ℂ)
    (a : ι → σ → MvPolynomial σ ℂ) (B : ι → Matrix N N (MvPolynomial σ ℂ)),
    (∀ z, (∀ f, (∀ v ∈ O, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ O, x v = z) ∧ ∀ v ∈ O,
    (x v ∘ e = y v ∧ π * H v * p v = H v * p v ∧ p v * (H v)⁻¹ * π = (H v)⁻¹ * π ∧ ε * H v = H v * ε) ∧
      (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : ι → ℂ, z = ∑ k, r k • aux_sym_10491 k v) ∧ ∀ k, AnalyticAt ℂ (aux_sym_10491 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (aux_sym_10491 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (aux_sym_10491 k v) = ((B k).map (eval (x v)) * H v) p q

set_option maxHeartbeats 800000 in
theorem mem_of_mvpoly_matrix_lem_4 (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (n1 : aux_sym_9078.F.aux_sym_10678) (t1 : aux_sym_9078.aux_sym_2976) (aux_sym_11031 : auxDef_10212) {A κ Λ ι : Type} [Fintype κ]
    [Fintype ι] [Countable Λ] {𝒳 : Set A} {θ : A → κ → ℂ} {𝒯} {aux_sym_10315 : Set A → Prop} {aux_sym_5787 : Λ → A → Prop} {ws : Λ → A → Set A}
    {aux_sym_1032 : Set A → Set A} {Ω : Set (ι → ℂ)} {pt : (ι → ℂ) → A} {pl : A → Matrix N N ℂ} {π ε : Matrix N N ℂ} {mU : Λ → ℕ}
    (aux_sym_1403 : aux_sym_9078.F.AuxNs400 𝒳 θ 𝒯) (h_step_18403 : ∀ S, aux_sym_10315 S ↔ ∃ U y, aux_sym_5787 U y ∧ S = aux_sym_1032 (ws U y)) (s0 : aux_sym_9078.F.auxDef_10868 𝒳 (aux_sym_4243 θ) aux_sym_10315)
    (aux_sym_5928 : ∀ W (𝒞 : Set (Set A)), aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z)
    (alg : ∀ U y, aux_sym_5787 U y → aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) (aux_sym_1032 (ws U y)) ∧ aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) (aux_sym_1032 (ws U y)) = mU U)
    (rel : ∀ c₀ U, ∃ 𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ), ∀ p ∈ 𝒳, ∀ q ∈ 𝒳, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 →
      ((∀ f ∈ 𝓡, eval (Sum.elim (aux_sym_138 θ c₀ p) (aux_sym_138 θ c₀ q)) f = 0) ↔ ∃ y, aux_sym_5787 U y ∧ p ∈ aux_sym_1032 {y} ∧ q ∈ aux_sym_1032 (ws U y)))
    (bot : ∃ U, ∀ y ∈ 𝒳, aux_sym_5787 U y ∧ ∀ z ∈ aux_sym_1032 (ws U y), z ∈ 𝒳 ∧ aux_sym_9078.aux_sym_5591 (θ y) (θ z)) (aux_sym_4919 : ∀ S, S ⊆ aux_sym_1032 S)
    (aux_sym_4293 : ∀ U p, {y | aux_sym_5787 U y ∧ p ∈ aux_sym_1032 {y}}.Countable) (h_step_45828 : IsOpen Ω) (mem : ∀ v ∈ Ω, pt v ∈ 𝒳)
    (aux_sym_8244 : ∀ i, AnalyticOnNhd ℂ (fun v => θ (pt v) i) Ω)
    (aux_sym_7426 : ∀ y₁ ∈ 𝒳, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ y ∈ 𝒳, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧ ∃ 𝒪 : Set (Set (ι → ℂ)), 𝒪.Finite ∧
      (∀ v ∈ Ω, eval (θ (pt v)) h ≠ 0 → ∃ O ∈ 𝒪, v ∈ O) ∧ ∀ O ∈ 𝒪, (∀ v ∈ O, v ∈ Ω ∧ θ (pt v) c₀ ≠ 0) ∧
        AuxStruct76 O (fun v => aux_sym_138 θ c₀ (pt v)) (fun v => pl (pt v)) π ε)
    (sec : ∀ W W' c₀ U y, aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) W → aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) W' → ¬ W ⊆ W' → (∀ x ∈ 𝒳, x ∉ W' → θ x c₀ ≠ 0) →
      aux_sym_5787 U y → W ⊆ aux_sym_1032 (ws U y) → ∃ (l : Option (Fin (mU U)) × Option (Fin (mU U)) → Matrix N N ℂ) (j : Fin (aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) W) → κ)
      (s : (Fin (aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) W) → ℂ) → ι → ℂ) (η : _ → Fin (mU U) → ℂ) (R : _ → Matrix N N ℂ),
      (∀ x ∈ 𝒳, ∀ z, AuxNs3155 (pl x) ε (aux_sym_10135 l z) → x ∈ aux_sym_1032 (ws U y)) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ aux_sym_10665 R 0) ∧ s 0 ∈ Ω ∧
      pt (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (pt (s τ) ∈ W ∧ ((1 - pl (pt (s τ))) * aux_sym_10135 l (η τ) = 0 ∧ aux_sym_10135 l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧
        ε * aux_sym_10135 l (η τ) = aux_sym_10135 l (η τ) * ε) ∧ ∀ i, aux_sym_138 θ c₀ (pt (s τ)) (j i) = aux_sym_138 θ c₀ (pt (s 0)) (j i) + τ i)
    (as : ∀ c₀ (β : ℂ → ι → ℂ) (Q : ℂ → Matrix N N ℂ) a, aux_sym_9078.aux_sym_8435 β → aux_sym_9078.aux_sym_8435 (aux_sym_9078.aux_sym_6188 Q) → aux_sym_9078.mvpolyComplexDistDef_12 a (aux_sym_9078.aux_sym_6188 Q) →
      (∀ t ∈ Metric.ball (0 : ℂ) 1, (β t ∈ Ω ∧ θ (pt (β t)) c₀ ≠ 0) ∧ AuxNs3155 (pl (pt (β t))) ε (Q t)) →
      (∃ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ≠ pt (β 0)) → ∃ U, aux_sym_5787 U (pt (β 0)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ∈ ws U (pt (β 0))) ∧
        ∀ b, aux_sym_9078.mvpolyComplexDistDef_12 b (fun t => aux_sym_138 θ c₀ (pt (β t))) → mU U + 1 ≤ a + b)
    {V} (hV : aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) V) : ∃ 𝒰 : Set Λ, 𝒰.Finite ∧ ∀ W, aux_sym_9078.F.auxDef_1201 𝒳 (aux_sym_4243 θ) aux_sym_10315 V W → ∃ U ∈ 𝒰, ∃ y, aux_sym_5787 U y ∧
      IsLeast {S | aux_sym_10315 S ∧ W ⊆ S} (aux_sym_1032 (ws U y)) := by
  classical
  obtain rfl : aux_sym_10315 = fun S => ∃ U y, aux_sym_5787 U y ∧ S = aux_sym_1032 (ws U y) := _root_.funext fun S => propext (h_step_18403 S)
  set aux_sym_10315 := fun S => ∃ U y, aux_sym_5787 U y ∧ S = aux_sym_1032 (ws U y)
  obtain ⟨hN, aux_sym_6806⟩ := aux_sym_6806 _ _ _ _ _ aux_sym_1403
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := n1 _ _ _ hN
  have aux_sym_10903 : ∀ {Z}, aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) Z → Z ⊆ 𝒳 := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have aux_sym_8275 : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) {y ∈ 𝒳 | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have aux_sym_3724 : ∀ {W S}, IsLeast {S | aux_sym_10315 S ∧ W ⊆ S} S → aux_sym_9078.F.aux_sym_3781 𝒳 (aux_sym_4243 θ) aux_sym_10315 W =
      (aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) S : ℤ) - aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact aux_sym_6145 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, aux_sym_10315 S → W ⊆ S → aux_sym_9078.F.aux_sym_3781 𝒳 (aux_sym_4243 θ) aux_sym_10315 W ≤
      (aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) S : ℤ) - aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_step_6922 : ∀ {W S}, aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) W → aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) S → W ⊆ S →
      aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) S ≤ aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((aux_sym_8537 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  obtain ⟨U₀, bot⟩ := bot
  have : Nonempty Λ := ⟨U₀⟩
  obtain ⟨en, aux_sym_9403⟩ := exists_surjective_nat Λ
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, aux_sym_5787 U y ∧ S n = aux_sym_1032 (ws U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := aux_sym_9403 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := eventually_filter_eq_lem_25 𝒰 (fun n => aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) (W n)) (finite_Iic _) fun n => aux_sym_6145 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := eventually_filter_eq_lem_25 𝒰 (fun n => aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) (S n)) (finite_Iic _) fun n => aux_sym_6145 _ _ (aux_sym_10903 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨U₀, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    obtain ⟨o, o'⟩ := bot y (aux_sym_10903 (op n).1.1 hy)
    have e := h_step_6922 (alg U₀ y o).1 (op n).1 (fun x x1 => by
      obtain ⟨aux_sym_4537, r, -, e⟩ := o' x x1
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨aux_sym_4537, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨U₀, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, aux_sym_7014, aux_sym_619⟩ := hN.wf {Z | aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := aux_sym_7014.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, g1, g2, h0, 𝒪, aux_sym_10718, aux_sym_1654, aux_sym_4651⟩ := aux_sym_7426 y₁ (aux_sym_10903 aux_sym_7014.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (aux_sym_619 ⟨aux_sym_7635 _ _ aux_sym_7014.1 (aux_sym_8275 g1), (aux_sym_7014.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  choose 𝓡 aux_sym_1252 using rel c₀
  have aux_sym_10587 : ∀ {Z}, aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) Z → ∀ v ∈ Ω, pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ Ω ∧ pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(mem v u), fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (h_step_45828.mem_nhds u) (((complex_aeval_of_mvpoly_lem_2 (γ := fun v => θ (pt v)) (fun i => aux_sym_8244 i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  have aux_sym_1489 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (aux_sym_10903 (op n).1.1 v.1) fun x => v.2 ⟨aux_sym_10903 (op n).1.1 v.1, x⟩⟩
  replace aux_sym_5555 := (aux_sym_5555 _ _ _ _ _ aux_sym_1403).2 c₀
  have aux_sym_6617 : ∀ y ∈ 𝒳, θ y c₀ ≠ 0 → aux_sym_138 θ c₀ y ∈ zeroLocus ℂ (aux_sym_3151 θ c₀ V) → y ∈ V := fun y u v x =>
    (aux_sym_5555.1 V hV aux_sym_1489).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (aux_eq_lem_8349 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have G : ∀ n, aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) (W n) = w + 1 ∧ aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → ι → ℂ) (η : _ → Fin m → ℂ) (R : _ → Matrix N N ℂ) (W' : Set A), aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) W' ∧
      (∃ O ∈ 𝒪, s 0 ∈ O) ∧ (∀ y ∈ V, y ∉ W' → ∀ z, AuxNs3155 (pl y) ε (aux_sym_10135 l z) → y ∈ W n) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ aux_sym_10665 R 0) ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∈ Ω ∧ pt (s τ) ∉ W') ∧ (pt (s τ) ∈ W n ∧ ((1 - pl (pt (s τ))) * aux_sym_10135 l (η τ) = 0 ∧
        aux_sym_10135 l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧ ε * aux_sym_10135 l (η τ) = aux_sym_10135 l (η τ) * ε) ∧
        ∀ i, aux_sym_138 θ c₀ (pt (s τ)) (j i) = aux_sym_138 θ c₀ (pt (s 0)) (j i) + τ i := fun n ⟨e1, e2, aux_sym_7858⟩ => by
    obtain ⟨⟨U, y, o, aux_sym_5370⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := aux_sym_4725 _ (aux_sym_7635 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨aux_sym_2616, aux_sym_9157⟩ := aux_sym_5959 _ ((f1.diff (t := {W n})).insert {y ∈ 𝒳 | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [aux_sym_8275 g1, u.1.1.1.1])
    have aux_sym_6682 := subset_sUnion_of_mem (mem_insert {y ∈ 𝒳 | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec (W n) _ c₀ U y (op n).1 aux_sym_2616 (fun u => by
      obtain ⟨Y, rfl | ⟨aux_sym_2778, y2⟩, v⟩ := aux_sym_9157 _ (op n).1 u
      · exact aux_sym_7858 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y aux_sym_2778.1.1 x (aux_sym_2778.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (aux_sym_2778.1.2.trans inter_subset_right))
      have aux_sym_9368 := (aux_sym_8537 _ (op n).1).2 Y aux_sym_2778.1.1 x
      rw [aux_sym_3724 (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (aux_sym_6682 ⟨u, z⟩)) o (aux_sym_5370 ▸ sub)
    rw [e1, ← (alg U y o).2, ← aux_sym_5370, e2] at sc
    obtain ⟨l, j, s, η, R, c1, a1, a2, a3, aux_sym_6438⟩ := sc
    refine ⟨l, j, s, η, R, _, aux_sym_2616, aux_sym_1654 _ a2 fun z => a3 (aux_sym_6682 ⟨mem _ a2, z⟩), fun x u v z q => ?_, a1,
      (a1.1.continuousAt.eventually (aux_sym_10587 aux_sym_2616 _ a2 a3)).and aux_sym_6438⟩
    obtain ⟨Y, aux_sym_2778, y2⟩ := f2.subset ⟨u, c1 x (aux_sym_10903 hV.1 u) z q⟩
    exact by_contra fun nn => v ⟨Y, Or.inr ⟨aux_sym_2778, fun e => nn (e.subset y2)⟩, y2⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s₀ η R W' aux_sym_10825 G2 aux_sym_8878 aux_sym_2249 aux_sym_6404 using G
  obtain ⟨O, hO, P⟩ := (Ultrafilter.eventually_exists_mem_iff aux_sym_10718).1 ((hw.and (hm.and hh)).mono fun n u =>
    (G2 n u).imp fun O v => And.intro v.1 (And.intro u v.2))
  obtain ⟨aux_sym_421, h_step_54488, σ, _, e, x₀, H, aux_sym_10491, a, B, aux_sym_9160, aux_sym_712⟩ := aux_sym_4651 O hO
  let φ := fun (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (v : ι → ℂ) => aux_sym_4184 (x₀ v) (H v) l
  obtain ⟨a', F⟩ : ∃ a', AuxNs3740 O φ aux_sym_10491 a' := complex_exists_of_mvpoly_det_lem _ h_step_54488 aux_sym_9160 fun v u => (aux_sym_712 v u).2
  replace F := F.ext (ρ := Fin m ⊕ N × N)
  have aux_sym_4502 : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl ∘ e =
    aux_sym_138 θ c₀ (pt (v ∘ Sum.inl)) := fun l v u => (aux_sym_712 _ u).1.1
  have zc : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ aux_sym_1357 e m (aux_sym_3151 θ c₀ V) π ε →
      pt (v ∘ Sum.inl) ∈ V ∧ AuxNs3155 (pl (pt (v ∘ Sum.inl))) ε (aux_sym_10135 l fun i => v (.inr (.inl i))) := fun l v u z => by
    obtain ⟨⟨x0, aux_sym_9368, aux_sym_9616, aux_sym_647⟩, -, x1, -⟩ := aux_sym_712 _ u
    refine (complex_iff_of_mvpoly_ideal_lem.1 z).imp (fun z => aux_sym_6617 _ (mem _ (aux_sym_421 _ u).1) (aux_sym_421 _ u).2 ((congrArg (· ∈ _) x0).mp z))
      (And.imp (aux_sym_4537 x1 aux_sym_9368 aux_sym_9616 _ _).1 fun z => ((isUnit_iff_isUnit_det _).2 x1.isUnit).mul_left_cancel ?_)
    rwa [← mul_assoc ε, aux_sym_647, mul_assoc, mul_assoc] at z
  let s := fun n τ => Sum.elim (s₀ n τ) (Sum.elim (η n τ) fun p : N × N => (R n τ * (H (s₀ n τ))⁻¹ * π) p.1 p.2)
  have aux_sym_2197 := fun n u (v : s₀ n 0 ∈ O) => (aux_sym_6404 n u).and ((aux_sym_2249 n u).1.continuousAt.eventually (h_step_54488.mem_nhds v))
  obtain ⟨j₀, hj⟩ := eventually_filter_eq_lem_25 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := aux_lem_16031 (aux_sym_3151 θ c₀ V : Set (MvPolynomial κ ℂ))
  obtain ⟨l₀, β, t₀, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, b, aux_sym_9087, aux_sym_7089⟩ := mvpoly_ideal_eq_zero_of_analytic_lem aux_sym_11031 F (Sum.inl ∘ Sum.inl ∘ e) j₀ 𝒰 l s (mvpoly_complex_iff_of_ideal_lem e m (aux_sym_3151 θ c₀ V) π ε)
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨analyticAt_pi_iff.2 (by
      obtain ⟨a1, a2, a3⟩ := aux_sym_2249 n u.1.1
      have x := (aux_sym_712 _ u.1.2).2.2
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 a2 i,
        (aux_sym_10665.mul a3 fun p q => (aux_sym_10665.aux_decl_130 x.2.1 x.1 p q).comp a1).mul (aux_sym_10665.const _) p.1 p.2]), u.1.2, (aux_sym_2197 n u.1.1 u.1.2).mono fun τ v => by
      obtain ⟨⟨x0, aux_sym_9368, aux_sym_9616, aux_sym_647⟩, -, x1, -⟩ := aux_sym_712 _ v.2
      refine ⟨complex_iff_of_mvpoly_ideal_lem.2 ⟨fun f y => y _ ⟨_, ⟨(op n).2.1 v.1.2.1.1, (aux_sym_421 _ v.2).2⟩, x0.symm⟩, (aux_sym_4537 x1 aux_sym_9368 aux_sym_9616 _ _).2 v.1.2.1.2.1, ?_⟩, fun i =>
        (congrFun x0 _).trans ((u.2 ▸ v.1.2.2 i).trans (congrArg (· + τ i) (congrFun (aux_sym_712 _ u.1.2).1.1 _).symm))⟩
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) aux_sym_647).trans ((mul_assoc _ _ _).trans
        ((congrArg _ v.1.2.1.2.2).trans (mul_assoc _ _ _).symm)))⟩)
  have hβ : aux_sym_9078.aux_sym_8435 β := differentiableOn_pi.1 aux_sym_8407.differentiableOn
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have aux_sym_517 := fun t u => aux_sym_421 _ (aux_sym_5404 t u).1
  rw [aux_sym_4502 _ _ (aux_sym_5404 0 z0).1, aux_sym_4502 _ _ (aux_sym_5404 t₀ aux_sym_3389).1] at aux_sym_6691 aux_sym_7089
  have aux_sym_9366 : ∀ p : N × N, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = aux_sym_10135 l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [aux_sym_10135, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : aux_sym_9078.aux_sym_8435 (aux_sym_9078.aux_sym_6188 fun t => aux_sym_10135 l₀ fun i => β t (.inr (.inl i))) := fun p => (aux_sym_9366 p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (complex_aeval_of_mvpoly_lem_2 (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (aux_sym_8407 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  obtain ⟨U, o, u1, aux_sym_8753⟩ := as c₀ (fun t => β t ∘ Sum.inl) _ _ (fun i => hβ _) hq
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (card_lem_15 _)).2 fun p => (aux_sym_9366 p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, z0, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩, fun t _ => by simp [e, aux_sym_9078.aux_sym_6188]⟩)
    (fun t u => ⟨aux_sym_517 t u, (zc l₀ _ (aux_sym_5404 t u).1 (aux_sym_5404 t u).2).2⟩) ⟨t₀, aux_sym_3389, fun e => aux_sym_6691 (congrArg (aux_sym_138 θ c₀) e)⟩
  have aux_sym_527 := aux_sym_8753 b fun i => (aux_sym_9087 i).imp fun f x => ⟨x.1, fun t u => by simpa only [aux_sym_4502 _ _ (aux_sym_5404 t u).1] using x.2 t u⟩
  rw [Fintype.card_fin] at aux_sym_527
  refine ⟨U, (P.and aux_sym_7089).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, aux_sym_2778, y2, h_step_28263⟩, v, aux_sym_4387⟩ := (u.2.and_eventually (aux_sym_2197 n u.1.1 u.1.2)).exists
  rw [aux_sym_4502 _ (s n τ) aux_sym_4387] at y2
  replace u := u.1
  have aux_sym_861 : pt (s n τ ∘ Sum.inl) ∈ 𝒳 := mem _ v.1.1
  have p0 : θ (pt (s n τ ∘ Sum.inl)) c₀ ≠ 0 := (aux_sym_421 _ aux_sym_4387).2
  have h_step_31830 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (aux_sym_3151 θ c₀ V) := fun q x => (hA q).1 fun f y => (of_complex_lem_270 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((of_complex_lem_270 _ _ f).trans ((hA _).2 (aux_sym_4502 _ _ (aux_sym_5404 t₀ aux_sym_3389).1 ▸ (aux_sym_5404 t₀ aux_sym_3389).2.1 :) f y)))
  have aux_sym_5737 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (aux_sym_10903 (op n).1.1 v.1) fun x => v.2 ⟨aux_sym_10903 (op n).1.1 v.1, x⟩⟩
  have h_step_27514 : vanishingIdeal ℂ Y ≤ aux_sym_3151 θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, aux_sym_6713, aux_sym_7426⟩ := mvpoly_complex_ne_zero_of_ideal_lem_3 aux_sym_5336 (aux_sym_5555.1 _ (op n).1 aux_sym_5737).1 (left_lt_sup.2 nn) ((aux_sym_6806 _ c₀ (op n).1 aux_sym_5737).symm.trans u.1.1).le j₀
    refine aux_sym_6713 (h_step_28263 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      ((aux_sym_10587 (aux_sym_10825 n u.1) _ v.1.1 v.1.2).and (h_step_54488.mem_nhds aux_sym_4387))) g fun x aux_sym_9003 aux_sym_6212 aux_sym_2337 => (congrArg (fun y => eval (y ∘ j₀) g) (aux_sym_4502 _ x aux_sym_9003.2)).trans
        ((eval_rename j₀ (aux_sym_138 θ c₀ (pt (x ∘ Sum.inl))) g).symm.trans ?_))
    have z := zc _ x aux_sym_9003.2 aux_sym_6212
    exact (show aux_sym_3151 θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (aux_sym_138 θ c₀ (pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨aux_sym_8878 n u.1 _ z.1 aux_sym_9003.1.2 _ z.2, (aux_sym_421 _ aux_sym_9003.2).2⟩, rfl⟩) fun f y => y _ (aux_sym_4502 _ x aux_sym_9003.2 ▸ aux_sym_2337)) aux_sym_7426
  generalize pt (s n τ ∘ Sum.inl) = p at aux_sym_861 p0 y2
  let 𝒞 := ⋃ y ∈ {y | aux_sym_5787 U y ∧ p ∈ aux_sym_1032 {y}},
    {Y | Maximal (fun Y => aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) Y ∧ Y ⊆ V ∩ aux_sym_1032 (ws U y)) Y}
  have aux_sym_6769 : 𝒞.Countable := Countable.biUnion (aux_sym_4293 U p)
    fun y x => (aux_sym_4725 _ (aux_sym_7635 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have aux_sym_3836 : ∀ E, aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, aux_sym_7858⟩ 𝒟 aux_sym_755 aux_sym_6595 => by
    obtain ⟨C, rfl | x, x'⟩ := aux_sym_5928 E _ e1 ((aux_sym_6769.mono aux_sym_755).insert {y ∈ 𝒳 | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [aux_sym_8275 (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (aux_sym_755 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => aux_sym_6595 y x fun z' => z ⟨aux_sym_10903 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) aux_sym_7858, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, aux_sym_10146⟩ := aux_sym_3836 _ (op n).1 aux_sym_5737 {C ∈ 𝒞 | b + w ≤ aux_sym_9078.F.dim 𝒳 (aux_sym_4243 θ) C} (sep_subset _ _) fun x x1 aux_sym_9368 => by
    have aux_sym_3582 := aux_sym_10903 (op n).1.1 x1
    obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := (y2 (aux_sym_138 θ c₀ x) (aux_sym_2778.subset fun f y => h_step_27514 y _ ⟨x, ⟨x1, aux_sym_9368⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (aux_sym_5555.2 Q ((show aux_sym_3151 θ c₀ 𝒳 ≤ aux_sym_3151 θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨aux_sym_10903 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_step_31830 z (aux_sym_9620 z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 aux_sym_1323
      ((aux_sym_1403.aux_sym_4076 x aux_sym_3582).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [aux_sym_138, Finset.prod_eq_zero_iff, aux_sym_9368] using aux_sym_4257 _ y)⟩)
    have h_step_15380 : x ∈ aux_decl_106 𝒳 θ Q := ⟨aux_sym_3582, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (aux_eq_lem_8349 θ c₀ x).symm).trans (aux_sym_4257 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero aux_sym_9368))⟩
    obtain ⟨C, c1, c2⟩ := aux_sym_3836 _ e1 ⟨x, h_step_15380, aux_sym_9368⟩ 𝒞 subset_rfl fun q aux_sym_7014 aux_sym_619 => by
      have aux_sym_1612 := aux_sym_9620 (a := aux_sym_138 θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨aux_sym_7014, aux_sym_619⟩, rfl⟩
      obtain ⟨y, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := (aux_sym_1252 U p aux_sym_861 q aux_sym_7014.1 p0 aux_sym_619).1 fun f y => (y2 _ aux_sym_1612).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩))
        ((aux_sym_1252 U _ (mem _ (aux_sym_517 0 z0).1) _ (mem _ (aux_sym_517 t₀ aux_sym_3389).1) (aux_sym_517 0 z0).2 (aux_sym_517 t₀ aux_sym_3389).2).2 ⟨_, o, aux_sym_4919 _ rfl, aux_sym_4919 _ (u1 t₀ aux_sym_3389)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (aux_sym_4725 _ (aux_sym_7635 _ _ hV.1 (alg U y aux_sym_9003).1.1)).2.subset ⟨aux_sym_6617 q aux_sym_7014.1 aux_sym_619 (h_step_31830 _ aux_sym_1612), aux_sym_2337⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨aux_sym_9003, aux_sym_6212⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (aux_sym_1492.trans ((aux_sym_6806 _ c₀ e1 ⟨x, h_step_15380, aux_sym_9368⟩).trans (congrArg _ e2)).ge).trans (aux_sym_6145 _ _ c2)⟩, c2 h_step_15380⟩
  obtain ⟨y, ⟨aux_sym_9003, -⟩, aux_sym_10046⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, aux_sym_9003, rfl⟩ (aux_sym_10046.1.2.trans inter_subset_right)
  have d2 := (alg U y aux_sym_9003).2
  have d3 := u.1.1
  have aux_sym_5663 := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C aux_sym_10046.1.1 (aux_sym_10146.ssubset_of_ne nn) (aux_sym_10046.1.2.trans inter_subset_left)
    rw [aux_sym_3724 (hS n)] at this
    omega
  exact ⟨y, aux_sym_9003, h_step_6922 (s0.1 _ (hS n).1.1) (alg U y aux_sym_9003).1 ((hS n).2 ⟨⟨U, y, aux_sym_9003, rfl⟩, aux_sym_10046.1.2.trans inter_subset_right⟩) (by omega)⟩

end AuxNs1671.G
