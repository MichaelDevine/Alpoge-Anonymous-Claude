import Proofs.Derivation.DerivationMvpolyPolyIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.AuxNs5979
open MvPolynomial Filter Topology

theorem aux_sym_196 {d : ℕ} (a : ℕ → ℂ) {t : ℂ} (h : t ^ d + ∑ i ∈ Finset.range d, a i * t ^ i = 0) : ‖t‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  by_contra g
  rw [not_le] at g
  have s0 : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have t1 : 1 ≤ ‖t‖ := by linarith
  have p0 : 0 < ‖t‖ ^ d := pow_pos (by linarith) d
  have k : ‖t‖ * ‖t‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖t‖ ^ d :=
    calc ‖t‖ * ‖t‖ ^ d = ‖t‖ * ‖∑ i ∈ Finset.range d, a i * t ^ i‖ := by rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg]
      _ ≤ ‖t‖ * ∑ i ∈ Finset.range d, ‖a i * t ^ i‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow, mul_left_comm, ← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (Finset.mem_range.1 hi)) (norm_nonneg _)
  have := le_of_mul_le_mul_right k p0
  linarith

def AuxStruct114 {Q : Type} (ρ φ : Q → ℝ) : Prop := ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ q, φ q ≤ B * ρ q ^ a

section
variable {Q : Type} {ρ φ ψ : Q → ℝ}
theorem AuxStruct114.mono (h : AuxStruct114 ρ ψ) (l : ∀ q, φ q ≤ ψ q) : AuxStruct114 ρ φ := h.imp fun _ h => h.imp fun _ h => ⟨h.1, fun q => (l q).trans (h.2 q)⟩
theorem AuxStruct114.const (c : ℝ) : AuxStruct114 ρ fun _ => c := ⟨|c|, 0, abs_nonneg c, fun _ => by simpa using le_abs_self c⟩
theorem AuxStruct114.add (r : ∀ q, 1 ≤ ρ q) (h : AuxStruct114 ρ φ) (g : AuxStruct114 ρ ψ) : AuxStruct114 ρ fun q => φ q + ψ q := by
  obtain ⟨B, a, aux_sym_9577, h⟩ := h
  obtain ⟨C, b, C0, g⟩ := g
  refine ⟨B + C, a + b, add_nonneg aux_sym_9577 C0, fun q => ?_⟩
  rw [add_mul]
  exact add_le_add ((h q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (r q) le_self_add) aux_sym_9577))
    ((g q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (r q) le_add_self) C0))
theorem AuxStruct114.mul (r : ∀ q, 1 ≤ ρ q) (h : AuxStruct114 ρ φ) (g : AuxStruct114 ρ ψ) (p : ∀ q, 0 ≤ ψ q) : AuxStruct114 ρ fun q => φ q * ψ q := by
  obtain ⟨B, a, aux_sym_9577, h⟩ := h
  obtain ⟨C, b, C0, g⟩ := g
  refine ⟨B * C, a + b, mul_nonneg aux_sym_9577 C0, fun q => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h q) (g q) (p q) (mul_nonneg aux_sym_9577 (pow_nonneg (zero_le_one.trans (r q)) a))
theorem AuxStruct114.aux_sym_39 (r : ∀ q, 1 ≤ ρ q) {ι : Type} (s : Finset ι) {f : ι → Q → ℝ} (h : ∀ i, AuxStruct114 ρ (f i)) : AuxStruct114 ρ fun q => ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact AuxStruct114.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add r ih
theorem AuxStruct114.pow (h : AuxStruct114 ρ φ) (p : ∀ q, 0 ≤ φ q) (k : ℕ) : AuxStruct114 ρ fun q => φ q ^ k := by
  obtain ⟨B, a, aux_sym_9577, h⟩ := h
  refine ⟨B ^ k, a * k, pow_nonneg aux_sym_9577 k, fun q => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (p q) (h q) k

variable {n : ℕ} {ξ : Q → Fin n → ℂ}
theorem norm_eval_of_mvpoly_lem_2 (r : ∀ q, 1 ≤ ρ q) (hξ : ∀ q j, ‖ξ q j‖ ≤ ρ q) (g : MvPolynomial (Fin n) ℂ) : AuxStruct114 ρ fun q => ‖eval (ξ q) g‖ := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using AuxStruct114.const ‖a‖
  | add f g hf hg => exact (hf.add r hg).mono fun q => by rw [map_add]; exact norm_add_le _ _
  | mul_X f j hf =>
    exact (hf.mul r (ψ := fun q => ‖ξ q j‖) ⟨1, 1, zero_le_one, fun q => by simpa using hξ q j⟩ fun _ => norm_nonneg _).mono fun q => by
      rw [map_mul, eval_X, norm_mul]
theorem norm_eval_of_mvpoly_lem (r : ∀ q, 1 ≤ ρ q) (hξ : ∀ q j, ‖ξ q j‖ ≤ ρ q) {t : Q → ℂ} {P : Polynomial (MvPolynomial (Fin n) ℂ)} (aux_sym_1403 : P.Monic)
    (z : ∀ q, P.eval₂ (eval (ξ q)) (t q) = 0) (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AuxStruct114 ρ fun q => ‖S.eval₂ (eval (ξ q)) (t q)‖ := by
  have gt : AuxStruct114 ρ fun q => ‖t q‖ := ((AuxStruct114.const 1).add r (AuxStruct114.aux_sym_39 r (Finset.range P.natDegree) fun i => norm_eval_of_mvpoly_lem_2 r hξ (P.coeff i))).mono fun q => by
    refine aux_sym_196 (fun i => eval (ξ q) (P.coeff i)) ?_
    have := z q
    rwa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, aux_sym_1403.coeff_natDegree, map_one, one_mul, add_comm] at this
  refine (AuxStruct114.aux_sym_39 r (Finset.range (S.natDegree + 1)) fun i => (norm_eval_of_mvpoly_lem_2 r hξ (S.coeff i)).mul r (gt.pow (fun _ => norm_nonneg _) i)
    fun _ => pow_nonneg (norm_nonneg _) i).mono fun q => ?_
  rw [Polynomial.eval₂_eq_sum_range]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow])
end

variable {N n : ℕ}
theorem aux_sym_6635 (g : MvPolynomial (Fin n) ℂ) (U : Set (Fin n → ℂ)) : DifferentiableOn ℂ (fun y => eval y g) U := fun y _ =>
  (AnalyticOnNhd.eval_mvPolynomial g y trivial).differentiableAt.differentiableWithinAt
theorem aux_sym_3724 (S : Polynomial (MvPolynomial (Fin n) ℂ)) {U : Set (Fin n → ℂ)} {σ : (Fin n → ℂ) → ℂ} (h : DifferentiableOn ℂ σ U) :
    DifferentiableOn ℂ (fun y => S.eval₂ (eval y) (σ y)) U := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact DifferentiableOn.fun_sum fun i _ => (aux_sym_6635 _ U).mul (h.pow i)
theorem comp {Ω : Set (Fin N → ℂ)} {y : (Fin N → ℂ) → ℂ} (hy : ∀ x ∈ Ω, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Ω] x, y x' = g x')
    {U : Set (Fin n → ℂ)} {Y : (Fin n → ℂ) → Fin N → ℂ} (d : DifferentiableOn ℂ Y U) (m : Set.MapsTo Y U Ω) :
    DifferentiableOn ℂ (fun z => y (Y z)) U := fun z hz => by
  obtain ⟨g, g1, g2⟩ := hy _ (m hz)
  exact (g1.differentiableAt.comp_differentiableWithinAt z (d z hz)).congr_of_eventuallyEq
    (((d z hz).continuousWithinAt.tendsto_nhdsWithin m).eventually g2) (g2.self_of_nhdsWithin (m hz))

theorem field (P : Ideal (MvPolynomial (Fin N) ℂ)) (pr : P.IsPrime) : ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K)
    (π : MvPolynomial (Fin N) ℂ →ₐ[ℂ] K), (∀ f, π f = 0 ↔ f ∈ P) ∧ ∀ s, ∃ a b, π b ≠ 0 ∧ π a = π b * s := by
  refine ⟨FractionRing (MvPolynomial (Fin N) ℂ ⧸ P), inferInstance, inferInstance,
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin N) ℂ ⧸ P) _).comp (Ideal.Quotient.mkₐ ℂ P), fun f => ?_, fun s => ?_⟩
  · exact (map_eq_zero_iff (algebraMap (MvPolynomial (Fin N) ℂ ⧸ P) _) (IsFractionRing.injective _ _)).trans Ideal.Quotient.eq_zero_iff_mem
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin N) ℂ ⧸ P) s
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have aux_sym_3389 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing (MvPolynomial (Fin N) ℂ ⧸ P)) hb
    exact ⟨a, b, aux_sym_3389, (mul_div_cancel₀ _ aux_sym_3389).symm⟩

variable {K : Type} [Field K] [Algebra ℂ K] {π : MvPolynomial (Fin N) ℂ →ₐ[ℂ] K}
theorem gen (fr : ∀ s, ∃ a b, π b ≠ 0 ∧ π a = π b * s) (F : IntermediateField ℂ K) (h : ∀ i, π (X i) ∈ F) (s : K) : s ∈ F := by
  have k : ∀ f, π f ∈ F := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact (π.commutes a).symm ▸ F.algebraMap_mem a
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f j hf => rw [map_mul]; exact mul_mem hf (h j)
  obtain ⟨a, b, aux_sym_3389, e⟩ := fr s
  have := div_mem (k a) (k b)
  rwa [e, mul_div_cancel_left₀ _ aux_sym_3389] at this
theorem aux_decl_210 (fr : ∀ s, ∃ a b, π b ≠ 0 ∧ π a = π b * s) : ∃ (n : ℕ) (ξ : Fin n → K), IsTranscendenceBasis ℂ ξ := by
  have h : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range fun i => π (X i))) K := ⟨fun s => isAlgebraic_algebraMap
    (⟨s, gen fr _ (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := fun i => π (X i)) i)) s⟩ : IntermediateField.adjoin ℂ (Set.range fun i => π (X i)))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1 h
  obtain ⟨t, aux_sym_7758, b⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range fun i => π (X i))
  have : Finite t := ((Set.finite_range _).subset aux_sym_7758).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  exact ⟨n, _, b.comp_equiv e.symm⟩
theorem aux_decl_200 (fr : ∀ s, ∃ a b, π b ≠ 0 ∧ π a = π b * s) :
    ∃ x : Fin (N + 1) → K, x 0 = 1 ∧ (∀ i, x i ≠ 0) ∧ IntermediateField.adjoin ℂ (Set.range x) = ⊤ := by
  have k : ∀ i, ∃ a : K, a ≠ 0 ∧ (π (X i) = 0 ∨ a = π (X i)) := fun i =>
    (eq_or_ne (π (X i)) 0).elim (fun h => ⟨1, one_ne_zero, .inl h⟩) fun h => ⟨_, h, .inr rfl⟩
  choose a a0 ha using k
  refine ⟨Fin.cons 1 a, rfl, fun i => Fin.cases one_ne_zero a0 i, eq_top_iff.2 fun s _ => gen fr _ (fun i => ?_) s⟩
  rcases ha i with h | h
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, h⟩

theorem aux_decl_354 {B : Type} [CommRing B] [Algebra ℂ B] {v : B →ₐ[ℂ] K} {c : B} (c0 : v c ≠ 0) {u : MvPolynomial (Fin N) ℂ} (u0 : π u ≠ 0)
    {S : Fin N → B} (hS : ∀ i, v (S i) = v c * π (X i)) {T : B} (hT : v T = v c * (π u)⁻¹) (e : B →ₐ[ℂ] ℂ) (ke : ∀ S, v S = 0 → e S = 0)
    (e0 : e c ≠ 0) : (∀ f, π f = 0 → eval (fun i => e (S i) / e c) f = 0) ∧ eval (fun i => e (S i) / e c) u ≠ 0 := by
  obtain ⟨R, hR, pt⟩ := aux_sym_4033.aux_sym_9243.aux_decl_367 v c0
  obtain ⟨ev, aux_sym_398⟩ := pt e ke e0
  obtain ⟨x, hx⟩ : ∃ x : Fin N → R, ∀ i, (x i : K) = π (X i) := ⟨fun i => ⟨_, (hR _).2 ⟨1, S i, by rw [pow_one, hS]⟩⟩, fun _ => rfl⟩
  have h1 : ∀ f, ((aeval x f : R) : K) = π f := DFunLike.congr_fun (algHom_ext (f := R.val.comp (aeval x)) (g := π) fun i => by
    rw [AlgHom.comp_apply, aeval_X]
    exact hx i)
  have h2 : ∀ f, eval (fun i => e (S i) / e c) f = ev (aeval x f) :=
    DFunLike.congr_fun (algHom_ext (f := aeval fun i => e (S i) / e c) (g := ev.comp (aeval x)) fun i => by
      rw [aeval_X, AlgHom.comp_apply, aeval_X, aux_sym_398 (x i) 1 (S i) (by rw [pow_one, hS, hx]), pow_one])
  refine ⟨fun f z => by rw [h2, Subtype.ext (a2 := (0 : R)) ((h1 f).trans z), map_zero], ?_⟩
  have k : aeval x u * (⟨_, (hR _).2 ⟨1, T, by rw [pow_one, hT]⟩⟩ : R) = 1 := Subtype.ext (by
    change ((aeval x u : R) : K) * (π u)⁻¹ = 1
    rw [h1, mul_inv_cancel₀ u0])
  rw [h2]
  exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, k, map_one])

abbrev aux_sym_2124 {A : Type} [CommRing A] [Algebra ℂ A] (ξ : Fin n → A) (t : A) : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[ℂ] A :=
  Polynomial.aevalTower (aeval ξ) t
theorem eq_of_mvpoly_poly_lem_10 {A A' : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (ξ : Fin n → A) (t : A)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : aux_sym_2124 (fun j => φ (ξ j)) (φ t) S = φ (aux_sym_2124 ξ t S) :=
  DFunLike.congr_fun (Polynomial.algHom_ext' (f := aux_sym_2124 (fun j => φ (ξ j)) (φ t)) (g := φ.comp (aux_sym_2124 ξ t)) (algHom_ext fun j => by simp) (by simp)) S

theorem aux_decl_16 (fr : ∀ s, ∃ a b, π b ≠ 0 ∧ π a = π b * s) {ξ : Fin n → K} {t : K} {c : Polynomial (MvPolynomial (Fin n) ℂ)} (c0 : aux_sym_2124 ξ t c ≠ 0)
    {S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)} (hS : ∀ i, aux_sym_2124 ξ t (S i) = aux_sym_2124 ξ t c * π (X i)) (F : Polynomial (MvPolynomial (Fin n) ℂ))
    (m : ℕ) : ∃ f g, π g ≠ 0 ∧ ∀ z, (∀ f, π f = 0 → eval z f = 0) → ∀ r : ℂ, (∀ (η : Fin n → ℂ) (s : ℂ), (∀ S, aux_sym_2124 ξ t S = 0 → aux_sym_2124 η s S = 0) →
      aux_sym_2124 η s c ≠ 0 → (fun i => aux_sym_2124 η s (S i) / aux_sym_2124 η s c) = z → aux_sym_2124 η s F = aux_sym_2124 η s c ^ m * r) → eval z f = eval z g * r := by
  choose a b aux_sym_3389 aux_sym_1303 using fr
  obtain ⟨w, aux_sym_6643, hw⟩ : ∃ w, π w ≠ 0 ∧ ∀ o : Option (Option (Fin n)), b (o.elim (aux_sym_2124 ξ t c)⁻¹ fun o => o.elim t ξ) ∣ w :=
    ⟨∏ o : Option (Option (Fin n)), b (o.elim (aux_sym_2124 ξ t c)⁻¹ fun o => o.elim t ξ), by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => aux_sym_3389 _, fun o => Finset.dvd_prod_of_mem _ (Finset.mem_univ o)⟩
  obtain ⟨R, hR, pt⟩ := aux_sym_4033.aux_sym_9243.aux_decl_367 π aux_sym_6643
  have mem : ∀ s, b s ∣ w → s ∈ R := fun s ⟨r, hr⟩ => (hR _).2 ⟨1, a s * r, by
    rw [pow_one, hr, map_mul, map_mul, aux_sym_1303]
    ring⟩
  obtain ⟨aux_sym_444, rfl⟩ : ∃ aux_sym_444 : Fin n → R, ξ = fun j => R.val (aux_sym_444 j) := ⟨fun j => ⟨ξ j, mem _ (hw (some (some j)))⟩, rfl⟩
  obtain ⟨t', rfl⟩ : ∃ t' : R, t = R.val t' := ⟨⟨t, mem _ (hw (some none))⟩, rfl⟩
  have ci := mem _ (hw none)
  simp only [eq_of_mvpoly_poly_lem_10, Option.elim_none] at c0 hS ci ⊢
  obtain ⟨m1, aux_sym_5369, hF⟩ := (hR _).1 (aux_sym_2124 aux_sym_444 t' F).2
  obtain ⟨aux_sym_1112, aux_sym_10825, hG⟩ := (hR _).1 (aux_sym_2124 aux_sym_444 t' c ^ m).2
  refine ⟨aux_sym_5369 * w ^ (aux_sym_1112 + 1), aux_sym_10825 * w ^ (m1 + 1), ?_, fun z hz r H => ?_⟩
  · rw [map_mul, map_pow, hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_6643) (pow_ne_zero m c0)) (pow_ne_zero _ aux_sym_6643)
  by_cases wz : eval z w = 0
  · simp [wz]
  obtain ⟨ev, aux_sym_398⟩ := pt (aeval z) hz wz
  have aux_sym_5271 : aux_sym_2124 aux_sym_444 t' c * (⟨_, ci⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ c0)
  have e0 : ev (aux_sym_2124 aux_sym_444 t' c) ≠ 0 := left_ne_zero_of_mul_eq_one (b := ev ⟨_, ci⟩) (by rw [← map_mul, aux_sym_5271, map_one])
  have H' := H (fun j => ev (aux_sym_444 j)) (ev t') (fun S z => by rw [eq_of_mvpoly_poly_lem_10, Subtype.ext (a2 := (0 : R)) z, map_zero]) (by rwa [eq_of_mvpoly_poly_lem_10]) (funext fun i => by
    have x0 : π (X i) = π w ^ 0 * π (X i) := by rw [pow_zero, one_mul]
    have aux_sym_1211 : aux_sym_2124 aux_sym_444 t' (S i) = aux_sym_2124 aux_sym_444 t' c * (⟨_, (hR _).2 ⟨0, _, x0⟩⟩ : R) := Subtype.ext (hS i)
    rw [eq_of_mvpoly_poly_lem_10, eq_of_mvpoly_poly_lem_10, aux_sym_1211, map_mul, mul_div_cancel_left₀ _ e0, aux_sym_398 ⟨_, (hR _).2 ⟨0, _, x0⟩⟩ 0 _ x0, pow_zero, div_one, aeval_X])
  rw [eq_of_mvpoly_poly_lem_10, eq_of_mvpoly_poly_lem_10, ← map_pow, aux_sym_398 _ _ _ hF, aux_sym_398 _ _ _ hG] at H'
  change eval z aux_sym_5369 / eval z w ^ m1 = eval z aux_sym_10825 / eval z w ^ aux_sym_1112 * r at H'
  rw [map_mul, map_mul, map_pow, map_pow]
  field_simp at H'
  linear_combination eval z w * H'

theorem aux_sym_216 (fr : ∀ s, ∃ a b, π b ≠ 0 ∧ π a = π b * s) {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) ℂ}
    {P : Polynomial (MvPolynomial (Fin n) ℂ)} (aux_sym_1403 : P.Monic) (aux_sym_1531 : aeval ξ Δ ≠ 0) (aux_sym_3308 : ∀ S, aux_sym_2124 ξ t S = 0 ↔ P ∣ S) {u : MvPolynomial (Fin N) ℂ}
    (u0 : π u ≠ 0) {S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)} (hS : ∀ i, aux_sym_2124 ξ t (S i) = aeval ξ Δ * π (X i))
    {T : Polynomial (MvPolynomial (Fin n) ℂ)} (hT : aux_sym_2124 ξ t T = aeval ξ Δ * (π u)⁻¹) {W : Set ((Fin n → ℂ) × ℂ)}
    (hW : ∀ q, q ∈ W ↔ P.eval₂ (eval q.1) q.2 = 0 ∧ eval q.1 Δ ≠ 0) {Ω : Set (Fin N → ℂ)}
    (h_step_54887 : ∀ x, (∀ f, π f = 0 → eval x f = 0) → eval x u ≠ 0 → x ∈ Ω) {y : (Fin N → ℂ) → ℂ}
    (hy : ∀ x ∈ Ω, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Ω] x, y x' = g x') {B : ℝ} {k : ℕ}
    (aux_sym_8744 : ∀ x ∈ Ω, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) : ∃ h : (Fin n → ℂ) × ℂ → ℂ,
    (∀ U σ, DifferentiableOn ℂ σ U → (∀ η ∈ U, (η, σ η) ∈ W) → DifferentiableOn ℂ (fun η => h (η, σ η)) U) ∧
    (∃ (B : ℝ) (a : ℕ), ∀ q ∈ W, ‖h q‖ ≤ B * (1 + ∑ i, ‖q.1 i‖ ^ 2) ^ a) ∧
    ∀ (F : Polynomial (MvPolynomial (Fin n) ℂ)) (m : ℕ), (∀ q ∈ W, F.eval₂ (eval q.1) q.2 = eval q.1 Δ ^ m * h q) →
      ∃ f g, π g ≠ 0 ∧ ∀ z, (∀ f, π f = 0 → eval z f = 0) → eval z f = eval z g * y z := by
  have aux_sym_5049 : aux_sym_2124 ξ t (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have aux_sym_2758 : ∀ (η : Fin n → ℂ) (s : ℂ) S, aux_sym_2124 η s S = S.eval₂ (eval η) s := fun _ _ _ => rfl
  have aux_sym_4538 : ∀ (η : Fin n → ℂ) (s : ℂ), aux_sym_2124 η s (Polynomial.C Δ) = eval η Δ := fun _ _ => Polynomial.aevalTower_C _ _ _
  rw [← aux_sym_5049] at aux_sym_1531 hS hT
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin n → ℂ) × ℂ → Fin N → ℂ, ∀ q, Y q = fun i => (S i).eval₂ (eval q.1) q.2 / eval q.1 Δ := ⟨_, fun _ => rfl⟩
  have mp : ∀ q ∈ W, Y q ∈ Ω := fun q hq => by
    have := aux_decl_354 aux_sym_1531 u0 hS hT (aux_sym_2124 q.1 q.2) (fun S z => by
      obtain ⟨T, rfl⟩ := (aux_sym_3308 S).1 z
      rw [map_mul, aux_sym_2758, ((hW q).1 hq).1, zero_mul]) (by rw [aux_sym_4538]; exact ((hW q).1 hq).2)
    simp only [aux_sym_4538] at this
    simp only [aux_sym_2758] at this
    rw [hY]
    exact h_step_54887 _ this.1 this.2
  refine ⟨fun q => eval q.1 Δ ^ k * y (Y q), fun U σ d m => ?_, ?_, fun F m H => ?_⟩
  · have d1 : DifferentiableOn ℂ (fun η => Y (η, σ η)) U := differentiableOn_pi.2 fun i => by
      simp only [hY, div_eq_mul_inv]
      exact (aux_sym_3724 _ d).fun_mul ((aux_sym_6635 Δ U).fun_inv fun η hη => ((hW (η, σ η)).1 (m η hη)).2)
    exact ((aux_sym_6635 Δ U).fun_pow k).fun_mul (comp hy d1 fun η hη => mp (η, σ η) (m η hη))
  · have r : ∀ q : W, 1 ≤ 1 + ∑ i, ‖q.1.1 i‖ ^ 2 := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hξ : ∀ (q : W) j, ‖q.1.1 j‖ ≤ 1 + ∑ i, ‖q.1.1 i‖ ^ 2 := fun q j => by
      have := Finset.single_le_sum (f := fun i => ‖q.1.1 i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg (‖q.1.1 j‖ - 1), norm_nonneg (q.1.1 j)]
    have n0 : ∀ q : W, 0 ≤ ‖eval q.1.1 Δ‖ + ∑ i, ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun q =>
      add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    obtain ⟨C, a, -, hC⟩ := (AuxStruct114.const |B|).mul r (((norm_eval_of_mvpoly_lem_2 r hξ Δ).add r (AuxStruct114.aux_sym_39 r Finset.univ fun i =>
      norm_eval_of_mvpoly_lem r hξ aux_sym_1403 (fun q => ((hW q.1).1 q.2).1) (S i))).pow n0 k) fun q => pow_nonneg (n0 q) k
    refine ⟨C, a, fun q hq => le_trans ?_ (hC ⟨q, hq⟩)⟩
    have d0 : 0 < ‖eval q.1 Δ‖ := norm_pos_iff.2 ((hW q).1 hq).2
    have l : ‖Y q‖ ≤ (∑ i, ‖(S i).eval₂ (eval q.1) q.2‖) / ‖eval q.1 Δ‖ :=
      (pi_norm_le_iff_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) d0.le)).2 fun i => by
        rw [hY, norm_div]
        exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)) d0.le
    have g := aux_sym_8744 _ (mp q hq)
    rw [le_div_iff₀ d0] at l
    change ‖eval q.1 Δ ^ k * y (Y q)‖ ≤ |B| * (‖eval q.1 Δ‖ + ∑ i, ‖(S i).eval₂ (eval q.1) q.2‖) ^ k
    generalize Y q = x at g l ⊢
    have x0 : 0 ≤ 1 + ‖x‖ := by positivity
    rw [norm_mul, norm_pow]
    calc _ ≤ ‖eval q.1 Δ‖ ^ k * (|B| * (1 + ‖x‖) ^ k) :=
          mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg x0 k))) (pow_nonneg d0.le k)
      _ = |B| * (‖eval q.1 Δ‖ * (1 + ‖x‖)) ^ k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0.le x0) (by linarith) k) (abs_nonneg B)
  · obtain ⟨f, g, aux_sym_6713, h⟩ := aux_decl_16 fr aux_sym_1531 hS F (m + k)
    refine ⟨f, g, aux_sym_6713, fun z hz => h z hz _ fun η s a b e => ?_⟩
    rw [aux_sym_4538] at b e ⊢
    simp only [aux_sym_2758] at a e
    have e' : Y (η, s) = z := (hY _).trans e
    rw [aux_sym_2758, pow_add, mul_assoc, ← e']
    exact H (η, s) ((hW (η, s)).2 ⟨a P ((aux_sym_3308 P).2 dvd_rfl), b⟩)

end aux_sym_7646.AuxNs5979
