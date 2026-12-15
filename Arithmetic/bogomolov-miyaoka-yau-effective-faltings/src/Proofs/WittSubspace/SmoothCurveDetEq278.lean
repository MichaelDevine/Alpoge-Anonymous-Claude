import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace WittSubspaceNs1206

open NumberField Module
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem det_eq_lem_278 [NumberField F] (w : FinitePlace F) (x : F) (h : w x < 1) : w x ≤ 1 / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp := FinitePlace.pos_iff (w := w) |>.mpr hx
  have h1 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨hp, h⟩
  rw [← FinitePlace.norm_embedding_eq] at h1
  have := FinitePlace.two_le_norm_of_one_lt_norm F _ h1
  rw [FinitePlace.norm_embedding_eq, map_inv₀] at this
  rw [le_inv_comm₀ (by norm_num) hp] at this
  simpa using this

def wittSubspaceDef_976 {O : Subring F} {R : Type} [CommRing R] [Algebra O R] (φ : R →ₐ[O] F) (h : ∀ r, φ r ∈ O) :
    R →ₐ[O] O where
  toRingHom := φ.toRingHom.codRestrict O h
  commutes' c := Subtype.ext (φ.commutes c)

@[simp] theorem witt_subspace_eq_lem_3326 {O : Subring F} {R : Type} [CommRing R] [Algebra O R] (φ : R →ₐ[O] F)
    (h : ∀ r, φ r ∈ O) (r : R) : (wittSubspaceDef_976 φ h r : F) = φ r := rfl

def core_arithmetic_mem_lem_4 [NumberField F] (w : FinitePlace F) {O : Subring F} (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (t : ℝ)
    (ht : 0 ≤ t) : Ideal O where
  carrier := {x | w (x : F) ≤ t}
  zero_mem' := by simpa using ht
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (FinitePlace.add_le w _ _).trans (max_le ha hb)
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at *
    have := (hO c).1 c.2
    calc w (c : F) * w (x : F) ≤ 1 * t := by gcongr
      _ = t := one_mul t

theorem complex_analytic_mem_lem_6 [NumberField F] (w : FinitePlace F) {O : Subring F} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (x : O) : x ∈ core_arithmetic_mem_lem_4 w hO t ht ↔ w (x : F) ≤ t := Iff.rfl

theorem witt_subspace_mem_of_ideal_lem_2 {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Algebra.FormallyUnramified O R]
    (φ ψ : R →ₐ[O] O) (J CoreArithmeticNs820 : Ideal O) (matrix_eq_zero_lem_168 : J ^ 2 ≤ CoreArithmeticNs820) (h : ∀ r, φ r - ψ r ∈ J) :
    ∀ r, φ r - ψ r ∈ CoreArithmeticNs820 := by
  let K : Ideal (O ⧸ CoreArithmeticNs820) := J.map (Ideal.Quotient.mk CoreArithmeticNs820)
  have hK : K ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact matrix_eq_zero_lem_168
  have := Algebra.FormallyUnramified.comp_injective (R := O) (A := R) K hK
    (a₁ := (Ideal.Quotient.mkₐ O CoreArithmeticNs820).comp φ) (a₂ := (Ideal.Quotient.mkₐ O CoreArithmeticNs820).comp ψ) (by
      ext r
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem _ (h r))
  intro r
  have := congrArg (fun f => f r) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this

theorem matrix_linear_mem_lem_26 [NumberField F] (w : FinitePlace F) {O : Subring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : F) (hx : IsIntegral O x) : w x ≤ 1 := by
  let V : ValuationSubring F :=
    { O with
      mem_or_inv_mem' := fun y => by
        rcases le_total (w y) 1 with h | h
        · exact Or.inl ((hO y).2 h)
        · right; show y⁻¹ ∈ O; rw [hO, map_inv₀]; exact inv_le_one_of_one_le₀ h }
  have : IsIntegral V x := hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact (hO _).1 y.2


theorem witt_subspace_exists_lem_174 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra R F] {n : ℕ}
    (φ : Fin n → S →ₐ[R] F) (i : Fin n)
    (c : ∀ j, j ≠ i → ∃ s : S, φ i s = 1 ∧ φ j s = 0) : ∃ s, φ i s = 1 ∧ ∀ j ≠ i, φ j s = 0 := by
  classical
  choose s hs using c
  refine ⟨∏ j, if h : j = i then 1 else s j h, ?_, ?_⟩
  · rw [map_prod]
    apply Finset.prod_eq_one
    intro j _
    split_ifs with h
    · simp
    · exact (hs j h).1
  · intro k hk
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp only [hk, ↓reduceDIte]
    exact (hs k hk).2

theorem witt_subspace_finite_lem_6 {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {n : ℕ}
    (e : R ≃ₐ[O] (Fin n → O)) : Module.Finite O R ∧ Algebra.FormallyUnramified O R :=
  ⟨Module.Finite.of_surjective e.symm.toAlgHom.toLinearMap e.symm.surjective,
    Algebra.FormallyUnramified.of_equiv e.symm⟩

theorem witt_subspace_exists_of_fin_place_ideal_lem_2 [NumberField F] {n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F)
    (I : Ideal A) (w : FinitePlace F) (hinj : Function.Injective χ)
    (hI : ∀ a, a ∈ I ↔ ∀ i, χ i a = 0)
    (O : Subring F) (B : Subalgebra O A) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (h_mem_hyp_2074 : Submodule.span F (B : Set A) = ⊤) :
    (Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)) →
      (∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1) := by
  classical
  let h_step_hyp_27066 : Fin n → (B →ₐ[O] F) := fun i => ((χ i).restrictScalars O).comp B.val
  have h_eq_hyp_354 : ∀ i x, h_step_hyp_27066 i x = χ i x.1 := fun _ _ => rfl
  have det_exists_lem_30 : ∀ x : B, x ∈ I.comap B.val ↔ ∀ i, h_step_hyp_27066 i x = 0 := fun x => hI x.1
  have coeff_ne_zero_of_val_lem : ∀ i j, i ≠ j → ∃ f : B, χ i f.1 ≠ χ j f.1 := by
    intro i j hij
    by_contra hc
    push Not at hc
    apply hij
    apply hinj
    have := LinearMap.ext_on h_mem_hyp_2074 (f := (χ i).toLinearMap) (g := (χ j).toLinearMap)
      (fun y hy => hc ⟨y, hy⟩)
    exact AlgHom.ext fun x => LinearMap.congr_fun this x
  rintro ⟨hfin, hunr⟩
  let ψ : Fin n → ((B ⧸ I.comap B.val) →ₐ[O] F) := fun i =>
    Ideal.Quotient.liftₐ _ (h_step_hyp_27066 i) (fun x hx => (det_exists_lem_30 x).1 hx i)
  have hψ : ∀ i x, ψ i (Ideal.Quotient.mk _ x) = χ i x.1 := fun _ _ => rfl
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i (x : B), w (χ i x.1) ≤ 1 := by
    intro i x
    apply matrix_linear_mem_lem_26 w hO
    rw [← hψ]
    exact (Algebra.IsIntegral.isIntegral (R := O) (Ideal.Quotient.mk _ x)).map (ψ i)
  refine fun i => ⟨fun f hf => supp_coeff_le_of_mvpoly_poly_lem_80 i ⟨f, hf⟩, fun j hji => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨f, hf⟩ := coeff_ne_zero_of_val_lem i j hji.symm
  have hmem : ∀ k r, ψ k r ∈ O := by
    intro k r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hψ]
    exact (hO _).2 (supp_coeff_le_of_mvpoly_poly_lem_80 k x)
  let θ : Fin n → ((B ⧸ I.comap B.val) →ₐ[O] O) := fun k => wittSubspaceDef_976 (ψ k) (hmem k)
  have hθ : ∀ k x, (θ k (Ideal.Quotient.mk _ x) : F) = χ k x.1 := fun _ _ => rfl
  have key : ∀ m : ℕ, ∀ r, θ i r - θ j r ∈ core_arithmetic_mem_lem_4 w hO ((1 / 2) ^ (m + 1)) (by positivity) := by
    intro m
    induction m with
    | zero =>
      intro r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [complex_analytic_mem_lem_6]
      push_cast
      rw [hθ, hθ, pow_one]
      apply det_eq_lem_278
      refine lt_of_le_of_ne ?_ (hc x.1 x.2)
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le w _ _).trans (max_le (supp_coeff_le_of_mvpoly_poly_lem_80 i x) ?_)
      rw [map_neg_eq_map]
      exact supp_coeff_le_of_mvpoly_poly_lem_80 j x
    | succ m ih =>
      have := hunr
      refine witt_subspace_mem_of_ideal_lem_2 (θ i) (θ j) _ _ ?_ ih
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      rw [complex_analytic_mem_lem_6] at *
      push_cast
      rw [map_mul]
      calc w (a : F) * w (b : F) ≤ (1 / 2) ^ (m + 1) * (1 / 2) ^ (m + 1) := by
            gcongr
        _ = (1 / 2) ^ (m + 1 + (m + 1)) := by rw [← pow_add]
        _ ≤ (1 / 2) ^ (m + 1 + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  apply hf
  by_contra hne'
  have hpos : 0 < w (χ i f.1 - χ j f.1) := FinitePlace.pos_iff.2 (sub_ne_zero.2 hne')
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have := key m (Ideal.Quotient.mk _ f)
  rw [complex_analytic_mem_lem_6] at this
  push_cast at this
  rw [hθ, hθ] at this
  have h2 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith


theorem witt_subspace_exists_of_fin_place_ideal_lem [NumberField F] {n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F)
    (I : Ideal A) (w : FinitePlace F) (hinj : Function.Injective χ)
    (hI : ∀ a, a ∈ I ↔ ∀ i, χ i a = 0)
    (O : Subring F) (B : Subalgebra O A) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (h_mem_hyp_2074 : Submodule.span F (B : Set A) = ⊤) :
    (∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1) →
      (Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)) := by
  classical
  let h_step_hyp_27066 : Fin n → (B →ₐ[O] F) := fun i => ((χ i).restrictScalars O).comp B.val
  have h_eq_hyp_354 : ∀ i x, h_step_hyp_27066 i x = χ i x.1 := fun _ _ => rfl
  have det_exists_lem_30 : ∀ x : B, x ∈ I.comap B.val ↔ ∀ i, h_step_hyp_27066 i x = 0 := fun x => hI x.1
  have coeff_ne_zero_of_val_lem : ∀ i j, i ≠ j → ∃ f : B, χ i f.1 ≠ χ j f.1 := by
    intro i j hij
    by_contra hc
    push Not at hc
    apply hij
    apply hinj
    have := LinearMap.ext_on h_mem_hyp_2074 (f := (χ i).toLinearMap) (g := (χ j).toLinearMap)
      (fun y hy => hc ⟨y, hy⟩)
    exact AlgHom.ext fun x => LinearMap.congr_fun this x
  intro hm
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i (x : B), w (χ i x.1) ≤ 1 := fun i x => (hm i).1 x.1 x.2
  let θ : Fin n → (B →ₐ[O] O) := fun k => wittSubspaceDef_976 (h_step_hyp_27066 k) (fun x => (hO _).2 (supp_coeff_le_of_mvpoly_poly_lem_80 k x))
  have hcomp : ∀ k (c d : O) (x : B),
      h_step_hyp_27066 k (c • (x - algebraMap O B d)) = (c : F) * (χ k x.1 - d) := by
    intro k c d x
    rw [map_smul, map_sub, AlgHom.commutes, h_eq_hyp_354, Algebra.smul_def]
    rfl
  have hs : ∀ i, ∃ s : B, h_step_hyp_27066 i s = 1 ∧ ∀ j ≠ i, h_step_hyp_27066 j s = 0 := by
    intro i
    apply witt_subspace_exists_lem_174 h_step_hyp_27066 i
    intro j hji
    obtain ⟨f, hf, h1⟩ := (hm i).2 j hji
    have hu0 : χ i f - χ j f ≠ 0 := by
      intro h
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    have h_step_hyp_29152 : (χ i f - χ j f)⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, h1]; simp)
    have h_mem_hyp_3294 : χ j f ∈ O := (hO _).2 (supp_coeff_le_of_mvpoly_poly_lem_80 j ⟨f, hf⟩)
    refine ⟨(⟨_, h_step_hyp_29152⟩ : O) • (⟨f, hf⟩ - algebraMap O B ⟨χ j f, h_mem_hyp_3294⟩), ?_, ?_⟩
    · rw [hcomp]
      exact inv_mul_cancel₀ hu0
    · rw [hcomp]
      show _ * (χ j f - χ j f) = 0
      simp
  choose s hs1 det_eq_lem_132 using hs
  let Φ : B →ₐ[O] (Fin n → O) := AlgHom.pi θ
  have hΦ : ∀ x k, (Φ x k : F) = h_step_hyp_27066 k x := fun _ _ => rfl
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨∑ l, y l • s l, ?_⟩
    funext k
    apply Subtype.ext
    rw [hΦ, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_single k]
    · rw [hs1, Algebra.smul_def, mul_one]
      rfl
    · intro l _ hl
      rw [det_eq_lem_132 l k hl.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h_step_hyp_51736 : RingHom.ker Φ = I.comap B.val := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_comap, hI]
    constructor
    · intro h k
      have := congrArg (fun z => ((z k : O) : F)) h
      simp only [hΦ, h_eq_hyp_354, Pi.zero_apply, ZeroMemClass.coe_zero] at this
      exact this
    · intro h
      funext k
      apply Subtype.ext
      exact h k
  have e : (B ⧸ I.comap B.val) ≃ₐ[O] (Fin n → O) :=
    (Ideal.quotientEquivAlgOfEq O h_step_hyp_51736.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  exact witt_subspace_finite_lem_6 e


end WittSubspaceNs1206

theorem WittSubspaceNs1206 : IsCoreArithmeticEqPred1216 := by
  intro _ F _ _ g n A χ I w hinj hI
  constructor
  · rintro ⟨ι, μ, O, B, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩
    exact ⟨ι, μ, O, B, h1, h2, h3, h4, h5, WittSubspaceNs1206.witt_subspace_exists_of_fin_place_ideal_lem_2 χ I w hinj hI O B h2 h4 ⟨core_arithmetic_eq_lem_23628, h7⟩⟩
  · rintro ⟨ι, μ, O, B, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩
    obtain ⟨h7, h_dvd_hyp_98⟩ := WittSubspaceNs1206.witt_subspace_exists_of_fin_place_ideal_lem χ I w hinj hI O B h2 h4 core_arithmetic_eq_lem_23628
    exact ⟨ι, μ, O, B, h1, h2, h3, h4, h5, h7, h_dvd_hyp_98⟩

end Arithmetic2.SmoothCurve
