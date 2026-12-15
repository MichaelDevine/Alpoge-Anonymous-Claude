import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem abelian_heights_prop_lem_178 {σ K : Type} [CommRing K] {t : σ → K} {g g' : ℕ} (h : g ≤ g')
    (ht : Exceptional g t) : Exceptional g' t := by
  obtain ⟨H, h0, hb, core_arithmetic_eq_lem_15176⟩ := ht
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, core_arithmetic_eq_lem_15176⟩

private theorem artin_galois_prop_lem_3028 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_88 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) :=
  (comp_aeval_apply y ρ.toIntAlgHom P).symm

private theorem artin_galois_eq_lem_8608 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {y : σ → A} {x : A} {g : ℕ}
    (hx : AlgOfSize g y x) : AlgOfSize g (ρ ∘ y) (ρ x) := by
  obtain ⟨H, h0, hb, core_arithmetic_eq_lem_15176⟩ := hx
  refine ⟨H, h0, hb, ?_⟩
  have : (fun o : Option σ => o.elim (ρ x) (ρ ∘ y)) = ρ ∘ fun o : Option σ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [this, combinatorics_graph_eq_of_mvpoly_poly_lem_88, core_arithmetic_eq_lem_15176, map_zero]

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 i

private theorem mvpoly_poly_prop_lem_302 {σ : Type} (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 i) k

private theorem polynomial_rings_prop_of_poly_coeff_lem_8 {σ L : Type} [CommRing L] {y : σ → L} {x : L} {g k : ℕ} (hk : 0 < k)
    (hx : AlgOfSize g y (x ^ k)) : AlgOfSize (g + g * k) y x := by
  obtain ⟨H, h0, hb, core_arithmetic_eq_lem_15176⟩ := hx
  let f : Option σ → MvPolynomial (Option σ) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hind : AlgebraicIndependent ℤ f := by
    have hX := MvPolynomial.algebraicIndependent_X (Option σ) ℤ
    have hX' : (MvPolynomial.X : Option σ → MvPolynomial (Option σ) ℤ) =
        fun o => o.elim (X none) fun l => X (some l) := by
      funext o; cases o <;> rfl
    rw [hX', AlgebraicIndependent.option_iff] at hX
    exact AlgebraicIndependent.option_iff.2 ⟨hX.1, hX.2.pow hk⟩
  refine ⟨aeval f H, ?_, ?_, ?_⟩
  · intro h
    apply h0
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (h.trans (map_zero _).symm)
  · refine (combinatorics_graph_eq_lem_6106 _ _ g k H H).2.2.2.2.2.2.2.2.2.2.2.1 hb f ?_
    intro o
    cases o
    · simpa [f] using mvpoly_poly_prop_lem_302 (σ := Option σ) none k
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hk (mvpoly_poly_inj_le_lem_8 _)
  · change aeval _ (bind₁ f H) = 0
    rw [aeval_bind₁]
    convert core_arithmetic_eq_lem_15176 using 3
    funext o
    cases o <;> simp [f]

private theorem polynomial_rings_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem witt_subspace_le_lem_294 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  induction j, hij using Nat.le_induction with
  | base => exact hG.1.iterate i hb
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((polynomial_rings_le_lem_1586 hG _).trans' (by omega))

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hL : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) :
    x ≤ G' b :=
  (hx.trans (witt_subspace_le_lem_294 hL.1 hi le_rfl)).trans (hL.2 b)

private theorem mvpoly_poly_prop_lem_314 {σ : Type} (i : σ) : Bounded2 2 (X i - 1 : MvPolynomial σ ℤ) := by
  have h := (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X i) (C (-1))).2.2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 i)
    ((combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.2.1 (-1) (by norm_num))
  simpa [sub_eq_add_neg] using h

private theorem matrix_linear_le_lem_1434 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 := by
  refine ⟨X none, fun h => ?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_inj_le_lem_8 none), by simp⟩
  simpa using congrArg (eval fun _ => (1 : ℤ)) h

private theorem polynomial_rings_prop_lem_778 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 2 ≤ g) : AlgOfSize g y 1 := by
  refine ⟨X none - 1, fun h => ?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_prop_lem_314 none), by simp⟩
  simpa using congrArg (eval fun _ => (0 : ℤ)) h

private theorem GaloisGaloisStruct (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (c : F) {k : ℕ} (hk : 0 < k) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁)
      (_ : IsScalarTower F E E₁) (_ : IsGalois F E₁) (ν : E₁), ν ^ k = algebraMap F E₁ c := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F E
  have := hp
  let q : Polynomial F := p * (Polynomial.X ^ k - Polynomial.C c)
  have hr : Polynomial.X ^ k - Polynomial.C c ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk c
  have hq : q ≠ 0 := mul_ne_zero hps.ne_zero hr
  let E₁ := q.SplittingField
  have hsq := Polynomial.SplittingField.splits q
  have hq' : Polynomial.map (algebraMap F E₁) q ≠ 0 := Polynomial.map_ne_zero hq
  have mvpoly_poly_submodule_exists_lem_6 : (Polynomial.map (algebraMap F E₁) p).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hsr : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have IsPolyCoeffNatDegLePred6 : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨ν, hν⟩ := hsr.exists_eval_eq_zero IsPolyCoeffNatDegLePred6
  let φ : E →ₐ[F] E₁ := Polynomial.IsSplittingField.lift E p mvpoly_poly_submodule_exists_lem_6
  let _ : Algebra E E₁ := φ.toRingHom.toAlgebra
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : Algebra.IsSeparable F E₁ := Algebra.IsSeparable.of_integral F E₁
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algHom φ, {}, ν, ?_⟩
  simpa [sub_eq_zero] using hν

namespace CoreArithmeticNs2252
variable {G : ℕ → ℕ} {n : ℕ} (X : CoreArithmeticNs2252 n)

private theorem mvpoly_poly_eq_lem_1104 {g : ℕ} (hg : 2 ≤ g) (l : Fin n) : AlgOfSize g X.τ (X.τ l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 hg ((combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))).2.2.2.2.2.1
      (mvpoly_poly_inj_le_lem_8 _) ((combinatorics_graph_eq_lem_6106 _ (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 _)))

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_60 (hV : SchemesCurvesNs258 G) {E : Type} [Field E] (z : ArtinGaloisDefsNs6 X.K E) {S : ℕ}
    (hnS : n ≤ S) (hgen : X.ArtinGaloisNs1996 z (G S)) {ι : Type} [Fintype ι] (w : ι → X.K) (hw : ∀ i, AlgOfSize S X.τ (w i))
    (P : MvPolynomial ι ℤ) (hP : Bounded2 S P) (h0 : aeval (z.val ∘ w) P = 0) : aeval w P = 0 :=
  (((hV S n X E z hnS hgen).2.2 ι w hw).1 P).2 hP h0

private theorem artin_galois_prop_lem_140 (hV : SchemesCurvesNs258 G) {E : Type} [Field E] (z : ArtinGaloisDefsNs6 X.K E) {σ S : ℕ} (hnS : n ≤ S)
    (h_log_height_hyp_40 : σ ≤ S) (h2 : 2 ≤ S) (hgen : X.ArtinGaloisNs1996 z (G S)) (hL : X.ConvexMeasureNs16 z.val S) : X.ConvexMeasureNs16 z.val σ := by
  intro L _ ρ y hy
  obtain ⟨a, ha, h_supp_subset_hyp_14⟩ := hL L ρ y (artin_galois_prop_lem_3028 h_log_height_hyp_40 hy)
  refine ⟨a, ?_, h_supp_subset_hyp_14⟩
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_matrix_mem_hyp_2⟩ := hy
  refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩
  have hw : ∀ o : Option (Fin n), AlgOfSize S X.τ (o.elim a X.τ) := by
    intro o; cases o
    · exact ha
    · exact X.mvpoly_poly_eq_lem_1104 h2 _
  refine X.artin_galois_eq_zero_of_mvpoly_poly_lem_60 hV z hnS hgen _ hw H (witt_subspace_prop_of_mvpoly_poly_lem_190 h_log_height_hyp_40 h_step_hyp_60686) ?_
  apply ρ.injective
  rw [← combinatorics_graph_eq_of_mvpoly_poly_lem_88, map_zero, ← h_matrix_mem_hyp_2]
  congr 2
  funext o; cases o
  · exact h_supp_subset_hyp_14
  · rfl

end CoreArithmeticNs2252

namespace System
variable (Q : System)

private theorem artin_galois_eq_lem_4024 {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A) (p : Fin Q.N) :
    Q.pow (ρ ∘ y) p = ρ (Q.pow y p) := by
  unfold System.pow; split_ifs <;> simp

private theorem artin_galois_prop_lem_2660 {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A)
    (h : Q.IsWittSubspacePropPred52 (ρ ∘ y)) : Q.IsWittSubspacePropPred52 y := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ρ.injective ?_, l, fun h0 => h2 ?_⟩
  · rw [← combinatorics_graph_eq_of_mvpoly_poly_lem_88, h1, map_zero]
  · rw [combinatorics_graph_eq_of_mvpoly_poly_lem_88, h0, map_zero]

private theorem polynomial_rings_le_lem_1326 {s s' : ℕ} (h : s ≤ s') (hs : Q.PolynomialRingsNs10 s) : Q.PolynomialRingsNs10 s' :=
  ⟨hs.1.trans h, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h (hs.2 i).1, fun S => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h ((hs.2 i).2 S).1,
    witt_subspace_prop_of_mvpoly_poly_lem_190 h ((hs.2 i).2 S).2⟩⟩⟩

end System

private theorem CoreArithmeticNs2252.polynomial_rings_prop_lem_384 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.ArtinGaloisNs1996 z e) : X.ArtinGaloisNs1996 z e' :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

theorem artin_galois_eq_lem_388 : ArtinGaloisNs198 := by
  intro h_step_hyp_21286 G G' hL _ hV h_le_hyp_14450 h_step_hyp_34708 s e n Q F _ _ x p₀ T hQs h_eq_hyp_9128 hx hwt hx0 hns artin_galois_eq_lem_7136 h_step_hyp_41356 hsize
  have hG := hL.1
  set t : Fin n → F := fun l => Q.pow x (T l) / Q.pow x p₀
  obtain ⟨s₁, hs₁, h_step_hyp_5386, h_step_hyp_44314⟩ := h_step_hyp_34708 (G s)
  have hsG : s + 2 ≤ G s := polynomial_rings_le_lem_1586 hG s
  have hW : 0 < Q.W := h_eq_hyp_9128.weights.1
  have h_step_hyp_13802 : 2 * Q.N + Q.W ≤ s := by have := hQs.1; omega
  have h2 : G s ≤ G^[2] s := hG.1 (by omega)
  have h_le_hyp_11262 : s₁ ≤ G^[2] s := h_step_hyp_5386
  have h_le_hyp_9216 : s₁ ≤ G^[3] e := h_le_hyp_11262.trans (witt_subspace_le_lem_294 hG (i := 2) (j := 3) (by norm_num) artin_galois_eq_lem_7136)
  have h_le_hyp_5340 : G s₁ ≤ G^[3] s := hG.1 h_step_hyp_5386
  have h_le_hyp_1038 : G s₁ ≤ G^[3] e := h_le_hyp_5340.trans (witt_subspace_le_lem_294 hG le_rfl artin_galois_eq_lem_7136)
  have h_le_hyp_1848 : G s₁ ≤ G' s := polynomial_rings_le_lem_1000 hL h_le_hyp_5340 (by norm_num)
  have h_le_hyp_8328 : s₁ ≤ G' s := polynomial_rings_le_lem_1000 hL h_le_hyp_11262 (by norm_num)
  have h_not_hyp_192 : ¬ Exceptional (G (G^[3] e)) t := fun h =>
    h_step_hyp_41356 (abelian_heights_prop_lem_178 (polynomial_rings_le_lem_1000 hL (i := 4) (Function.iterate_succ_apply' G 3 e).symm.le (by norm_num)) h)
  obtain ⟨X, E, _, _, _, z, h_eq_hyp_8870, hrank, h_step_hyp_61058, h_step_hyp_20206, hτ, h_step_hyp_47520, h_step_hyp_6092⟩ :=
    h_le_hyp_14450 s₁ (G^[3] e) n F t (by omega) h_le_hyp_9216 h_not_hyp_192
  have := h_eq_hyp_8870
  have hw₀ : 0 < (Q.wt p₀).toNat := by omega
  obtain ⟨E₁, _, _, _, _, _, _, ν, hν⟩ := GaloisGaloisStruct F E (x p₀) hw₀
  have h_step_hyp_18960 : algebraMap F E₁ (x p₀) ≠ 0 := (map_ne_zero _).2 hx0
  have h_lt_hyp_468 : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow hw₀.ne'] at hν
    exact h_step_hyp_18960 hν.symm
  set x₁ : Fin Q.N → E₁ := Q.tensorLiouvilleDef_6 ν⁻¹ (algebraMap F E₁ ∘ x) with hx₁
  obtain ⟨h_step_hyp_6862, h_step_hyp_49032, -⟩ := h_step_hyp_21286 Q F E₁ (algebraMap F E₁) x ν⁻¹ h_eq_hyp_9128 hx (inv_ne_zero h_lt_hyp_468)
  have h_step_hyp_36790 : x₁ p₀ = 1 := by
    simp only [hx₁, System.tensorLiouvilleDef_6, Function.comp]
    rw [← Int.toNat_of_nonneg hwt.le, zpow_natCast, inv_pow, hν, inv_mul_cancel₀ h_step_hyp_18960]
  have h_le_hyp_3686 : ν⁻¹ ^ Q.W * algebraMap F E₁ (Q.pow x p₀) = 1 := by
    have h1 : Q.pow x₁ p₀ = 1 := by
      unfold System.pow
      simp only [hwt, ↓reduceIte, h_step_hyp_36790, one_pow]
    rw [← h_step_hyp_49032 p₀]
    exact h1
  have h_step_hyp_41904 : ∀ p, Q.pow x₁ p = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
    intro p
    have coeff_ne_zero_of_val_lem : algebraMap F E₁ (Q.pow x p₀) ≠ 0 := fun h => by
      rw [h, mul_zero] at h_le_hyp_3686
      exact zero_ne_one h_le_hyp_3686
    rw [h_step_hyp_49032 p, map_div₀, eq_div_iff coeff_ne_zero_of_val_lem]
    linear_combination (algebraMap F E₁ (Q.pow x p)) * h_le_hyp_3686
  have h_step_hyp_59096 : algebraMap E E₁ ∘ z.val ∘ X.τ = algebraMap F E₁ ∘ t := by
    rw [hτ]
    funext l
    simp [IsScalarTower.algebraMap_apply F E E₁]
  have hss : s + s * s ≤ G s := by
    have h1 := hG.2 s
    have h3 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_step_hyp_43566 : ∀ p, AlgOfSize (G s) (algebraMap E E₁ ∘ z.val ∘ X.τ) (x₁ p) := by
    intro p
    rw [h_step_hyp_59096]
    by_cases hp : 0 < Q.wt p
    · have hdvd : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) (h_eq_hyp_9128.weights.2.1 p hp.ne')
      have hk : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      have h_eq_hyp_678 : Q.W / (Q.wt p).toNat ≤ Q.W := Nat.div_le_self _ _
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : x₁ p ^ (Q.W / (Q.wt p).toNat) = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
        rw [← h_step_hyp_41904 p]
        unfold System.pow
        simp only [hp, ↓reduceIte]
      have h := polynomial_rings_prop_of_poly_coeff_lem_8 hk (witt_subspace_prop_of_mvpoly_poly_lem_138 ▸ artin_galois_eq_lem_8608 (algebraMap F E₁) (hsize p))
      refine artin_galois_prop_lem_3028 ?_ h
      have : s * (Q.W / (Q.wt p).toNat) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (h_eq_hyp_9128.point F x hx).2.1 p (not_lt.1 hp) with h0 | ⟨hw0, h1⟩
      · have : x₁ p = 0 := by simp [hx₁, System.tensorLiouvilleDef_6, h0]
        rw [this]
        exact matrix_linear_le_lem_1434 (by      omega)
      · have : x₁ p = 1 := by simp [hx₁, System.tensorLiouvilleDef_6, h1, hw0]
        rw [this]
        exact polynomial_rings_prop_lem_778 (by      omega)
  have h_step_hyp_36226 : X.ArtinGaloisNs1996 z (G s₁) := CoreArithmeticNs2252.polynomial_rings_prop_lem_384 h_le_hyp_1038 h_step_hyp_20206
  have h_step_hyp_30130 := X.artin_galois_prop_lem_140 hV z (σ := G s) (S := s₁) (by omega) hs₁.le (by omega) h_step_hyp_36226 h_step_hyp_6092
  choose x' h_step_hyp_1686 h_step_hyp_19620 using fun p => h_step_hyp_30130 E₁ (algebraMap E E₁) (x₁ p) (h_step_hyp_43566 p)
  have h_step_hyp_526 : algebraMap E E₁ ∘ z.val ∘ x' = x₁ := funext h_step_hyp_19620
  have h_step_hyp_17622 : Q.IsWittSubspacePropPred52 (z.val ∘ x') := Q.artin_galois_prop_lem_2660 (algebraMap E E₁) _ (by rw [h_step_hyp_526]; exact h_step_hyp_6862)
  have matrix_linear_le_lem_2438 : X.ConvexMeasureNs1988 (G s) x' := ⟨by omega, h_step_hyp_1686⟩
  obtain ⟨h_step_hyp_29500, h_step_hyp_4890, h_step_hyp_58128, hcard, hfo, h_step_hyp_51756⟩ := h_step_hyp_44314 n Q X E z x' (Q.polynomial_rings_le_lem_1326 (by omega) hQs) h_eq_hyp_9128
    (by omega) matrix_linear_le_lem_2438 (CoreArithmeticNs2252.polynomial_rings_prop_lem_384 (witt_subspace_le_lem_294 hG (i := 2) (j := 3) (by norm_num) artin_galois_eq_lem_7136) h_step_hyp_20206) h_step_hyp_47520 h_step_hyp_6092 h_step_hyp_17622
  have h_step_hyp_60128 : ∀ p, AlgOfSize s₁ X.τ (x' p) := fun p => artin_galois_prop_lem_3028 hs₁.le (h_step_hyp_1686 p)
  have h_step_hyp_30742 : x' p₀ = 1 := by
    have core_arithmetic_eq_lem_15176 : z.val (x' p₀) = 1 := (algebraMap E E₁).injective (by rw [map_one]; exact (h_step_hyp_19620 p₀).trans h_step_hyp_36790)
    have h := X.artin_galois_eq_zero_of_mvpoly_poly_lem_60 hV z (S := s₁) (by omega) h_step_hyp_36226 x' h_step_hyp_60128 (MvPolynomial.X p₀ - 1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_prop_lem_314 p₀)) (by simp [core_arithmetic_eq_lem_15176])
    simpa [sub_eq_zero] using h
  have h_step_hyp_20686 : ∀ l, Q.pow x' (T l) = X.τ l := by
    intro l
    let w : Fin Q.N ⊕ Fin n → X.K := Sum.elim x' X.τ
    let A : MvPolynomial (Fin Q.N ⊕ Fin n) ℤ :=
      if 0 < Q.wt (T l) then MvPolynomial.X (Sum.inl (T l)) ^ (Q.W / (Q.wt (T l)).toNat) else 0
    have h_eq_hyp_998 : ∀ (K : Type) [Field K] (v : Fin Q.N ⊕ Fin n → K),
        aeval v (A - MvPolynomial.X (Sum.inr l)) = Q.pow (v ∘ Sum.inl) (T l) - v (Sum.inr l) := by
      intro K _ v
      simp only [A, System.pow]
      split_ifs <;> simp
    have h_step_hyp_35412 : ∀ i, AlgOfSize s₁ X.τ (w i) := by
      rintro (p | l)
      exacts [h_step_hyp_60128 p, X.mvpoly_poly_eq_lem_1104 (by omega) l]
    have hA : Bounded2 s A := by
      simp only [A]
      split_ifs
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (le_trans (Nat.div_le_self _ _) (by omega)) (mvpoly_poly_prop_lem_302 _ _)
      · exact (combinatorics_graph_eq_lem_6106 (Fin Q.N ⊕ Fin n) (Fin Q.N ⊕ Fin n) s s 0 0).2.1
    have hPb : Bounded2 s₁ (A - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_eq_add_neg]
      refine witt_subspace_prop_of_mvpoly_poly_lem_190 (g := s + 1) (by omega) ((combinatorics_graph_eq_lem_6106 _ (Fin Q.N ⊕ Fin n) s s A (-MvPolynomial.X (Sum.inr l))).2.2.2.2.2.1 hA ?_)
      exact (combinatorics_graph_eq_lem_6106 _ (Fin Q.N ⊕ Fin n) s s (MvPolynomial.X (Sum.inr l)) 0).2.2.2.2.1
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _))
    have h := X.artin_galois_eq_zero_of_mvpoly_poly_lem_60 hV z (by omega) h_step_hyp_36226 w h_step_hyp_35412 _ hPb ?_
    · rw [h_eq_hyp_998] at h
      simpa [w, sub_eq_zero] using h
    · rw [h_eq_hyp_998]
      apply (algebraMap E E₁).injective
      rw [map_sub, map_zero, ← Q.artin_galois_eq_lem_4024, sub_eq_zero]
      have h1 : algebraMap E E₁ ∘ (z.val ∘ w) ∘ Sum.inl = x₁ := by rw [← h_step_hyp_526]; rfl
      have h2 := congrFun h_step_hyp_59096 l
      simp only [Function.comp_apply] at h2
      rw [h1, h_step_hyp_41904]
      exact h2.symm
  refine ⟨X, E, inferInstance, inferInstance, inferInstance, z, x', h_eq_hyp_8870, hrank.trans h_le_hyp_1848, ?_,
    CoreArithmeticNs2252.polynomial_rings_prop_lem_384 (show e ≤ G^[3] e from witt_subspace_le_lem_294 hG (i := 0) (by norm_num) le_rfl) h_step_hyp_20206, ?_, ?_, hfo⟩
  · obtain ⟨h1, h2, r, w, ⟨hr, hw⟩, h3, h4⟩ := h_step_hyp_61058
    exact ⟨h1.trans h_le_hyp_1848, h2, r, w, ⟨hr.trans h_le_hyp_1848, fun i => artin_galois_prop_lem_3028 h_le_hyp_1848 (hw i)⟩, h3, h4⟩
  · obtain ⟨-, -, r, w, ⟨hr, hw⟩, h3, -⟩ := h_step_hyp_61058
    refine ⟨Q.polynomial_rings_le_lem_1326 (polynomial_rings_le_lem_1000 hL (i := 0) le_rfl (by norm_num)) hQs,
      ⟨X.basis.1, by omega, r, hr.trans h_le_hyp_1848, w, fun i => artin_galois_prop_lem_3028 h_le_hyp_1848 (hw i), h3⟩,
      ⟨h_step_hyp_29500, h_step_hyp_4890, hcard.trans (by exact_mod_cast (polynomial_rings_le_lem_1000 hL (i := 2) le_rfl (by norm_num))), ⟨p₀, hwt, h_step_hyp_30742⟩,
        fun l => ⟨T l, h_step_hyp_20686 l⟩⟩, fun w hw => ?_⟩
    obtain ⟨⟨hr', hw'⟩, hd⟩ := h_step_hyp_51756 w hw
    refine ⟨⟨hr'.trans h_le_hyp_8328, fun i => artin_galois_prop_lem_3028 h_le_hyp_8328 (hw' i)⟩, fun p hp => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hd p hp
    exact ⟨a, artin_galois_prop_lem_3028 h_le_hyp_8328 ha, ha'⟩
  · refine ⟨h_step_hyp_17622, h_step_hyp_58128, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ν, h_lt_hyp_468, ?_⟩
    rw [h_step_hyp_526]
    funext p
    simp only [hx₁, System.tensorLiouvilleDef_6, Function.comp_apply]
    rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ h_lt_hyp_468, one_zpow, one_mul]

end Arithmetic2.MilnorWood.Cone
