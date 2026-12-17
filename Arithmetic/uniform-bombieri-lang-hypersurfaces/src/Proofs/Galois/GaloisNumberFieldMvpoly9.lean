import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_7501 {σ K : Type} [CommRing K] {t : σ → K} {g g' : ℕ} (h : g ≤ g')
    (ht : aux_sym_6190 g t) : aux_sym_6190 g' t := by
  obtain ⟨H, h0, hb, aux_sym_6589⟩ := ht
  exact ⟨H, h0, aux_sym_6714 h hb, aux_sym_6589⟩

private theorem aux_sym_10705 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_lem_7501 h hx

private theorem aeval_eq_of_mvpoly_ring_hom_lem_33 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) :=
  (comp_aeval_apply y ρ.toIntAlgHom P).symm

private theorem aux_lem_27106 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {y : σ → A} {x : A} {g : ℕ}
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g (ρ ∘ y) (ρ x) := by
  obtain ⟨H, h0, hb, aux_sym_6589⟩ := hx
  refine ⟨H, h0, hb, ?_⟩
  have : (fun o : Option σ => o.elim (ρ x) (ρ ∘ y)) = ρ ∘ fun o : Option σ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [this, aeval_eq_of_mvpoly_ring_hom_lem_33, aux_sym_6589, map_zero]

private theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 i

private theorem mvpoly_lem_247 {σ : Type} (i : σ) (k : ℕ) : aux_sym_388 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ 1 1 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_lem_226 i) k

private theorem aux_lem_26023 {σ L : Type} [CommRing L] {y : σ → L} {x : L} {g k : ℕ} (hk : 0 < k)
    (hx : aux_sym_9536 g y (x ^ k)) : aux_sym_9536 (g + g * k) y x := by
  obtain ⟨H, h0, hb, aux_sym_6589⟩ := hx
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
  · refine (aux_lem_31905 _ _ g k H H).2.2.2.2.2.2.2.2.2.2.2.1 hb f ?_
    intro o
    cases o
    · simpa [f] using mvpoly_lem_247 (σ := Option σ) none k
    · exact aux_sym_6714 hk (mvpoly_lem_226 _)
  · change aeval _ (bind₁ f H) = 0
    rw [aeval_bind₁]
    convert aux_sym_6589 using 3
    funext o
    cases o <;> simp [f]

private theorem aux_le_lem_8671 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem aux_le_lem_2440 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  induction j, hij using Nat.le_induction with
  | base => exact hG.1.iterate i hb
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((aux_le_lem_8671 hG _).trans' (by omega))

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hL : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) :
    x ≤ G' b :=
  (hx.trans (aux_le_lem_2440 hL.1 hi le_rfl)).trans (hL.2 b)

private theorem mvpoly_lem_255 {σ : Type} (i : σ) : aux_sym_388 2 (X i - 1 : MvPolynomial σ ℤ) := by
  have h := (aux_lem_31905 σ σ 1 1 (X i) (C (-1))).2.2.2.2.2.1 (mvpoly_lem_226 i)
    ((aux_lem_31905 σ σ 1 1 0 0).2.2.2.1 (-1) (by norm_num))
  simpa [sub_eq_add_neg] using h

private theorem aux_lem_19447 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 1 ≤ g) : aux_sym_9536 g y 0 := by
  refine ⟨X none, fun h => ?_, aux_sym_6714 hg (mvpoly_lem_226 none), by simp⟩
  simpa using congrArg (eval fun _ => (1 : ℤ)) h

private theorem aux_lem_12297 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 2 ≤ g) : aux_sym_9536 g y 1 := by
  refine ⟨X none - 1, fun h => ?_, aux_sym_6714 hg (mvpoly_lem_255 none), by simp⟩
  simpa using congrArg (eval fun _ => (0 : ℤ)) h

private theorem eq_of_number_field_lem_30 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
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
  have aux_sym_2720 : (Polynomial.map (algebraMap F E₁) p).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hsr : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have aux_sym_8921 : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨ν, hν⟩ := hsr.exists_eval_eq_zero aux_sym_8921
  let φ : E →ₐ[F] E₁ := Polynomial.IsSplittingField.lift E p aux_sym_2720
  let _ : Algebra E E₁ := φ.toRingHom.toAlgebra
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : Algebra.IsSeparable F E₁ := Algebra.IsSeparable.of_integral F E₁
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algHom φ, {}, ν, ?_⟩
  simpa [sub_eq_zero] using hν

namespace aux_sym_6047
variable {G : ℕ → ℕ} {n : ℕ} (X : aux_sym_6047 n)

private theorem aux_lem_13589 {g : ℕ} (hg : 2 ≤ g) (l : Fin n) : aux_sym_9536 g X.τ (X.τ l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact aux_sym_6714 hg ((aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))).2.2.2.2.2.1
      (mvpoly_lem_226 _) ((aux_lem_31905 _ (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (mvpoly_lem_226 _)))

private theorem aeval_eq_zero_of_mvpoly_lem_27 (hV : AuxNs1781 G) {E : Type} [Field E] (z : aux_sym_3292 X.K E) {S : ℕ}
    (hnS : n ≤ S) (hgen : X.AuxNs4317 z (G S)) {ι : Type} [Fintype ι] (w : ι → X.K) (hw : ∀ i, aux_sym_9536 S X.τ (w i))
    (P : MvPolynomial ι ℤ) (hP : aux_sym_388 S P) (h0 : aeval (z.val ∘ w) P = 0) : aeval w P = 0 :=
  (((hV S n X E z hnS hgen).2.2 ι w hw).1 P).2 hP h0

private theorem aux_lem_1451 (hV : AuxNs1781 G) {E : Type} [Field E] (z : aux_sym_3292 X.K E) {σ S : ℕ} (hnS : n ≤ S)
    (h_step_23319 : σ ≤ S) (h2 : 2 ≤ S) (hgen : X.AuxNs4317 z (G S)) (hL : X.aux_sym_57 z.val S) : X.aux_sym_57 z.val σ := by
  intro L _ ρ y hy
  obtain ⟨a, ha, h_step_30364⟩ := hL L ρ y (aux_sym_10705 h_step_23319 hy)
  refine ⟨a, ?_, h_step_30364⟩
  obtain ⟨H, h_step_8519, h_step_53716, h_step_26561⟩ := hy
  refine ⟨H, h_step_8519, h_step_53716, ?_⟩
  have hw : ∀ o : Option (Fin n), aux_sym_9536 S X.τ (o.elim a X.τ) := by
    intro o; cases o
    · exact ha
    · exact X.aux_lem_13589 h2 _
  refine X.aeval_eq_zero_of_mvpoly_lem_27 hV z hnS hgen _ hw H (aux_sym_6714 h_step_23319 h_step_53716) ?_
  apply ρ.injective
  rw [← aeval_eq_of_mvpoly_ring_hom_lem_33, map_zero, ← h_step_26561]
  congr 2
  funext o; cases o
  · exact h_step_30364
  · rfl

end aux_sym_6047

namespace System
variable (Q : System)

private theorem aux_eq_lem_6453 {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A) (p : Fin Q.N) :
    Q.pow (ρ ∘ y) p = ρ (Q.pow y p) := by
  unfold System.pow; split_ifs <;> simp

private theorem of_ring_hom_lem_191 {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A)
    (h : Q.aux_decl_954 (ρ ∘ y)) : Q.aux_decl_954 y := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ρ.injective ?_, l, fun h0 => h2 ?_⟩
  · rw [← aeval_eq_of_mvpoly_ring_hom_lem_33, h1, map_zero]
  · rw [aeval_eq_of_mvpoly_ring_hom_lem_33, h0, map_zero]

private theorem aux_sym_7553 {s s' : ℕ} (h : s ≤ s') (hs : Q.AuxNs32 s) : Q.AuxNs32 s' :=
  ⟨hs.1.trans h, fun i => ⟨aux_sym_6714 h (hs.2 i).1, fun S => ⟨aux_sym_6714 h ((hs.2 i).2 S).1,
    aux_sym_6714 h ((hs.2 i).2 S).2⟩⟩⟩

end System

private theorem aux_sym_6047.aux_lem_6294 {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.AuxNs4317 z e) : X.AuxNs4317 z e' :=
  fun f hf => hz f (aux_sym_10705 h hf)

theorem aux_lem_1396 : AuxNs691 := by
  intro h_step_18817 G G' hL _ hV h_step_52251 h_step_30584 s e n Q F _ _ x p₀ T hQs h_step_52295 hx hwt hx0 hns aux_sym_7598 h_step_36500 hsize
  have hG := hL.1
  set t : Fin n → F := fun l => Q.pow x (T l) / Q.pow x p₀
  obtain ⟨s₁, hs₁, h_step_4733, h_step_39156⟩ := h_step_30584 (G s)
  have hsG : s + 2 ≤ G s := aux_le_lem_8671 hG s
  have hW : 0 < Q.W := h_step_52295.weights.1
  have h_step_12165 : 2 * Q.N + Q.W ≤ s := by have := hQs.1; omega
  have h2 : G s ≤ G^[2] s := hG.1 (by omega)
  have h_step_40322 : s₁ ≤ G^[2] s := h_step_4733
  have h_step_32839 : s₁ ≤ G^[3] e := h_step_40322.trans (aux_le_lem_2440 hG (i := 2) (j := 3) (by norm_num) aux_sym_7598)
  have h_step_19131 : G s₁ ≤ G^[3] s := hG.1 h_step_4733
  have h_step_3751 : G s₁ ≤ G^[3] e := h_step_19131.trans (aux_le_lem_2440 hG le_rfl aux_sym_7598)
  have h_step_6855 : G s₁ ≤ G' s := aux_le_lem_5447 hL h_step_19131 (by norm_num)
  have h_step_29825 : s₁ ≤ G' s := aux_le_lem_5447 hL h_step_40322 (by norm_num)
  have h_step_52464 : ¬ aux_sym_6190 (G (G^[3] e)) t := fun h =>
    h_step_36500 (aux_lem_7501 (aux_le_lem_5447 hL (i := 4) (Function.iterate_succ_apply' G 3 e).symm.le (by norm_num)) h)
  obtain ⟨X, E, _, _, _, z, h_step_50758, hrank, h_step_54029, h_step_17875, hτ, h_step_42016, h_step_5315⟩ :=
    h_step_52251 s₁ (G^[3] e) n F t (by omega) h_step_32839 h_step_52464
  have := h_step_50758
  have hw₀ : 0 < (Q.wt p₀).toNat := by omega
  obtain ⟨E₁, _, _, _, _, _, _, ν, hν⟩ := eq_of_number_field_lem_30 F E (x p₀) hw₀
  have h_step_16757 : algebraMap F E₁ (x p₀) ≠ 0 := (map_ne_zero _).2 hx0
  have h_step_12390 : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow hw₀.ne'] at hν
    exact h_step_16757 hν.symm
  set x₁ : Fin Q.N → E₁ := Q.aux_sym_226 ν⁻¹ (algebraMap F E₁ ∘ x) with hx₁
  obtain ⟨h_step_6000, h_step_43382, -⟩ := h_step_18817 Q F E₁ (algebraMap F E₁) x ν⁻¹ h_step_52295 hx (inv_ne_zero h_step_12390)
  have h_step_32474 : x₁ p₀ = 1 := by
    simp only [hx₁, System.aux_sym_226, Function.comp]
    rw [← Int.toNat_of_nonneg hwt.le, zpow_natCast, inv_pow, hν, inv_mul_cancel₀ h_step_16757]
  have h_step_13362 : ν⁻¹ ^ Q.W * algebraMap F E₁ (Q.pow x p₀) = 1 := by
    have h1 : Q.pow x₁ p₀ = 1 := by
      unfold System.pow
      simp only [hwt, ↓reduceIte, h_step_32474, one_pow]
    rw [← h_step_43382 p₀]
    exact h1
  have h_step_36979 : ∀ p, Q.pow x₁ p = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
    intro p
    have aux_sym_8036 : algebraMap F E₁ (Q.pow x p₀) ≠ 0 := fun h => by
      rw [h, mul_zero] at h_step_13362
      exact zero_ne_one h_step_13362
    rw [h_step_43382 p, map_div₀, eq_div_iff aux_sym_8036]
    linear_combination (algebraMap F E₁ (Q.pow x p)) * h_step_13362
  have h_step_52297 : algebraMap E E₁ ∘ z.val ∘ X.τ = algebraMap F E₁ ∘ t := by
    rw [hτ]
    funext l
    simp [IsScalarTower.algebraMap_apply F E E₁]
  have hss : s + s * s ≤ G s := by
    have h1 := hG.2 s
    have h3 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_step_38467 : ∀ p, aux_sym_9536 (G s) (algebraMap E E₁ ∘ z.val ∘ X.τ) (x₁ p) := by
    intro p
    rw [h_step_52297]
    by_cases hp : 0 < Q.wt p
    · have hdvd : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) (h_step_52295.weights.2.1 p hp.ne')
      have hk : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      have h_step_4176 : Q.W / (Q.wt p).toNat ≤ Q.W := Nat.div_le_self _ _
      have aux_sym_5102 : x₁ p ^ (Q.W / (Q.wt p).toNat) = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
        rw [← h_step_36979 p]
        unfold System.pow
        simp only [hp, ↓reduceIte]
      have h := aux_lem_26023 hk (aux_sym_5102 ▸ aux_lem_27106 (algebraMap F E₁) (hsize p))
      refine aux_sym_10705 ?_ h
      have : s * (Q.W / (Q.wt p).toNat) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (h_step_52295.point F x hx).2.1 p (not_lt.1 hp) with h0 | ⟨hw0, h1⟩
      · have : x₁ p = 0 := by simp [hx₁, System.aux_sym_226, h0]
        rw [this]
        exact aux_lem_19447 (by      omega)
      · have : x₁ p = 1 := by simp [hx₁, System.aux_sym_226, h1, hw0]
        rw [this]
        exact aux_lem_12297 (by      omega)
  have h_step_31948 : X.AuxNs4317 z (G s₁) := aux_sym_6047.aux_lem_6294 h_step_3751 h_step_17875
  have h_step_26607 := X.aux_lem_1451 hV z (σ := G s) (S := s₁) (by omega) hs₁.le (by omega) h_step_31948 h_step_5315
  choose x' h_step_1462 h_step_17373 using fun p => h_step_26607 E₁ (algebraMap E E₁) (x₁ p) (h_step_38467 p)
  have h_step_421 : algebraMap E E₁ ∘ z.val ∘ x' = x₁ := funext h_step_17373
  have h_step_15531 : Q.aux_decl_954 (z.val ∘ x') := Q.of_ring_hom_lem_191 (algebraMap E E₁) _ (by rw [h_step_421]; exact h_step_6000)
  have aux_sym_10797 : X.AuxStruct302 (G s) x' := ⟨by omega, h_step_1462⟩
  obtain ⟨h_step_26073, h_step_4297, h_step_51431, hcard, hfo, h_step_45822⟩ := h_step_39156 n Q X E z x' (Q.aux_sym_7553 (by omega) hQs) h_step_52295
    (by omega) aux_sym_10797 (aux_sym_6047.aux_lem_6294 (aux_le_lem_2440 hG (i := 2) (j := 3) (by norm_num) aux_sym_7598) h_step_17875) h_step_42016 h_step_5315 h_step_15531
  have h_step_53232 : ∀ p, aux_sym_9536 s₁ X.τ (x' p) := fun p => aux_sym_10705 hs₁.le (h_step_1462 p)
  have h_step_27138 : x' p₀ = 1 := by
    have aux_sym_6589 : z.val (x' p₀) = 1 := (algebraMap E E₁).injective (by rw [map_one]; exact (h_step_17373 p₀).trans h_step_32474)
    have h := X.aeval_eq_zero_of_mvpoly_lem_27 hV z (S := s₁) (by omega) h_step_31948 x' h_step_53232 (MvPolynomial.X p₀ - 1)
      (aux_sym_6714 (by omega) (mvpoly_lem_255 p₀)) (by simp [aux_sym_6589])
    simpa [sub_eq_zero] using h
  have h_step_18305 : ∀ l, Q.pow x' (T l) = X.τ l := by
    intro l
    let w : Fin Q.N ⊕ Fin n → X.K := Sum.elim x' X.τ
    let A : MvPolynomial (Fin Q.N ⊕ Fin n) ℤ :=
      if 0 < Q.wt (T l) then MvPolynomial.X (Sum.inl (T l)) ^ (Q.W / (Q.wt (T l)).toNat) else 0
    have h_step_5868 : ∀ (K : Type) [Field K] (v : Fin Q.N ⊕ Fin n → K),
        aeval v (A - MvPolynomial.X (Sum.inr l)) = Q.pow (v ∘ Sum.inl) (T l) - v (Sum.inr l) := by
      intro K _ v
      simp only [A, System.pow]
      split_ifs <;> simp
    have h_step_31219 : ∀ i, aux_sym_9536 s₁ X.τ (w i) := by
      rintro (p | l)
      exacts [h_step_53232 p, X.aux_lem_13589 (by omega) l]
    have hA : aux_sym_388 s A := by
      simp only [A]
      split_ifs
      · exact aux_sym_6714 (le_trans (Nat.div_le_self _ _) (by omega)) (mvpoly_lem_247 _ _)
      · exact (aux_lem_31905 (Fin Q.N ⊕ Fin n) (Fin Q.N ⊕ Fin n) s s 0 0).2.1
    have hPb : aux_sym_388 s₁ (A - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_eq_add_neg]
      refine aux_sym_6714 (g := s + 1) (by omega) ((aux_lem_31905 _ (Fin Q.N ⊕ Fin n) s s A (-MvPolynomial.X (Sum.inr l))).2.2.2.2.2.1 hA ?_)
      exact (aux_lem_31905 _ (Fin Q.N ⊕ Fin n) s s (MvPolynomial.X (Sum.inr l)) 0).2.2.2.2.1
        (aux_sym_6714 (by omega) (mvpoly_lem_226 _))
    have h := X.aeval_eq_zero_of_mvpoly_lem_27 hV z (by omega) h_step_31948 w h_step_31219 _ hPb ?_
    · rw [h_step_5868] at h
      simpa [w, sub_eq_zero] using h
    · rw [h_step_5868]
      apply (algebraMap E E₁).injective
      rw [map_sub, map_zero, ← Q.aux_eq_lem_6453, sub_eq_zero]
      have h1 : algebraMap E E₁ ∘ (z.val ∘ w) ∘ Sum.inl = x₁ := by rw [← h_step_421]; rfl
      have h2 := congrFun h_step_52297 l
      simp only [Function.comp_apply] at h2
      rw [h1, h_step_36979]
      exact h2.symm
  refine ⟨X, E, inferInstance, inferInstance, inferInstance, z, x', h_step_50758, hrank.trans h_step_6855, ?_,
    aux_sym_6047.aux_lem_6294 (show e ≤ G^[3] e from aux_le_lem_2440 hG (i := 0) (by norm_num) le_rfl) h_step_17875, ?_, ?_, hfo⟩
  · obtain ⟨h1, h2, r, w, ⟨hr, hw⟩, h3, h4⟩ := h_step_54029
    exact ⟨h1.trans h_step_6855, h2, r, w, ⟨hr.trans h_step_6855, fun i => aux_sym_10705 h_step_6855 (hw i)⟩, h3, h4⟩
  · obtain ⟨-, -, r, w, ⟨hr, hw⟩, h3, -⟩ := h_step_54029
    refine ⟨Q.aux_sym_7553 (aux_le_lem_5447 hL (i := 0) le_rfl (by norm_num)) hQs,
      ⟨X.basis.1, by omega, r, hr.trans h_step_6855, w, fun i => aux_sym_10705 h_step_6855 (hw i), h3⟩,
      ⟨h_step_26073, h_step_4297, hcard.trans (by exact_mod_cast (aux_le_lem_5447 hL (i := 2) le_rfl (by norm_num))), ⟨p₀, hwt, h_step_27138⟩,
        fun l => ⟨T l, h_step_18305 l⟩⟩, fun w hw => ?_⟩
    obtain ⟨⟨hr', hw'⟩, hd⟩ := h_step_45822 w hw
    refine ⟨⟨hr'.trans h_step_29825, fun i => aux_sym_10705 h_step_29825 (hw' i)⟩, fun p hp => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hd p hp
    exact ⟨a, aux_sym_10705 h_step_29825 ha, ha'⟩
  · refine ⟨h_step_15531, h_step_51431, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ν, h_step_12390, ?_⟩
    rw [h_step_421]
    funext p
    simp only [hx₁, System.aux_sym_226, Function.comp_apply]
    rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ h_step_12390, one_zpow, one_mul]

end aux_sym_5167.aux_sym_7962.Cone
