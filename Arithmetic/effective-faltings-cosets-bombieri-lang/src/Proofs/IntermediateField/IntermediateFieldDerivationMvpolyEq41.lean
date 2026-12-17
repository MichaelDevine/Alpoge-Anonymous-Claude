module
public import Proofs.Derivation.DerivationMvpolyRingHomEq12
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly101
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero8
public import Proofs.Derivation.DerivationMvpolyFinset7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6821
open MvPolynomial AuxNs3590 AuxNs554 aux_sym_5167.AuxNs3151

private theorem mvpoly_lin_indep_eq_lem {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (aux_sym_9422 : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (aux_sym_9422 u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let aux_sym_5718 := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (aux_sym_5718 u : L)
  have hl : LinearIndependent E l := aux_sym_5718.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then aux_sym_5718.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have h_step_36023 : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (aux_sym_5718.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [h_step_36023 α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

private theorem aeval_eq_zero_of_mvpoly_lem_10 {k L σ ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {ρ : ι → MvPolynomial σ k} {x : σ → L} (h : ∀ i, aeval x (ρ i) = 0) {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range ρ)) : aeval x p = 0 := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact RingHom.mem_ker.1 (hle hp)

private theorem aeval_of_mvpoly_lem_41 {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (u : n → B) (z : m → A) (P : MvPolynomial (n ⊕ m) R) :
    aeval u (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim u fun s => algebraMap A B (z s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem mvpoly_sum_lem_13 {A L n : Type} [CommRing A] [CommRing L] [Algebra A L] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n A) (i : n) (u v : n → L) :
    ∑ l, aeval u (pderiv l (p * X i)) * v l = aeval u p * v i + u i * ∑ l, aeval u (pderiv l p) * v l := by
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

private theorem ring_hom_eval_eq_zero_of_mvpoly_lem (S : AuxNs1802) {L K₀ M : Type} [Field L] [Algebra S.E L] [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] [Field M] [Algebra S.E M]
    (i : L →ₐ[S.E] M) (i' : K₀ →ₐ[S.E] M) {o₁ : Fin (S.r + 1)} {W : S.G.AuxStruct13 K₀} {w : Fin (S.r + 1) → K₀}
    (hW : W.AuxNs346 w) (hwo : w o₁ = 1) (G : MvPolynomial (Fin (S.r + 1)) L)
    (hG : ∀ (P : S.G.AuxStruct13 S.E) (z : Fin (S.r + 1) → S.E), P.AuxNs346 z → z o₁ = 1 →
      eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z s)) G = 0) :
    eval₂ (i : L →+* M) (fun s => i' (w s)) G = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨h, l, aux_sym_9422, hl, aux_sym_4200⟩ := mvpoly_lin_indep_eq_lem (E := S.E) G
  rw [aux_sym_4200 M (i : L →+* M) (fun a => i.commutes a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hQ : ∀ (P : S.G.AuxStruct13 S.E) (z : Fin (S.r + 1) → S.E), P.AuxNs346 z → z o₁ = 1 → aeval z (aux_sym_9422 u) = 0 := by
    intro P z hP hz
    have h1 := aux_sym_4200 L (RingHom.id L) (fun _ => rfl) (fun s => algebraMap S.E L (z s))
    rw [hG P z hP hz] at h1
    have h2 : ∑ u, aeval z (aux_sym_9422 u) • l u = 0 := by
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Algebra.ofId S.E L) z (aux_sym_9422 u)
      simp only [Algebra.ofId_apply] at hz
      rw [Algebra.smul_def, hz, RingHom.id_apply, mul_comm]
    exact (Fintype.linearIndependent_iff.1 hl) _ h2 u
  obtain ⟨q, hq, h_step_12378⟩ := mvpoly_aeval_eq_lem_117 (aux_sym_9422 u) o₁ _ le_rfl
  have aux_sym_6589 : ∀ p ∈ (Set.univ : Set (S.G.AuxStruct13 S.E)), aeval p.1.rep (X o₁ * q) = 0 := by
    intro p _
    by_cases h0 : p.1.rep o₁ = 0
    · simp [h0]
    · have hz : p.AuxNs346 ((p.1.rep o₁)⁻¹ • p.1.rep) := (AuxStruct13.aux_lem_21389 p).smul (inv_ne_zero h0)
      have h_step_49849 : ((p.1.rep o₁)⁻¹ • p.1.rep) o₁ = 1 := by simp [h0]
      have h1 := hQ p _ hz h_step_49849
      rw [← h_step_12378 S.E _ h_step_49849] at h1
      have h2 : p.1.rep = p.1.rep o₁ • ((p.1.rep o₁)⁻¹ • p.1.rep) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [map_mul, h2, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, h1, mul_zero, mul_zero]
  have h_step_30850 : aeval W.1.rep (X o₁ * q) = 0 :=
    (AuxNs1802.aux_iff_lem_537 S W W).2 (fun _ _ _ h => h) _ _ ((isHomogeneous_X _ _).mul hq)
      fun p _ => aux_sym_6589 p (Set.mem_univ p)
  obtain ⟨a, ha, hwa⟩ := (AuxStruct13.aux_lem_21389 W).aux_lem_11091 hW
  have hw0 : aeval w (X o₁ * q) = 0 := by
    rw [hwa, AuxNs6160.aeval_eq_of_mvpoly_lem_114 ((isHomogeneous_X _ _).mul hq), h_step_30850, mul_zero]
  rw [map_mul, aeval_X, hwo, one_mul, h_step_12378 K₀ w hwo] at hw0
  rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 i' w, hw0, map_zero, mul_zero]

theorem aeval_sum_eq_zero_of_derivation_lem (S : AuxNs1802) (hC : AuxNs2887) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.intermediateFieldMvpolyAevalDef o ζ) {ι : Type}
    {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k} (h_step_45035 : S.mvpolyIdealAevalDef_7 ρ₁) {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅)
    (c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hc : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0)
    {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : AuxNs332 ρ₁ x y) (hxb : x b = 1) (hyb : y b = 0) :
    ∑ l, aeval x (c l) * y l = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_step_55826 : ∀ i, aeval x (S.ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (h_step_45035 (S.ρ i) e he).1 (fun P => (AuxStruct13.aux_lem_21389 P).aeval_lem_2 S.homogeneous i) b
    have := aeval_eq_zero_of_mvpoly_lem_10 (fun j => (hxy.2 j).1) hN
    rwa [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul] at this
  have hx : S.ω.auxDef_5983 b x := ⟨hb, hxb, h_step_55826⟩
  obtain ⟨aux_sym_1780, hxP⟩ : ∃ P : S.G.AuxStruct13 L, P.AuxNs346 x :=
    AuxStruct13.aux_sym_4080 S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  have h_step_30632 : ζ b ≠ 0 := by
    intro h_step_30632
    have h0 := hgen.2.2 L aux_sym_1780 (X b) 1 (isHomogeneous_X _ b) (by simp [h_step_30632])
    obtain ⟨u, -, hxu⟩ := (AuxStruct13.aux_lem_21389 aux_sym_1780).aux_lem_11091 hxP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact one_ne_zero this
  obtain ⟨K₀, _, _, _, _, Z, -, aux_sym_5944⟩ := AuxNs1802.aux_eq_lem_16292 hC S hgen
  obtain ⟨o₁, e, he, h_step_19109⟩ : ∃ o₁ e, S.ω.auxDef_5983 o₁ e ∧ (0 : S.G.AuxStruct13 S.E).AuxNs346 e :=
    AuxStruct13.aux_exists_lem_557 S.homogeneous _
  have h_step_1054 : Z.AuxNs3351 S.E (0 : S.G.AuxStruct13 S.E) := by
    have : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 Z := by rw [aux_sym_5944]; trivial
    exact this
  have h_step_3807 : Z.1.rep o₁ ≠ 0 := h_step_1054.aux_sym_356 (AuxStruct13.aux_lem_21389 Z) h_step_19109 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_step_21501⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_step_10824 : Z.AuxNs346 w := h_step_21501 ▸ (AuxStruct13.aux_lem_21389 Z).smul (inv_ne_zero h_step_3807)
  have hwo : w o₁ = 1 := by simp [h_step_21501, h_step_3807]
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_10824 h_step_19109 hwo he.2.1).1 h_step_1054
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) aux_sym_1780).AuxNs346 fun m => i₁ (x m) :=
    S.G.aux_lem_17408 S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).AuxNs346 fun m => i₀ (w m) :=
    S.G.aux_lem_17408 S.homogeneous _ h_step_10824
  generalize h_step_47152 : S.G.map S.homogeneous (i₁.restrictScalars S.k) aux_sym_1780 = aux_sym_2118 at hX
  generalize h_step_33335 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = aux_sym_852 at hW
  have h_step_21911 : S.aux_sym_2671 (aux_sym_2118 - aux_sym_852) = Set.univ := by
    obtain ⟨ex, hex⟩ := AuxNs4688.aux_exists_lem_169 S aux_sym_1780
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.AuxNs3351 S.E (ex - p) := by
      have : ex - p ∈ S.aux_sym_2671 Z := by rw [aux_sym_5944]; trivial
      exact this
    have := AuxNs3590.AuxNs4382.of_alg_hom_lem_202 S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [h_step_47152, h_step_33335, sub_sub_cancel] at this
    exact this
  let h_step_55051 := AlgebraicClosure K
  let h_step_28677 : S.E →ₐ[S.k] h_step_55051 := IsAlgClosed.lift
  letI : Algebra S.E h_step_55051 := h_step_28677.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E h_step_55051 := IsScalarTower.of_algebraMap_eq fun c => (h_step_28677.commutes c).symm
  have h_step_46076 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K h_step_55051 (ζ m)) q = algebraMap K h_step_55051 (aeval ζ q) := fun q =>
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.k K h_step_55051) ζ q
  have h_step_44885 : S.ω.auxDef_5983 o fun m => algebraMap K h_step_55051 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K h_step_55051 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [h_step_46076, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, h_step_36164⟩ : ∃ P : S.G.AuxStruct13 h_step_55051, P.AuxNs346 fun m => algebraMap K h_step_55051 (ζ m) :=
    AuxStruct13.aux_sym_4080 S.homogeneous h_step_44885.2.2 ⟨o, h_step_44885.1, by simp [hgen.1.2.1]⟩
  have h_step_10749 : (aux_sym_2118 - aux_sym_852).AuxNs3351 S.E Z₁ := AuxNs4688.aux_lem_4060 S h_step_21911 h_step_55051 Z₁
  have h_step_21084 : (aux_sym_2118 - aux_sym_852).1.rep o ≠ 0 :=
    h_step_10749.aux_sym_356 (AuxStruct13.aux_lem_21389 _) h_step_36164 (by simp [hgen.1.2.1])
  obtain ⟨v, h_step_46596⟩ : ∃ v, v = ((aux_sym_2118 - aux_sym_852).1.rep o)⁻¹ • (aux_sym_2118 - aux_sym_852).1.rep := ⟨_, rfl⟩
  have h_step_4577 : (aux_sym_2118 - aux_sym_852).AuxNs346 v := h_step_46596 ▸ (AuxStruct13.aux_lem_21389 _).smul (inv_ne_zero h_step_21084)
  have hvo : v o = 1 := by simp [h_step_46596, h_step_21084]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_4577 h_step_36164 hvo h_step_44885.2.1).1 h_step_10749 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, h_step_46076] at h
    exact (map_eq_zero_iff _ (algebraMap K h_step_55051).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval v q = 0 := by
    intro q hq
    obtain ⟨q', hq', aux_sym_398⟩ := mvpoly_aeval_eq_lem_117 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [aux_sym_398 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (aux_sym_2118 - aux_sym_852) q' _ hq' h0
    rw [← aux_sym_398 M v hvo, h_step_46596, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := alg_hom_eq_of_intermediate_field_mvpoly_lem ζ hgen.2.1 v h1 h2
  have hvb : v b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_step_30632
  have hvc : ∀ m, v m / v b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have h_step_43243 : (0 : S.G.AuxStruct13 L).AuxNs346 fun m => algebraMap S.E L (e m) := by
    have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) h_step_19109
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L aux_sym_1780 (0 : S.G.AuxStruct13 L) x _ hxP h_step_43243
  have hu : aux_sym_1780.AuxNs346 fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L aux_sym_1780 (0 : S.G.AuxStruct13 L) x _ hxP h_step_43243 j l₀ hjl
    have h' : (aux_sym_1780 - 0).AuxNs346 _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨u₀, h_step_22970, h_step_54074⟩ := hxP.aux_lem_11091 hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (y t) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  have h_step_55675 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, aeval_eq_of_mvpoly_ring_hom_lem_11 φ hφ, h_step_55675]
  have aux_sym_5952 : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (J m) = ∑ t, φ (C (y t)) *
          aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (pderiv (Sum.inl t) (S.G.law j m)) := by
    intro A _ _ φ hφ m
    simp only [J, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [aeval_eq_of_mvpoly_ring_hom_lem_11 φ hφ, h_step_55675]
  let N := Finset.univ.sup fun l => (c l).totalDegree
  choose ch hch using fun l => mvpoly_aeval_eq_lem_117 (c l) b N
    (Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l))
  let Q : MvPolynomial (Fin (S.r + 1)) L := ∑ l, aeval Λ (ch l) * (J l * Λ b - Λ l * J b)
  let h_step_36736 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_step_48308 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_step_37776 : ∀ c : S.k, h_step_36736 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_step_36736, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_step_18507 : ∀ c : S.k, h_step_48308 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_step_48308]
  have aux_sym_9614 : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_step_36736 P = 0 → h_step_48308 P = 0 := fun P hP =>
    ring_hom_alg_hom_eq_zero_of_mvpoly_lem i₁ i₀ hi w e hwe P hP
  have h_step_16731 : (Sum.elim (fun t => h_step_48308 (C (x t))) fun s => h_step_48308 (X s)) =
      Sum.elim x fun m => algebraMap S.E L (e m) := by
    funext s
    cases s <;> simp [h_step_48308]
  have h_step_18886 : ∀ m, h_step_48308 (Λ m) = u₀ * x m := by
    intro m
    rw [hΛ L h_step_48308 h_step_18507, h_step_16731]
    have := congrFun h_step_54074 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcb : h_step_48308 (Λ b) = u₀ := by rw [h_step_18886, hx.2.1, mul_one]
  have h_step_33016 : ∀ m, h_step_36736 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_step_36736 h_step_37776]
    have h_step_44318 : (Sum.elim (fun t => h_step_36736 (C (x t))) fun s => h_step_36736 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_step_36736]
    rw [h_step_44318]
  have hMb : h_step_36736 (Λ b) ≠ 0 := fun h0 => h_step_22970 (hcb ▸ aux_sym_9614 _ h0)
  have h_step_50658 : h_step_36736 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := aux_sym_9614 _ h0
    rw [hΛ L h_step_48308 h_step_18507, h_step_16731] at this
    exact this
  have h_step_711 : (aux_sym_2118 - aux_sym_852).AuxNs346 fun m => h_step_36736 (Λ m) := by
    have h := S.G.sound M aux_sym_2118 aux_sym_852 _ _ hX hW j l₀ (by rw [← h_step_33016]; exact h_step_50658)
    have e' : (fun m => h_step_36736 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_step_33016
    rw [e']
    exact h
  obtain ⟨u₁, hu₁, h_step_14318⟩ := h_step_4577.aux_lem_11091 h_step_711
  have h_step_3475 : ∀ m, h_step_36736 (Λ m) / h_step_36736 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hvc, congrFun h_step_14318 m, congrFun h_step_14318 b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hu₁]
  set U : Fin (S.r + 1) → M := fun m => κ (ζ m / ζ b) with h_step_6651
  have h_step_35108 : U b = 1 := by
    show κ (ζ b / ζ b) = 1
    rw [div_self h_step_30632, map_one]
  have h_step_12636 : ∀ m, h_step_36736 (Λ m) = h_step_36736 (Λ b) * U m := fun m => by
    rw [show U m = κ (ζ m / ζ b) from rfl, ← h_step_3475 m, mul_div_cancel₀ _ hMb]
  set aux_sym_9424 : Fin (S.r + 1) → M := fun m => h_step_36736 (J m) - U m * h_step_36736 (J b) with h_step_1162
  have h_step_44453 : aux_sym_9424 b = 0 := by simp [h_step_1162, h_step_35108]
  have hξ : IntermediateField.adjoin S.k (Set.range fun m => ζ m / ζ b) = ⊤ := by
    apply top_le_iff.1
    rw [← hgen.2.1]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have e1 : ζ m = (ζ m / ζ b) / (ζ o / ζ b) := by rw [hgen.1.2.1]; field_simp
    rw [e1]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have hY : ∀ f : MvPolynomial (Fin (S.r + 1)) S.k, aeval (fun m => ζ m / ζ b) f = 0 →
      ∑ l, aeval U (pderiv l f) * aux_sym_9424 l = 0 := by
    intro f hf
    obtain ⟨aux_sym_10434, hfh, hfe⟩ := mvpoly_aeval_eq_lem_117 f b f.totalDegree le_rfl
    have h_step_17646 : ζ = ζ b • fun m => ζ m / ζ b := funext fun m => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ h_step_30632]
    have h_step_54239 : aeval ζ aux_sym_10434 = 0 := by
      rw [h_step_17646, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hfh, hfe K (fun m => ζ m / ζ b) (div_self h_step_30632), hf,
        mul_zero]
    have h_step_16763 : ∀ (F : Type) [Field F] [Algebra S.k F] (P : S.G.AuxStruct13 F) (z : Fin (S.r + 1) → F), P.AuxNs346 z →
        aeval z aux_sym_10434 = 0 := by
      intro F _ _ P z hz
      have h0 := hgen.2.2 F P aux_sym_10434 _ hfh h_step_54239
      obtain ⟨a, -, hza⟩ := (AuxStruct13.aux_lem_21389 P).aux_lem_11091 hz
      rw [hza, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hfh, h0, mul_zero]
    have hcc : constantCoeff aux_sym_10434 = 0 := by
      have h0 : aeval ((0 : K) • ζ) aux_sym_10434 = 0 := by
        rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 hfh, h_step_54239, mul_zero]
      rw [zero_smul, aeval_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap S.k K).injective).1 h0
    have aux_sym_706 : ∀ (F : Type) [Field F] [Algebra S.k F], aeval (0 : Fin (S.r + 1) → F) aux_sym_10434 = 0 := fun F _ _ => by
      rw [aeval_zero, hcc, map_zero]
    let G : MvPolynomial (Fin (S.r + 1)) L := ∑ m, aeval Λ (pderiv m aux_sym_10434) * J m
    have h_step_26976 : ∀ (P' : S.G.AuxStruct13 S.E) (z' : Fin (S.r + 1) → S.E), P'.AuxNs346 z' → z' o₁ = 1 →
        eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z' s)) G = 0 := by
      intro P' z' hP' _
      let h_step_10257 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (z' s)
      have h_step_47166 : ∀ c : S.k, h_step_10257 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_step_10257]
      have h_step_45166 : (Sum.elim (fun t => h_step_10257 (C (x t))) fun s => h_step_10257 (X s)) =
          Sum.elim x fun s => algebraMap S.E L (z' s) := by
        funext s
        cases s <;> simp [h_step_10257]
      let h_step_41009 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun m =>
        aeval (Sum.elim X fun s => C (z' s)) (S.G.law j m)
      have h_step_9177 : ∀ (P : S.G.AuxStruct13 S.E) (z : Fin (S.r + 1) → S.E), P.AuxNs346 z → z b = 1 → aeval z (aeval h_step_41009 aux_sym_10434) = 0 := by
        intro P z hP _
        have hc' := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 ((aeval z).restrictScalars S.k) h_step_41009 aux_sym_10434
        simp only [AlgHom.restrictScalars_apply] at hc'
        rw [← hc']
        have h_step_15700 : ∀ m, aeval z (h_step_41009 m) = aeval (Sum.elim z z') (S.G.law j m) := fun m => by
          simp only [h_step_41009, aeval_of_mvpoly_lem_41 z z', Algebra.algebraMap_self_apply]
        simp only [h_step_15700]
        by_cases aux_sym_8036 : ∃ m, aeval (Sum.elim z z') (S.G.law j m) ≠ 0
        · obtain ⟨m, hm⟩ := aux_sym_8036
          exact h_step_16763 S.E (P - P') _ (S.G.sound S.E P P' z z' hP hP' j m hm)
        · push_neg at aux_sym_8036
          rw [show (fun m => aeval (Sum.elim z z') (S.G.law j m)) = 0 from funext aux_sym_8036]
          exact aux_sym_706 S.E
      have hD := mvpoly_aeval_eq_zero_lem_2 S h_step_45035 hxy hxb hyb _ h_step_9177
      rw [mvpoly_aeval_lem_17 aux_sym_10434 h_step_41009 x y] at hD
      refine Eq.trans ?_ hD
      show h_step_10257 G = _
      simp only [G, map_sum, map_mul, aeval_eq_of_mvpoly_ring_hom_lem_11 h_step_10257 h_step_47166, hΛ L h_step_10257 h_step_47166, aux_sym_5952 L h_step_10257 h_step_47166, h_step_45166]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · simp only [h_step_41009, aeval_of_mvpoly_lem_41]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [h_step_41009, mvpoly_aeval_lem_39, aeval_of_mvpoly_lem_41]
        rw [mul_comm]
        simp [h_step_10257]
    have h_step_6722 : h_step_36736 G = 0 := ring_hom_eval_eq_zero_of_mvpoly_lem S i₁ i₀ h_step_10824 hwo G h_step_26976
    simp only [G, map_sum, map_mul, aeval_eq_of_mvpoly_ring_hom_lem_11 h_step_36736 h_step_37776] at h_step_6722
    have hpd : ∀ m, aeval (fun i => h_step_36736 (Λ i)) (pderiv m aux_sym_10434) =
        h_step_36736 (Λ b) ^ (f.totalDegree - 1) * aeval U (pderiv m aux_sym_10434) := fun m => by
      rw [show (fun i => h_step_36736 (Λ i)) = h_step_36736 (Λ b) • U from funext fun i => by rw [h_step_12636]; rfl,
        AuxNs6160.aeval_eq_of_mvpoly_lem_114 (hfh.pderiv (i := m))]
    simp only [hpd, mul_assoc] at h_step_6722
    rw [← Finset.mul_sum] at h_step_6722
    have hG' : ∑ m, aeval U (pderiv m aux_sym_10434) * h_step_36736 (J m) = 0 :=
      (mul_eq_zero.1 h_step_6722).resolve_left (pow_ne_zero _ hMb)
    have hfU : aeval U f = 0 := by
      rw [h_step_6651, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 κ (fun m => ζ m / ζ b) f, hf, map_zero]
    have h_step_50981 : ∑ m, U m * aeval U (pderiv m aux_sym_10434) = 0 := by
      have := congrArg (aeval U) hfh.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul] at this
      rw [this, hfe M U h_step_35108, hfU, smul_zero]
    rw [mvpoly_aeval_eq_lem_14 f aux_sym_10434 b (fun A _ _ z hz => (hfe A z hz).symm) U aux_sym_9424 h_step_35108 h_step_44453]
    simp only [h_step_1162, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    have aux_sym_7858 : ∑ m, aeval U (pderiv m aux_sym_10434) * (U m * h_step_36736 (J b)) = h_step_36736 (J b) * ∑ m, U m * aeval U (pderiv m aux_sym_10434) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [aux_sym_7858, h_step_50981, mul_zero, sub_zero]
  have h_step_10494 : h_step_36736 Q = 0 := by
    have h_step_36576 := aeval_sum_eq_zero_of_intermediate_field_lem hξ κ c hc aux_sym_9424 hY
    simp only [Q, map_sum, map_mul, map_sub, aeval_eq_of_mvpoly_ring_hom_lem_11 h_step_36736 h_step_37776]
    have e1 : ∀ l, aeval (fun m => h_step_36736 (Λ m)) (ch l) = h_step_36736 (Λ b) ^ N * aeval U (c l) := fun l => by
      rw [show (fun m => h_step_36736 (Λ m)) = h_step_36736 (Λ b) • U from funext fun m => by rw [h_step_12636]; rfl,
        AuxNs6160.aeval_eq_of_mvpoly_lem_114 (hch l).1, (hch l).2 M U h_step_35108]
    simp only [e1]
    rw [show (∑ l, h_step_36736 (Λ b) ^ N * aeval U (c l) * (h_step_36736 (J l) * h_step_36736 (Λ b) - h_step_36736 (Λ l) * h_step_36736 (J b))) =
        h_step_36736 (Λ b) ^ (N + 1) * ∑ l, aeval U (c l) * aux_sym_9424 l by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_12636 l]
      simp only [h_step_1162]
      ring, h_step_36576, mul_zero]
  have aux_sym_2099 : ∀ m, h_step_48308 (J m) - x m * h_step_48308 (J b) = u₀ * y m := by
    intro m
    let A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
      aeval (Sum.elim X fun s => C (e s)) (S.G.law j l)
    have aux_sym_6589 : ∀ (P : S.G.AuxStruct13 S.E) (z : Fin (S.r + 1) → S.E), P.AuxNs346 z → z b = 1 →
        aeval z (A m * X b - A b * X m) = 0 := by
      intro P z hP _
      have h_step_15700 : ∀ l, aeval z (A l) = aeval (Sum.elim z e) (S.G.law j l) := fun l => by
        simp only [A, aeval_of_mvpoly_lem_41 z e, Algebra.algebraMap_self_apply]
      simp only [map_sub, map_mul, aeval_X, h_step_15700]
      by_cases aux_sym_8036 : ∃ l, aeval (Sum.elim z e) (S.G.law j l) ≠ 0
      · obtain ⟨l, hl⟩ := aux_sym_8036
        have h := S.G.sound S.E P (0 : S.G.AuxStruct13 S.E) z e hP h_step_19109 j l hl
        have h' : (P - 0).AuxNs346 _ := h
        rw [sub_zero] at h'
        obtain ⟨a, -, hza⟩ := hP.aux_lem_11091 h'
        have h_step_9658 := congrFun hza m
        have hzb := congrFun hza b
        simp only [Pi.smul_apply, smul_eq_mul] at h_step_9658 hzb
        rw [h_step_9658, hzb]
        ring
      · push_neg at aux_sym_8036
        rw [aux_sym_8036 m, aux_sym_8036 b]
        ring
    have hD := mvpoly_aeval_eq_zero_lem_2 S h_step_45035 hxy hxb hyb _ aux_sym_6589
    have hDA : ∀ l, ∑ t, aeval x (pderiv t (A l)) * y t = h_step_48308 (J l) := by
      intro l
      rw [aux_sym_5952 L h_step_48308 h_step_18507, h_step_16731]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [A, mvpoly_aeval_lem_39, aeval_of_mvpoly_lem_41]
      rw [mul_comm]
      simp [h_step_48308]
    have hAx : ∀ l, aeval x (A l) = u₀ * x l := fun l => by
      have hl := congrFun h_step_54074 l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      simp only [A, aeval_of_mvpoly_lem_41]
      exact hl
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, mvpoly_sum_lem_13, hDA, hAx, hxb, hyb] at hD
    linear_combination hD
  have h_step_52295 := aux_sym_9614 Q h_step_10494
  simp only [Q, map_sum, map_mul, map_sub, aeval_eq_of_mvpoly_ring_hom_lem_11 h_step_48308 h_step_18507, h_step_18886] at h_step_52295
  have e2 : ∀ l, aeval (fun t => u₀ * x t) (ch l) = u₀ ^ N * aeval x (c l) := fun l => by
    rw [show (fun t => u₀ * x t) = u₀ • x from rfl, AuxNs6160.aeval_eq_of_mvpoly_lem_114 (hch l).1,
      (hch l).2 L x hxb]
  simp only [e2, hxb, mul_one] at h_step_52295
  rw [show (∑ l, u₀ ^ N * aeval x (c l) * (h_step_48308 (J l) * u₀ - u₀ * x l * h_step_48308 (J b))) =
      u₀ ^ (N + 2) * ∑ l, aeval x (c l) * y l by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := aux_sym_2099 l
    linear_combination (u₀ ^ (N + 1) * aeval x (c l)) * this] at h_step_52295
  exact (mul_eq_zero.1 h_step_52295).resolve_left (pow_ne_zero _ h_step_22970)

end AuxNs3019.AuxNs3294.AuxNs6821
