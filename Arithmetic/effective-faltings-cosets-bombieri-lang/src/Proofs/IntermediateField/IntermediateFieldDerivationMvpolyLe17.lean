module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.MvPolynomial.MvpolyPolyMatrix117

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs5811
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem aux_le_lem_8078 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 * b ≤ (b + 2) ^ 2 := by nlinarith
  exact (h2.trans h1).trans (hG.2 b)

theorem aux_lem_27607 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (Function.id_le_iterate_of_id_le (fun x => aux_sym_5016 hG x) k b'))

theorem aux_lem_7501 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, AuxNs3435.aux_sym_6714 h hb, hz⟩

theorem aux_sym_10705 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_lem_7501 h hx

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using AuxNs3435.mvpoly_lem_66 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem aeval_eq_of_ring_hom_lem_3 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (t : σ → A)
    (Q : MvPolynomial σ ℤ) : aeval (fun i => φ (t i)) Q = φ (aeval t Q) :=
  (comp_aeval_apply t φ.toIntAlgHom Q).symm

theorem aux_lem_27106 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H
      = aeval (fun o : Option τ => φ (o.elim x y)) H := by
        refine congrArg (fun t => aeval t H) (funext fun o => ?_); cases o <;> rfl
    _ = 0 := by rw [aeval_eq_of_ring_hom_lem_3, hz, map_zero]

theorem aeval_eq_lem_158 {K F σ : Type} [Field K] [Field F] (z : AuxStruct13 K F) (t : σ → K) (ht : ∀ i, t i ∈ z.A)
    (Q : MvPolynomial σ ℤ) : aeval t Q ∈ z.A ∧ z.val (aeval t Q) = aeval (fun i => z.val (t i)) Q := by
  let t' : σ → z.A := fun i => ⟨t i, ht i⟩
  have h1 : z.A.subtype (aeval t' Q) = aeval t Q := (aeval_eq_of_ring_hom_lem_3 z.A.subtype t' Q).symm
  have aux_sym_1515 : ∀ a : z.A, z.val a = z.φ a := fun a => by
    simp [AuxStruct13.val, a.2]
  refine ⟨h1 ▸ (aeval t' Q).2, ?_⟩
  rw [← h1, show z.A.subtype (aeval t' Q) = ((aeval t' Q : z.A) : K) from rfl, aux_sym_1515, ← aeval_eq_of_ring_hom_lem_3]
  exact congrArg (fun t => aeval t Q) (funext fun i => (aux_sym_1515 (t' i)).symm)

theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  simpa using (aeval_eq_lem_158 z (fun i : Empty => i.elim) (fun i => i.elim) 0).2

theorem option_eq_lem_23 {σ S : Type} (s : σ → S) (y : S) :
    (fun o : Option σ => o.elim y s) ∘ (Sum.elim some fun _ : Unit => none) = Sum.elim s fun _ => y := by
  funext j
  rcases j with k | ⟨⟩ <;> rfl

theorem aeval_eval_of_mvpoly_lem_17 {σ S : Type} [CommRing S] (s : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ R).map (aeval s).toRingHom).eval x = aeval (fun o => o.elim x s) R := by
  rw [Polynomial.eval_map]
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp_all [Polynomial.eval₂_add]
  | mul_X p n hp => cases n <;> simp_all [optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem mvpoly_poly_eq_of_option_lem {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n <;> simp [hp, Derivation.leibniz, pderiv_X, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul] <;> ring

theorem mvpoly_aeval_lem_12 {σ μ F : Type} [Field F] (a : σ → F) (i l : μ) (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    pderiv l (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim (fun k => C (a k)) fun _ => X i) (pderiv (.inr ()) Q) * pderiv l (X i : MvPolynomial μ F) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p n hp =>
    rcases n with k | ⟨⟩
    · simp [hp, Derivation.leibniz, pderiv_X]
      ring
    · simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> ring

theorem mvpoly_aeval_lem_43 {σ μ F : Type} [Field F] (a : σ → F) (i : μ) (x : μ → F)
    (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    aeval x (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim a fun _ => x i) Q := by
  refine ((aeval_eq_of_ring_hom_lem_3 (aeval x : MvPolynomial μ F →ₐ[F] F).toRingHom
    (Sum.elim (fun k => C (a k)) fun _ => X i) Q).symm.trans ?_)
  refine congrArg (fun t => aeval t Q) (funext fun j => ?_)
  rcases j with k | ⟨⟩ <;> simp

end aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs5811

namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.AuxNs1934.AuxNs228
  aux_sym_5167.V.AuxNs1934.AuxNs47 aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs5811
open Fintype (card)

theorem aux_lem_13890 : AuxNs1273 := by
  intro dual ext lift G G' hGG' aux_sym_8186 root X g μ F _ _ _ x f hX hf aux_sym_5102 hμ
  classical
  have hG := hGG'.1
  obtain ⟨-, h_step_50180, -, -, h_step_20468, -, -, -, h_step_51424, -⟩ := aux_sym_8186
  obtain ⟨hind, -, htop, hcard, hcs, hws, hTs⟩ := hX
  obtain ⟨h_step_54585, h_step_3140, h_step_8167⟩ := X.mem
  let z₀ : AuxStruct13 X.K F := ⟨X.z.A, (Rat.castHom F).comp X.z.φ⟩
  have hz₀ : ∀ y, z₀.val y = (X.z.val y : F) := by
    intro y
    by_cases hy : y ∈ X.z.A
    · simp [AuxStruct13.val, hy, z₀]
    · simp [AuxStruct13.val, hy, z₀]
  have h_step_38448 : Subfield.closure (z₀.A : Set X.K) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have ha : a ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
    have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ Subfield.closure (X.z.A : Set X.K) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
      · rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · exact Subfield.subset_closure (h_step_54585 k)
      · exact Subfield.subset_closure (h_step_3140 k)
    exact hle ha
  let ρ : μ → MvPolynomial (X.ι ⊕ μ) ℤ := fun l => rename (Sum.map id fun _ => l) (f l)
  have h_step_19430 : ∀ l, subst (z₀.val ∘ X.w) (ρ l) =
      aeval (Sum.elim (fun k => C (z₀.val (X.w k))) fun _ => MvPolynomial.X l) (f l) := by
    intro l
    simp only [subst, ρ, aeval_rename]
    refine congrArg (fun t => aeval t (f l)) (funext fun j => ?_)
    rcases j with k | ⟨⟩ <;> rfl
  have het : mvpolyFinsetAevalDef_14 (∅ : Finset μ) (fun i => subst (z₀.val ∘ X.w) (ρ i)) x := by
    refine ⟨fun i _ => ?_, fun v _ aux_sym_6589 => ?_⟩
    · beta_reduce
      rw [h_step_19430, mvpoly_aeval_lem_43]
      simpa only [hz₀] using (aux_sym_5102 i).1
    · funext i
      have h := aux_sym_6589 i (Finset.notMem_empty i)
      simp only [h_step_19430, mvpoly_aeval_lem_12, map_mul, pderiv_X] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)] at h
      simp only [Pi.single_eq_same, map_one, mul_one, mvpoly_aeval_lem_43, hz₀] at h
      exact (mul_eq_zero.1 h).resolve_right (aux_sym_5102 i).2
  obtain ⟨K₁, _, _, x', z, hloc, h_step_1522, hx', hrel, -, hadj⟩ :=
    lift X.K F X.ι μ z₀ X.w ∅ ρ x h_step_3140 h_step_38448 het
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap X.K K₁).injective
  have h_step_15807 : ∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = (X.z.val y : F) :=
    fun y hy => ⟨(h_step_1522 y hy).1, (h_step_1522 y hy).2.trans (hz₀ y)⟩
  have h_step_49645 : ∀ l, aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => x' l) (f l) = 0 := by
    intro l
    have h := hrel l (Finset.notMem_empty l)
    simp only [ρ, aeval_rename] at h
    exact (congrArg (fun t => aeval t (f l)) (funext fun j => by rcases j with k | ⟨⟩ <;> rfl)).trans h
  let W : μ → Polynomial (MvPolynomial X.ι ℤ) := fun l =>
    optionEquivLeft ℤ X.ι (rename (Sum.elim some fun _ => none) (f l))
  have hW : ∀ l, AuxNs4315 g (W l) := fun l =>
    AuxNs3435.of_mvpoly_option_lem_19 (AuxNs3435.aux_sym_10023 (hf l) _)
  have he : Function.Injective (Sum.elim some fun _ => none : X.ι ⊕ Unit → Option X.ι) := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;> simp_all
  have hpd : ∀ Q : MvPolynomial (X.ι ⊕ Unit) ℤ, pderiv none (rename (Sum.elim some fun _ => none) Q) =
      rename (Sum.elim some fun _ => none) (pderiv (.inr ()) Q) := fun Q => pderiv_rename he (Sum.inr ()) Q
  let P : μ → Polynomial K₁ := fun l => (W l).map (aeval fun k => algebraMap X.K K₁ (X.w k)).toRingHom
  have h_step_46800 : ∀ l y, (P l).eval y = aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (f l) := by
    intro l y
    rw [aeval_eval_of_mvpoly_lem_17, aeval_rename, option_eq_lem_23]
  have h_step_12411 : ∀ l y, (P l).derivative.eval y =
      aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (pderiv (.inr ()) (f l)) := by
    intro l y
    rw [Polynomial.derivative_map, ← mvpoly_poly_eq_of_option_lem, hpd, aeval_eval_of_mvpoly_lem_17, aeval_rename,
      option_eq_lem_23]
  have h_step_26627 : ∀ l (j : X.ι ⊕ Unit), Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j ∈ z.A := by
    intro l j
    rcases j with k | ⟨⟩
    exacts [(h_step_15807 _ (h_step_3140 k)).1, (hx' l).1]
  have h_step_22688 : ∀ l, (fun j : X.ι ⊕ Unit => z.val (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j)) =
      Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l := by
    intro l
    funext j
    rcases j with k | ⟨⟩
    exacts [(h_step_15807 _ (h_step_3140 k)).2, (hx' l).2]
  have hP : ∀ l, P l ≠ 0 := by
    intro l h0
    have h1 := h_step_12411 l (x' l)
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at h1
    have h2 := (aeval_eq_lem_158 z _ (h_step_26627 l) (pderiv (.inr ()) (f l))).2
    rw [← h1, aux_sym_290, h_step_22688] at h2
    exact (aux_sym_5102 l).2 h2.symm
  let P₀ : μ → Polynomial X.K := fun l => (W l).map (aeval X.w).toRingHom
  have h_step_28034 : ∀ l, (P₀ l).map (algebraMap X.K K₁) = P l := by
    intro l
    simp only [P₀, P, Polynomial.map_map]
    exact congrArg (fun φ => (W l).map φ) (RingHom.ext fun q => (aeval_eq_of_ring_hom_lem_3 _ X.w q).symm)
  have h_step_46792 : ∀ l, IsAlgebraic X.K (x' l) := by
    intro l
    refine ⟨P₀ l, fun h => hP l ?_, ?_⟩
    · rw [← h_step_28034, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_28034, h_step_46800]
      exact h_step_49645 l
  let E₁ : AuxNs1828 := @AuxNs1828.mk K₁ _ _ (Fin X.m ⊕ Fin X.s) _ (algebraMap X.K K₁ ∘ X.y)
    (hind.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective)
  have h_step_1305 : ∀ k, aux_sym_9536 g E₁.y (algebraMap X.K K₁ (X.w k)) := fun k => aux_lem_27106 _ (hws k)
  have h_step_19443 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have h_step_1462 : ∀ l, aux_sym_9536 (G (G g)) E₁.y (x' l) := by
    intro l
    refine root E₁ (G g) (P l) (x' l) (h_step_19443.trans (aux_sym_5016 hG g)) (hP l)
      (Polynomial.natDegree_map_le.trans ((hW l).1.trans (aux_sym_5016 hG g))) (fun k => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact (h_step_50180 E₁ g X.ι).1 (fun k => algebraMap X.K K₁ (X.w k)) _ h_step_1305
        ⟨(W l).coeff k, 1, (hW l).2 k, aux_sym_413 g, by simp, by simp⟩
    · rw [h_step_46800]
      exact h_step_49645 l
  have h_step_39219 : Algebra.IsAlgebraic X.K K₁ := by
    have h1 := IntermediateField.isAlgebraic_adjoin (K := X.K) (S := Set.range x') (by
      rintro _ ⟨l, rfl⟩
      exact (h_step_46792 l).isIntegral)
    refine ⟨fun a => ?_⟩
    have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_iff.1 (h1.isAlgebraic ⟨a, ha⟩)
  let T₁ : Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.T
  have hb₀ : IsTranscendenceBasis X.κ T₁ := X.basis.algebraMap_comp
  let κ₁ : IntermediateField ℚ K₁ := X.κ.map (algebraMap X.K K₁).toRatAlgHom
  have hκ₁ : ∀ y ∈ X.κ, algebraMap X.K K₁ y ∈ κ₁ := fun y hy => ⟨y, hy, rfl⟩
  let φ : X.κ →+* κ₁ :=
    ((algebraMap X.K K₁).comp (algebraMap X.κ X.K)).codRestrict κ₁ fun y => hκ₁ y y.2
  let : Algebra X.κ κ₁ := φ.toAlgebra
  have : IsScalarTower X.κ κ₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul X.κ κ₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.injective
  have : Algebra.IsIntegral X.κ κ₁ := by
    refine ⟨fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := w.2
    have : φ ⟨y, hy⟩ = w := Subtype.ext hyw
    rw [← this]
    exact isIntegral_algebraMap
  have hb₁ : IsTranscendenceBasis κ₁ T₁ := (Algebra.IsIntegral.isTranscendenceBasis_iff X.κ κ₁).1 hb₀
  obtain ⟨D, h_step_38058, h_step_16601⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have aux_sym_9549 : ∀ a y, D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun y hy => by
        simp [X.vertical a y hy, h_step_38058 a _ (hκ₁ y hy)]) fun b => by
        have := h_step_16601 a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro y
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d y) h0
    simpa [sub_eq_zero] using this
  let 𝒯 : AuxStruct14 X.K K₁ X.s :=
    { κ := X.κ, T := X.T, basis := X.basis, aux_sym_4310 := h_step_39219, D := D,
      vertical := fun a y hy => h_step_38058 a _ (hκ₁ y hy), dual := h_step_16601 }
  have hgen : ∀ e ≥ g, aux_sym_6190 (G' e) (X.z.val ∘ X.y) ∨ auxDef_12161 e (algebraMap X.K K₁ ∘ X.y) z := by
    intro e he
    refine or_iff_not_imp_left.2 fun aux_sym_8036 f₁ hf₁ => ?_
    let ω : (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) → K₁ :=
      Sum.elim (Sum.elim (fun k => algebraMap X.K K₁ (X.c k)) fun k => algebraMap X.K K₁ (X.w k))
        (Sum.elim (fun i => algebraMap X.K K₁ (X.T i)) x')
    let aux_sym_2464 : Fin X.m ⊕ Fin X.s → (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) :=
      Sum.elim (fun k => .inl (.inl (X.j k))) fun i => .inr (.inl i)
    have h_step_49724 : ω ∘ aux_sym_2464 = E₁.y := by
      funext i
      rcases i with k | i <;> rfl
    have h_step_43542 : ∀ i, ω i ∈ z.A := by
      rintro ((k | k) | (i | l))
      exacts [(h_step_15807 _ (h_step_54585 k)).1, (h_step_15807 _ (h_step_3140 k)).1, (h_step_15807 _ (h_step_8167 i)).1, (hx' l).1]
    have hK : ∀ y : X.K, algebraMap X.K K₁ y ∈ gen ω := by
      intro y
      have hy : y ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
      have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ (gen ω).toSubfield.comap (algebraMap X.K K₁) := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
        · change algebraMap X.K K₁ (algebraMap ℚ X.K q) ∈ gen ω
          rw [← RingHom.comp_apply, eq_ratCast]
          exact SubfieldClass.ratCast_mem _ q
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inl k), rfl⟩
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inr k), rfl⟩
      exact hle hy
    have h_step_16639 : gen ω = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have hle : (IntermediateField.adjoin X.K (Set.range x')).toSubfield ≤ (gen ω).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨y, rfl⟩ | ⟨l, rfl⟩)
        · exact hK y
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inr (.inr l), rfl⟩
      have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
      exact hle ha
    have hL : g ≤ G (G e) := he.trans ((aux_sym_5016 hG e).trans (aux_sym_5016 hG _))
    have aux_sym_9871 : E₁.AuxStruct302 (G (G e)) ω := by
      refine ⟨h_step_19443.trans hL, ?_, ?_⟩
      · simp only [Fintype.card_sum]
        have h1 := aux_le_lem_8078 hG e
        have h2 := aux_sym_5016 hG (G e)
        simp only [Fintype.card_sum] at hcard
        omega
      · rintro ((k | k) | (i | l))
        · exact aux_sym_10705 hL (aux_lem_27106 _ (hcs k))
        · exact aux_sym_10705 hL (h_step_1305 k)
        · exact aux_sym_10705 hL (aux_lem_27106 _ (hTs i))
        · exact aux_sym_10705 (hG.1 (hG.1 he)) (h_step_1462 l)
    obtain ⟨a, b, -, hb, aux_sym_989, hab⟩ := h_step_20468 E₁ (G (G e)) _ ω f₁ aux_sym_9871
      (aux_sym_10705 ((aux_sym_5016 hG e).trans (aux_sym_5016 hG _)) hf₁) (by rw [h_step_16639]; exact IntermediateField.mem_top)
    obtain ⟨H, hH, h_step_53716, hspec⟩ := h_step_51424 E₁ (G (G (G e))) _ ω aux_sym_2464 b h_step_49724
      (fun i => aux_sym_10705 (aux_sym_5016 hG _) (aux_sym_9871.2.2 i)) hb aux_sym_989
    have aux_sym_2720 : AuxNs3351 ω fun i => z.val (ω i) := fun Q hQ => by
      rw [← (aeval_eq_lem_158 z ω h_step_43542 Q).2, hQ, aux_sym_290]
    by_cases hbz : z.val (aeval ω b) = 0
    · exfalso
      apply aux_sym_8036
      have h1 := hspec F (fun i => z.val (ω i)) aux_sym_2720 (by rw [← (aeval_eq_lem_158 z ω h_step_43542 b).2]; exact hbz)
      have h2 : (fun i => z.val (ω i)) ∘ aux_sym_2464 = fun i => Rat.castHom F (X.z.val (X.y i)) := by
        funext i
        rcases i with k | i
        · exact (h_step_15807 _ (h_step_54585 _)).2
        · exact (h_step_15807 _ (h_step_8167 i)).2
      rw [h2, aeval_eq_of_ring_hom_lem_3] at h1
      refine aux_lem_7501 ?_ ⟨H, hH, h_step_53716, (map_eq_zero_iff _ (Rat.castHom F).injective).1 h1⟩
      exact (aux_lem_27607 hG (i := 4) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 e)
    · have hinv := hloc _ (aeval_eq_lem_158 z ω h_step_43542 b).1 hbz
      have hf : f₁ = (aeval ω b)⁻¹ * aeval ω a := by
        rw [← hab, ← mul_assoc, inv_mul_cancel₀ aux_sym_989, one_mul]
      rw [hf]
      exact mul_mem hinv (aeval_eq_lem_158 z ω h_step_43542 a).1
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, 𝒯, x', z, ⟨rfl, rfl⟩, aux_sym_9549, fun l => ⟨?_, (hx' l).2⟩,
    h_step_15807, hgen⟩
  exact aux_sym_10705 ((aux_lem_27607 hG (i := 2) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 g))
    (h_step_1462 l)

end aux_sym_5167.V.AuxNs1934.aux_sym_340
