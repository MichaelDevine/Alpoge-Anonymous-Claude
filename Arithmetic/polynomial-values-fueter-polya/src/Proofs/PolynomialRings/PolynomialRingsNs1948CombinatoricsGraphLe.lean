module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart5

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.PolynomialRingsNs1948
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem abelian_heights_le_lem_890 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 * b ≤ (b + 2) ^ 2 := by nlinarith
  exact (h2.trans h1).trans (hG.2 b)

theorem polynomial_rings_le_lem_1630 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (Function.id_le_iterate_of_id_le (fun x => combinatorics_graph_le_lem_1332 hG x) k b'))

theorem abelian_heights_prop_lem_178 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_3028 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem combinatorics_graph_eq_lem_2268 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (t : σ → A)
    (Q : MvPolynomial σ ℤ) : aeval (fun i => φ (t i)) Q = φ (aeval t Q) :=
  (comp_aeval_apply t φ.toIntAlgHom Q).symm

theorem artin_galois_eq_lem_8608 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : AlgOfSize g y x) : AlgOfSize g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H
      = aeval (fun o : Option τ => φ (o.elim x y)) H := by
        refine congrArg (fun t => aeval t H) (funext fun o => ?_); cases o <;> rfl
    _ = 0 := by rw [combinatorics_graph_eq_lem_2268, hz, map_zero]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {K F σ : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (t : σ → K) (ht : ∀ i, t i ∈ z.A)
    (Q : MvPolynomial σ ℤ) : aeval t Q ∈ z.A ∧ z.val (aeval t Q) = aeval (fun i => z.val (t i)) Q := by
  let t' : σ → z.A := fun i => ⟨t i, ht i⟩
  have h1 : z.A.subtype (aeval t' Q) = aeval t Q := (combinatorics_graph_eq_lem_2268 z.A.subtype t' Q).symm
  have zmodDef_48 : ∀ a : z.A, z.val a = z.φ a := fun a => by
    simp [CoreArithmeticNs62.val, a.2]
  refine ⟨h1 ▸ (aeval t' Q).2, ?_⟩
  rw [← h1, show z.A.subtype (aeval t' Q) = ((aeval t' Q : z.A) : K) from rfl, zmodDef_48, ← combinatorics_graph_eq_lem_2268]
  exact congrArg (fun t => aeval t Q) (funext fun i => (zmodDef_48 (t' i)).symm)

theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  simpa using (polynomial_rings_mem_of_mvpoly_poly_lem_264 z (fun i : Empty => i.elim) (fun i => i.elim) 0).2

theorem polynomial_rings_eq_lem_5586 {σ S : Type} (s : σ → S) (y : S) :
    (fun o : Option σ => o.elim y s) ∘ (Sum.elim some fun _ : Unit => none) = Sum.elim s fun _ => y := by
  funext j
  rcases j with k | ⟨⟩ <;> rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1214 {σ S : Type} [CommRing S] (s : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ R).map (aeval s).toRingHom).eval x = aeval (fun o => o.elim x s) R := by
  rw [Polynomial.eval_map]
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp_all [Polynomial.eval₂_add]
  | mul_X p n hp => cases n <;> simp_all [optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem poly_deriv_eq_of_mvpoly_lem_8 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n <;> simp [hp, Derivation.leibniz, pderiv_X, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul] <;> ring

theorem mvpoly_poly_deriv_eq_lem_48 {σ μ F : Type} [Field F] (a : σ → F) (i l : μ) (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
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

theorem mvpoly_poly_eq_lem_1680 {σ μ F : Type} [Field F] (a : σ → F) (i : μ) (x : μ → F)
    (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    aeval x (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim a fun _ => x i) Q := by
  refine ((combinatorics_graph_eq_lem_2268 (aeval x : MvPolynomial μ F →ₐ[F] F).toRingHom
    (Sum.elim (fun k => C (a k)) fun _ => X i) Q).symm.trans ?_)
  refine congrArg (fun t => aeval t Q) (funext fun j => ?_)
  rcases j with k | ⟨⟩ <;> simp

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.PolynomialRingsNs1948

namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs Arithmetic2.V.MatrixLinearNs768.HeightTransfer
  Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.PolynomialRingsNs1948
open Fintype (card)

theorem polynomial_rings_eq_lem_3080 : ArtinGaloisNs494 := by
  intro dual ext lift G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 root X g μ F _ _ _ x f hX hf witt_subspace_prop_of_mvpoly_poly_lem_138 hμ
  classical
  have hG := hGG'.1
  obtain ⟨-, h_step_hyp_56674, -, -, h_step_hyp_23118, -, -, -, h_step_hyp_58122, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350
  obtain ⟨hind, -, htop, hcard, hcs, hws, hTs⟩ := hX
  obtain ⟨h_step_hyp_61688, h_step_hyp_3576, h_mem_hyp_672⟩ := X.mem
  let z₀ : CoreArithmeticNs62 X.K F := ⟨X.z.A, (Rat.castHom F).comp X.z.φ⟩
  have hz₀ : ∀ y, z₀.val y = (X.z.val y : F) := by
    intro y
    by_cases hy : y ∈ X.z.A
    · simp [CoreArithmeticNs62.val, hy, z₀]
    · simp [CoreArithmeticNs62.val, hy, z₀]
  have h_mem_hyp_2968 : Subfield.closure (z₀.A : Set X.K) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have ha : a ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
    have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ Subfield.closure (X.z.A : Set X.K) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
      · rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · exact Subfield.subset_closure (h_step_hyp_61688 k)
      · exact Subfield.subset_closure (h_step_hyp_3576 k)
    exact hle ha
  let ρ : μ → MvPolynomial (X.ι ⊕ μ) ℤ := fun l => rename (Sum.map id fun _ => l) (f l)
  have h_step_hyp_21978 : ∀ l, subst (z₀.val ∘ X.w) (ρ l) =
      aeval (Sum.elim (fun k => C (z₀.val (X.w k))) fun _ => MvPolynomial.X l) (f l) := by
    intro l
    simp only [subst, ρ, aeval_rename]
    refine congrArg (fun t => aeval t (f l)) (funext fun j => ?_)
    rcases j with k | ⟨⟩ <;> rfl
  have het : IsMvpolyPolyPropPred238 (∅ : Finset μ) (fun i => subst (z₀.val ∘ X.w) (ρ i)) x := by
    refine ⟨fun i _ => ?_, fun v _ core_arithmetic_eq_lem_15176 => ?_⟩
    · beta_reduce
      rw [h_step_hyp_21978, mvpoly_poly_eq_lem_1680]
      simpa only [hz₀] using (witt_subspace_prop_of_mvpoly_poly_lem_138 i).1
    · funext i
      have h := core_arithmetic_eq_lem_15176 i (Finset.notMem_empty i)
      simp only [h_step_hyp_21978, mvpoly_poly_deriv_eq_lem_48, map_mul, pderiv_X] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)] at h
      simp only [Pi.single_eq_same, map_one, mul_one, mvpoly_poly_eq_lem_1680, hz₀] at h
      exact (mul_eq_zero.1 h).resolve_right (witt_subspace_prop_of_mvpoly_poly_lem_138 i).2
  obtain ⟨K₁, _, _, x', z, hloc, h_step_hyp_1752, hx', hrel, -, hadj⟩ :=
    lift X.K F X.ι μ z₀ X.w ∅ ρ x h_step_hyp_3576 h_mem_hyp_2968 het
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap X.K K₁).injective
  have h_mem_hyp_1292 : ∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = (X.z.val y : F) :=
    fun y hy => ⟨(h_step_hyp_1752 y hy).1, (h_step_hyp_1752 y hy).2.trans (hz₀ y)⟩
  have h_sum_hyp_324 : ∀ l, aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => x' l) (f l) = 0 := by
    intro l
    have h := hrel l (Finset.notMem_empty l)
    simp only [ρ, aeval_rename] at h
    exact (congrArg (fun t => aeval t (f l)) (funext fun j => by rcases j with k | ⟨⟩ <;> rfl)).trans h
  let W : μ → Polynomial (MvPolynomial X.ι ℤ) := fun l =>
    optionEquivLeft ℤ X.ι (rename (Sum.elim some fun _ => none) (f l))
  have hW : ∀ l, PolynomialRingsNs1488 g (W l) := fun l =>
    CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hf l) _)
  have he : Function.Injective (Sum.elim some fun _ => none : X.ι ⊕ Unit → Option X.ι) := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;> simp_all
  have hpd : ∀ Q : MvPolynomial (X.ι ⊕ Unit) ℤ, pderiv none (rename (Sum.elim some fun _ => none) Q) =
      rename (Sum.elim some fun _ => none) (pderiv (.inr ()) Q) := fun Q => pderiv_rename he (Sum.inr ()) Q
  let P : μ → Polynomial K₁ := fun l => (W l).map (aeval fun k => algebraMap X.K K₁ (X.w k)).toRingHom
  have h_step_hyp_52868 : ∀ l y, (P l).eval y = aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (f l) := by
    intro l y
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1214, aeval_rename, polynomial_rings_eq_lem_5586]
  have h_eq_hyp_2170 : ∀ l y, (P l).derivative.eval y =
      aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (pderiv (.inr ()) (f l)) := by
    intro l y
    rw [Polynomial.derivative_map, ← poly_deriv_eq_of_mvpoly_lem_8, hpd, polynomial_rings_eq_of_mvpoly_poly_lem_1214, aeval_rename,
      polynomial_rings_eq_lem_5586]
  have h_step_hyp_30160 : ∀ l (j : X.ι ⊕ Unit), Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j ∈ z.A := by
    intro l j
    rcases j with k | ⟨⟩
    exacts [(h_mem_hyp_1292 _ (h_step_hyp_3576 k)).1, (hx' l).1]
  have h_step_hyp_25676 : ∀ l, (fun j : X.ι ⊕ Unit => z.val (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j)) =
      Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l := by
    intro l
    funext j
    rcases j with k | ⟨⟩
    exacts [(h_mem_hyp_1292 _ (h_step_hyp_3576 k)).2, (hx' l).2]
  have hP : ∀ l, P l ≠ 0 := by
    intro l h0
    have h1 := h_eq_hyp_2170 l (x' l)
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at h1
    have h2 := (polynomial_rings_mem_of_mvpoly_poly_lem_264 z _ (h_step_hyp_30160 l) (pderiv (.inr ()) (f l))).2
    rw [← h1, artin_galois_eq_zero_lem_6, h_step_hyp_25676] at h2
    exact (witt_subspace_prop_of_mvpoly_poly_lem_138 l).2 h2.symm
  let P₀ : μ → Polynomial X.K := fun l => (W l).map (aeval X.w).toRingHom
  have h_step_hyp_31788 : ∀ l, (P₀ l).map (algebraMap X.K K₁) = P l := by
    intro l
    simp only [P₀, P, Polynomial.map_map]
    exact congrArg (fun φ => (W l).map φ) (RingHom.ext fun q => (combinatorics_graph_eq_lem_2268 _ X.w q).symm)
  have h_step_hyp_52858 : ∀ l, IsAlgebraic X.K (x' l) := by
    intro l
    refine ⟨P₀ l, fun h => hP l ?_, ?_⟩
    · rw [← h_step_hyp_31788, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_hyp_31788, h_step_hyp_52868]
      exact h_sum_hyp_324 l
  let E₁ : ArtinGaloisNs758 := @ArtinGaloisNs758.mk K₁ _ _ (Fin X.m ⊕ Fin X.s) _ (algebraMap X.K K₁ ∘ X.y)
    (hind.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective)
  have h_step_hyp_1536 : ∀ k, AlgOfSize g E₁.y (algebraMap X.K K₁ (X.w k)) := fun k => artin_galois_eq_lem_8608 _ (hws k)
  have h_card_le_hyp_136 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have h_step_hyp_1686 : ∀ l, AlgOfSize (G (G g)) E₁.y (x' l) := by
    intro l
    refine root E₁ (G g) (P l) (x' l) (h_card_le_hyp_136.trans (combinatorics_graph_le_lem_1332 hG g)) (hP l)
      (Polynomial.natDegree_map_le.trans ((hW l).1.trans (combinatorics_graph_le_lem_1332 hG g))) (fun k => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact (h_step_hyp_56674 E₁ g X.ι).1 (fun k => algebraMap X.K K₁ (X.w k)) _ h_step_hyp_1536
        ⟨(W l).coeff k, 1, (hW l).2 k, mvpoly_poly_eq_lem_34 g, by simp, by simp⟩
    · rw [h_step_hyp_52868]
      exact h_sum_hyp_324 l
  have h_step_hyp_44398 : Algebra.IsAlgebraic X.K K₁ := by
    have h1 := IntermediateField.isAlgebraic_adjoin (K := X.K) (S := Set.range x') (by
      rintro _ ⟨l, rfl⟩
      exact (h_step_hyp_52858 l).isIntegral)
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
  obtain ⟨D, h_step_hyp_43102, h_le_hyp_4568⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have schemes_curves_eq_lem_3492 : ∀ a y, D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun y hy => by
        simp [X.vertical a y hy, h_step_hyp_43102 a _ (hκ₁ y hy)]) fun b => by
        have := h_le_hyp_4568 a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro y
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d y) h0
    simpa [sub_eq_zero] using this
  let 𝒯 : TowerConstants X.K K₁ X.s :=
    { κ := X.κ, T := X.T, basis := X.basis, core_arithmetic_prop_lem_1492 := h_step_hyp_44398, D := D,
      vertical := fun a y hy => h_step_hyp_43102 a _ (hκ₁ y hy), dual := h_le_hyp_4568 }
  have hgen : ∀ e ≥ g, Exceptional (G' e) (X.z.val ∘ X.y) ∨ IsWittSubspaceMemPred14 e (algebraMap X.K K₁ ∘ X.y) z := by
    intro e he
    refine or_iff_not_imp_left.2 fun coeff_ne_zero_of_val_lem f₁ hf₁ => ?_
    let ω : (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) → K₁ :=
      Sum.elim (Sum.elim (fun k => algebraMap X.K K₁ (X.c k)) fun k => algebraMap X.K K₁ (X.w k))
        (Sum.elim (fun i => algebraMap X.K K₁ (X.T i)) x')
    let WittSubspaceNs282 : Fin X.m ⊕ Fin X.s → (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) :=
      Sum.elim (fun k => .inl (.inl (X.j k))) fun i => .inr (.inl i)
    have h_step_hyp_56158 : ω ∘ WittSubspaceNs282 = E₁.y := by
      funext i
      rcases i with k | i <;> rfl
    have h_mem_hyp_3342 : ∀ i, ω i ∈ z.A := by
      rintro ((k | k) | (i | l))
      exacts [(h_mem_hyp_1292 _ (h_step_hyp_61688 k)).1, (h_mem_hyp_1292 _ (h_step_hyp_3576 k)).1, (h_mem_hyp_1292 _ (h_mem_hyp_672 i)).1, (hx' l).1]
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
    have h_step_hyp_18836 : gen ω = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have hle : (IntermediateField.adjoin X.K (Set.range x')).toSubfield ≤ (gen ω).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨y, rfl⟩ | ⟨l, rfl⟩)
        · exact hK y
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inr (.inr l), rfl⟩
      have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
      exact hle ha
    have hL : g ≤ G (G e) := he.trans ((combinatorics_graph_le_lem_1332 hG e).trans (combinatorics_graph_le_lem_1332 hG _))
    have sumDef_588 : E₁.ConvexMeasureNs1988 (G (G e)) ω := by
      refine ⟨h_card_le_hyp_136.trans hL, ?_, ?_⟩
      · simp only [Fintype.card_sum]
        have h1 := abelian_heights_le_lem_890 hG e
        have h2 := combinatorics_graph_le_lem_1332 hG (G e)
        simp only [Fintype.card_sum] at hcard
        omega
      · rintro ((k | k) | (i | l))
        · exact artin_galois_prop_lem_3028 hL (artin_galois_eq_lem_8608 _ (hcs k))
        · exact artin_galois_prop_lem_3028 hL (h_step_hyp_1536 k)
        · exact artin_galois_prop_lem_3028 hL (artin_galois_eq_lem_8608 _ (hTs i))
        · exact artin_galois_prop_lem_3028 (hG.1 (hG.1 he)) (h_step_hyp_1686 l)
    obtain ⟨a, b, -, hb, polynomial_rings_eq_lem_496, hab⟩ := h_step_hyp_23118 E₁ (G (G e)) _ ω f₁ sumDef_588
      (artin_galois_prop_lem_3028 ((combinatorics_graph_le_lem_1332 hG e).trans (combinatorics_graph_le_lem_1332 hG _)) hf₁) (by rw [h_step_hyp_18836]; exact IntermediateField.mem_top)
    obtain ⟨H, hH, h_step_hyp_60686, hspec⟩ := h_step_hyp_58122 E₁ (G (G (G e))) _ ω WittSubspaceNs282 b h_step_hyp_56158
      (fun i => artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG _) (sumDef_588.2.2 i)) hb polynomial_rings_eq_lem_496
    have mvpoly_poly_submodule_exists_lem_6 : Specialises ω fun i => z.val (ω i) := fun Q hQ => by
      rw [← (polynomial_rings_mem_of_mvpoly_poly_lem_264 z ω h_mem_hyp_3342 Q).2, hQ, artin_galois_eq_zero_lem_6]
    by_cases hbz : z.val (aeval ω b) = 0
    · exfalso
      apply coeff_ne_zero_of_val_lem
      have h1 := hspec F (fun i => z.val (ω i)) mvpoly_poly_submodule_exists_lem_6 (by rw [← (polynomial_rings_mem_of_mvpoly_poly_lem_264 z ω h_mem_hyp_3342 b).2]; exact hbz)
      have h2 : (fun i => z.val (ω i)) ∘ WittSubspaceNs282 = fun i => Rat.castHom F (X.z.val (X.y i)) := by
        funext i
        rcases i with k | i
        · exact (h_mem_hyp_1292 _ (h_step_hyp_61688 _)).2
        · exact (h_mem_hyp_1292 _ (h_mem_hyp_672 i)).2
      rw [h2, combinatorics_graph_eq_lem_2268] at h1
      refine abelian_heights_prop_lem_178 ?_ ⟨H, hH, h_step_hyp_60686, (map_eq_zero_iff _ (Rat.castHom F).injective).1 h1⟩
      exact (polynomial_rings_le_lem_1630 hG (i := 4) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 e)
    · have hinv := hloc _ (polynomial_rings_mem_of_mvpoly_poly_lem_264 z ω h_mem_hyp_3342 b).1 hbz
      have hf : f₁ = (aeval ω b)⁻¹ * aeval ω a := by
        rw [← hab, ← mul_assoc, inv_mul_cancel₀ polynomial_rings_eq_lem_496, one_mul]
      rw [hf]
      exact mul_mem hinv (polynomial_rings_mem_of_mvpoly_poly_lem_264 z ω h_mem_hyp_3342 a).1
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, 𝒯, x', z, ⟨rfl, rfl⟩, schemes_curves_eq_lem_3492, fun l => ⟨?_, (hx' l).2⟩,
    h_mem_hyp_1292, hgen⟩
  exact artin_galois_prop_lem_3028 ((polynomial_rings_le_lem_1630 hG (i := 2) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 g))
    (h_step_hyp_1686 l)

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
