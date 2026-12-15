import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.PolynomialRings.CoreArithmeticNs24PolynomialRingsEq
import Proofs.PolynomialRings.CoreArithmeticNs24MatrixDetEq
import Proofs.PolynomialRings.CoreArithmeticNs24CombinatoricsGraphLe
import Proofs.PolynomialRings.CoreArithmeticNs24CombinatoricsGraphLePart2
import Proofs.PolynomialRings.CoreArithmeticNs24ArtinGalois3028
import Proofs.PolynomialRings.CoreArithmeticNs24PolynomialRingsEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs24CoreArithmeticInj

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open NumberField Height MvPolynomial Module Arithmetic2.V
open AbcStatement (ht)
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Lift Bounded2 Exceptional AlgOfSize Specialises Tangent2 matrixDetDef_4 MatrixLinearStateNs IsMvpolyPolyCardLePred28 ArtinGaloisNs758)
open Arithmetic2.V.EffectiveForm.Field (Sized2 FewOptimal)
open Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24 (polynomial_rings_eq_zero_lem_112 polynomial_rings_eq_lem_4592 polynomial_rings_eq_lem_7282 polynomial_rings_eq_lem_4092 polynomial_rings_eq_lem_1290 polynomial_rings_eq_lem_278
  artin_galois_eq_lem_10240)
open Fintype (card)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_240 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem core_arithmetic_prop_lem_1010 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_240 hb hg, hx⟩

private theorem witt_subspace_le_lem_1326 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_240 hb he, hz⟩

private theorem witt_subspace_prop_lem_144 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') : IsMvpolyPolyExistsPred246 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

private theorem exp_abs_le_lem_26 {g g' : ℕ} {X : PolynomialRingsNs44} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : Sized2 g X y c w) (hg : g ≤ g') : Sized2 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => core_arithmetic_prop_lem_1010 (h.size.1 j) hg,
    fun l => core_arithmetic_prop_lem_1010 (h.size.2.1 l) hg, fun i => core_arithmetic_prop_lem_1010 (h.size.2.2 i) hg⟩

private theorem core_arithmetic_le_lem_3400 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (core_arithmetic_le_lem_3400 hG _))

private theorem core_arithmetic_le_lem_2330 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (core_arithmetic_le_lem_262 hG k b'))

private theorem abelian_heights_le_lem_742 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (core_arithmetic_le_lem_2330 hL.1 hi le_rfl).trans (hL.2 b)

private theorem abelian_heights_le_lem_48 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (core_arithmetic_le_lem_3400 hG _)

private theorem witt_subspace_le_lem_982 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem witt_subspace_ne_zero_lem_252 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : matrixDetDef_4 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem witt_subspace_mem_lem_188 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : CoreArithmeticNs62 K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (core_arithmetic_eq_lem_15176 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (coeff_ne_zero_of_val_lem : matrixDetDef_4 x v I ≠ 0) :
    matrixDetDef_4 x' v' I ≠ 0 ∧ z.val (matrixDetDef_4 x' v' I) = matrixDetDef_4 x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (core_arithmetic_eq_lem_15176 s (I t)).1 (hinv t)⟩
  have diff_det_eq_of_matrix_lem_6 : matrixDetDef_4 x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold matrixDetDef_4
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have h_step_hyp_38952 : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, polynomial_rings_eq_lem_4206 z z.A.zero_mem] at this
      exact witt_subspace_ne_zero_lem_252 coeff_ne_zero_of_val_lem t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, polynomial_rings_eq_lem_4206 z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have zmodDef_48 : z.val (matrixDetDef_4 x' v' I) = matrixDetDef_4 x v I := by
    rw [diff_det_eq_of_matrix_lem_6, polynomial_rings_eq_lem_4206 z M.det.2, RingHom.map_det]
    unfold matrixDetDef_4
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (core_arithmetic_eq_lem_15176 s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, h_step_hyp_38952, ← polynomial_rings_eq_lem_4206 z (core_arithmetic_eq_lem_15176 s (I t)).1, (core_arithmetic_eq_lem_15176 s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => coeff_ne_zero_of_val_lem ?_, zmodDef_48⟩
  rw [← zmodDef_48, h0, polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private theorem witt_subspace_eq_of_inf_place_fin_place_lem_6 {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    infPlaceFinPlaceDef_4 j u a b = infPlaceFinPlaceDef_4 j' u' a' b' := by
  unfold infPlaceFinPlaceDef_4
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem witt_subspace_prop_lem_244 {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : IsMvpolyPolyExistsPred246 e r (t ∘ E)) : IsMvpolyPolyExistsPred246 e r t := by
  obtain ⟨H, hH, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans IsPolyCoeffNatDegLePred6, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact h_eq_hyp_7622 _
  · rw [eval_rename]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)


private theorem abelian_heights_prop_lem_28 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises (Sum.elim c' x') (Sum.elim c x)) : Specialises x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

private theorem witt_subspace_le_lem_892 (h_mem_hyp_3310 : FinrankLogStruct6) (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (hL : EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hSR : IsWittSubspaceNeZeroPred18 G) (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (S : MatrixLinearStateNs σ) (X : PolynomialRingsNs44) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (IdealIdealStruct : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (deriv_sum_eq_of_coeff_lem : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ) (hcard : card (σ ⊕ ν) ≤ g) (hT : ∀ i, X.T i = x' (.inl (IdealIdealStruct i)))
    (hS : Sized2 (G g) X (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x')
    (core_arithmetic_eq_lem_15176 : ∀ s l, AlgOfSize (G^[5] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) (v' s l))
    (matrix_eq_zero_lem_168 : ∀ I, AlgOfSize (G^[5] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) (matrixDetDef_4 x' v' I))
    (hfg : (⊤ : IntermediateField ℚ K₀).FG) (hx₀ : ι ∘ x₀ = x')
    (hfr : ∀ I : σ → σ ⊕ ν, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (x₀ ∘ I ∘ e)) = matrixDetDef_4 x' v' I) :
    ∃ 𝒢 : Finset X.K, FewOptimal (G^[30] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
        ∀ (z : CoreArithmeticNs62 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → EffectiveForm.IsMvpolyPolyLogHeightExistsPred58 g x v → artinGaloisDef_10 (G^[60] g') F ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          IsMvpolyPolyExistsPred246 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i) := by
  classical
  have h_norm_lt_hyp_10 : G g ≤ G^[5] g := by simpa using core_arithmetic_le_lem_2330 hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // matrixDetDef_4 x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have h_step_hyp_40638 : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have h_step_hyp_57890 : ∀ a, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) = matrixDetDef_4 x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (IdealIdealStruct i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (witt_subspace_le_lem_982 hG B (Fintype.card_subtype_le _) hcard).trans h_norm_lt_hyp_10
  obtain ⟨h_step_hyp_54960, h_step_hyp_1746, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x'
    (exp_abs_le_lem_26 hS h_norm_lt_hyp_10) K₀ hfg ι (card σ) deriv_sum_eq_of_coeff_lem (fun i => x₀ (.inl (IdealIdealStruct i))) hT₀ B u hnB
    (fun a i => by rw [h_step_hyp_40638]; exact core_arithmetic_prop_lem_1010 (hS.size.2.1 _) h_norm_lt_hyp_10)
    (fun a => ⟨fun h0 => a.2 (by rw [← h_step_hyp_57890, h0, map_zero]), by rw [h_step_hyp_57890]; exact matrix_eq_zero_lem_168 a.1⟩)
  let E : ArtinGaloisNs758 := { K := X.K, τ := S.U ⊕ S.T, y := S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl), indep := hS.indep }
  have h_step_hyp_44148 : ∀ l, AlgOfSize (G^[6] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact core_arithmetic_prop_lem_1010 h (by simpa using core_arithmetic_le_lem_2330 hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨h_step_hyp_54960 ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (h_step_hyp_54960 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le h_step_hyp_54960 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have core_arithmetic_eq_lem_23628 : g * g + 2 * g ≤ G^[6] g :=
      (core_arithmetic_le_lem_3400 hG g).trans (by  simpa using core_arithmetic_le_lem_2330 hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : h_step_hyp_54960.card ≤ G^[6] g := by
      have := h_step_hyp_1746.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have h_dvd_hyp_98 : 2 * G^[6] g ≤ G^[7] g := abelian_heights_le_lem_48 hG 6 g
    have h_eq_hyp_32 : G^[7] g ≤ G^[30] g := core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := h_step_hyp_1746.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact core_arithmetic_prop_lem_1010 this (core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl)
    · exact core_arithmetic_prop_lem_1010 (core_arithmetic_eq_lem_15176 p.1 p.2) (core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl)
    · exact core_arithmetic_prop_lem_1010 (h_step_hyp_44148 l) (core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc h_eq_hyp_9068 h_witt_ne_hyp hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := h_witt_ne_hyp
  have h_submodule_mem_hyp_32 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      h_eq_hyp_9068 s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, matrixDetDef_4 x v I ≠ 0 → matrixDetDef_4 x' v' I ≠ 0 ∧ z.val (matrixDetDef_4 x' v' I) = matrixDetDef_4 x v I :=
    fun I hI => witt_subspace_mem_lem_188 z hx h_submodule_mem_hyp_32 (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with h_log_height_sum_hyp_2
  have matrix_eq_lem_1888 : infPlaceFinPlaceDef_4 (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) (fun β i => z.val (ι (u β i))) a b =
      infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a₀ b₀ := by
    refine witt_subspace_eq_of_inf_place_fin_place_lem_6 (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [h_step_hyp_57890]; exact (key _ (ha₀ w)).2
    · rw [h_step_hyp_57890]; exact (key _ (hb₀ w)).2
    · simp only [h_step_hyp_40638, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [h_log_height_sum_hyp_2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have h_log_height_sum_le_hyp : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have h_eq_hyp_1984 : (g : ℝ) ≤ G^[5] g := by exact_mod_cast core_arithmetic_le_lem_262 hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs h_step_hyp_1466
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) h_step_hyp_1466
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at h_step_hyp_1466
      exact h_step_hyp_1466
    nlinarith
  have h_le_hyp_578 : 0 ≤ J := Finset.sum_nonneg fun l _ => log_height_le_lem_88 _
  have h_finrank_lt_hyp_28 : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_le_hyp_14568 : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl
  have h_sum_hyp_324 := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    (((h_mem_hyp_3310 F).2.1 _ _ (by exact_mod_cast h_le_hyp_14568)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right h_le_hyp_14568 (log_height_le_lem_88 _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => log_height_le_lem_88 (x i)) (Finset.mem_univ l))
    a b (by rw [matrix_eq_lem_1888]; exact_mod_cast hineq _ hlt)
  · have h_step_hyp_20156 : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ IdealIdealStruct :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [h_step_hyp_20156, ← Function.iterate_succ_apply' G 5] at h_sum_hyp_324
    obtain ⟨H, hH, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := witt_subspace_prop_lem_244 IdealIdealStruct h_sum_hyp_324
    exact ⟨H, hH, IsPolyCoeffNatDegLePred6.trans (core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl), h_eq_hyp_7622, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  · exact core_arithmetic_le_lem_2330 hG (by norm_num) hg'
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast core_arithmetic_le_lem_262 hG 6 g'
    nlinarith


theorem witt_subspace_eq_lem_2284 : IsWittSubspaceEqPred450 := by
  intro h_mem_hyp_3310 h_step_hyp_44922 G G' hL h_eq_hyp_746 h_step_hyp_5246 h_eq_hyp_2486 h_step_hyp_48220 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_le_hyp_8720 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', IdealIdealStruct, h_le_hyp_470, h_step_hyp_45532, hSp, h_lt_hyp_894⟩ := h_eq_hyp_2486 g σ ν F ρ S x v c hcard hρ hS hT h_le_hyp_8720
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (witt_subspace_le_lem_1326 (polynomial_rings_eq_lem_7282 G hG h_eq_hyp_746 g σ ν F S X c' x' c x h_step_hyp_45532 hSp hind)
      (abelian_heights_le_lem_742 hL (by norm_num) g))
  obtain ⟨v', hT', hv', matrix_eq_zero_lem_168⟩ := polynomial_rings_eq_lem_1290 G hG h_eq_hyp_746 h_step_hyp_5246 g σ ν ρ S X c' x' hcard hρ h_step_hyp_45532 h_lt_hyp_894
    (polynomial_rings_eq_lem_4592 σ ν X.K F ρ x' x (abelian_heights_prop_lem_28 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, deriv_sum_eq_of_coeff_lem, x₀, e, hFG, h_step_hyp_10830, h_step_hyp_5298⟩ := artin_galois_eq_lem_10240 polynomial_rings_eq_zero_lem_112 h_step_hyp_44922 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_step_hyp_39190, h_step_hyp_60806, hrel⟩ :=
    witt_subspace_le_lem_892 h_mem_hyp_3310 G hG h_eq_hyp_746 hSR g σ ν S X c' x' v' IdealIdealStruct K₀ ι deriv_sum_eq_of_coeff_lem x₀ e hcard h_le_hyp_470 h_step_hyp_45532 hv' matrix_eq_zero_lem_168 hFG h_step_hyp_10830 h_step_hyp_5298
  rcases polynomial_rings_eq_lem_4092 G hG h_eq_hyp_746 h_step_hyp_48220 g σ ν S X c' x' 𝒢 h_step_hyp_45532 h_step_hyp_39190 F c x hSp with hE | ⟨z, h_step_hyp_56860, deriv_card_coeff_prop_lem, hzx⟩
  · exact .inr (.inl (witt_subspace_le_lem_1326 hE (abelian_heights_le_lem_742 hL (by norm_num) g)))
  have zmodDef_48 := polynomial_rings_eq_lem_278 polynomial_rings_eq_zero_lem_112 σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_step_hyp_56860 _ (h_step_hyp_60806 s l)
  have hle : G^[60] g' ≤ G' g' := abelian_heights_le_lem_742 hL (by norm_num) g'
  refine .inr (.inr (witt_subspace_prop_lem_144 (hrel F g' r hg' hr z x v c h_step_hyp_56860 hzx deriv_card_coeff_prop_lem zmodDef_48 hV ?_ ?_)
    (abelian_heights_le_lem_742 hL (by norm_num) g)))
  · exact ((h_mem_hyp_3310 F).2.1 _ _ hle).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (log_height_le_lem_88 _)).trans (hc j)

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
