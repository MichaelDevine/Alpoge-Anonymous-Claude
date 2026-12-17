import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationLocalizationRingHom3
import Proofs.Derivation.DerivationLocalizationSubalgebra
import Proofs.Derivation.DerivationMvpolyRingHomEq

set_option autoImplicit false
namespace aux_sym_7646.DerivationMvpolyNs11
open Filter Topology Metric MvPolynomial aux_sym_4033

theorem aux_sym_7769 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ} (D : Derivation k A A) (F : MvPolynomial (Fin n) A) (α) :
    (aux_decl_520 D F).coeff α = D (F.coeff α) := by
  rw [aux_decl_520, coeff_sum, Finset.sum_eq_single α (fun β _ h => by rw [coeff_monomial, if_neg h])
    (fun h => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 h, map_zero]), coeff_monomial, if_pos rfl]

theorem coeff_sum_eq_of_derivation_lem {k A J : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {N p : ℕ} (δ : Fin p → Derivation k A A)
    (G : J → aux_sym_123 N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) (j α) : (aux_decl_308 δ G φ v j).coeff α = ∑ a, v a * φ (δ a ((G j).coeff α)) := by
  rw [aux_decl_308, Finset.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, coeff_smul, aux_sym_10091, coeff_map, aux_sym_7769, smul_eq_mul]
  rfl

theorem bound (fl : aux_sym_4033.aux_decl_37) (co : auxDef_10510) (aux_sym_2220 : aux_sym_7646.complexDef_9) {N n d : ℕ} {J : Type} [Fintype J] {c : ℝ} {θ : aux_sym_318 N J} {k A' A ι : Type}
    [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι]
    (y : ι → A') (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (G : J → aux_sym_123 N A)
    (m : ComplexNormStruct3 n d 0 0 c θ) (hy : Algebra.adjoin k (Set.range y) = ⊤) (he : D' e = e * u)
    (hD : ∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) (hF : auxDef_2101 n d 0 0 G) :
    ∃ (r : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖θ (aux_sym_10091 (φ : A →+* ℂ) G) (aux_decl_308 (fun _ : Fin 1 => D) G φ fun _ => 1)‖ ≤ B * R ^ r := by
  obtain ⟨r, B, aux_sym_9577, h⟩ := fl k A' ι y D' hy
  refine ⟨r, √(2 / c) * B, fun φ R aux_sym_6736 hR => ?_⟩
  obtain ⟨Φ, h0, h1⟩ := h (φ.comp (IsScalarTower.toAlgHom k A' A)) R aux_sym_6736 hR
  obtain ⟨Ψ, rfl, h2⟩ := aux_sym_5162.lift e hD φ Φ isOpen_ball (fun s hs => ⟨(h1 s hs).1, (h1 s hs).2 e u he
    ((IsLocalization.Away.algebraMap_isUnit e).map φ).ne_zero⟩) fun a => by rw [h0]; rfl
  have p : 0 < B * R ^ r := by positivity
  obtain ⟨-, aux_sym_425, aux_sym_4032⟩ := (co 1 k A J J (ball 0 (B * R ^ r)⁻¹) (fun z => Ψ (z 0)) isOpen_ball fun x z hz =>
    AnalyticAt.comp (g := fun t => Ψ t x) (f := fun z : Fin 1 → ℂ => z 0) (DifferentiableOn.analyticOnNhd (fun t ht => (h2 t ht x).differentiableAt.differentiableWithinAt)
      isOpen_ball _ (mem_ball_zero_iff.2 ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.1 hz)))) ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z)).1
    N n d 0 0 G hF
  have := aux_sym_2220 N n d 0 0 _ c _ θ _ m (inv_pos.2 p) aux_sym_425
  rw [aux_sym_5344, aux_sym_4032 1 (fun _ => D) (fun _ => 1) 0 _ fun x => by
    have := ((h2 0 (mem_ball_self (inv_pos.2 p)) x).comp_hasFDerivAt (0 : Fin 1 → ℂ) (hasFDerivAt_apply (𝕜 := ℂ) 0 0)).fderiv
    rw [Function.comp_def] at this
    simp [this], inv_pow, div_inv_eq_mul] at this
  have c0 := m.pos
  rw [mul_assoc]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' c0]
  exact this

theorem aux_sym_7449 {p q : ℕ} (a : Fin p → ℕ) (B : Fin p → ℝ) (y : Fin (q + 1) → ℂ) (aux_sym_3129 : y 0 = 1) (b : Fin p) (v : ℝ) (v0 : 0 ≤ v)
    (aux_sym_6589 : ∀ R : ℝ, 1 ≤ R → (∀ i, ‖y i‖ ≤ R) → v ≤ B b * R ^ a b) : v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ i, ‖y i ^ (∑ b, a b)‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
  have aux_sym_6736 : 1 ≤ ‖y i‖ := by simpa [aux_sym_3129] using hi 0
  have aux_sym_9577 : 0 ≤ ∑ b, |B b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have : v ≤ (∑ b, |B b|) * ‖y i‖ ^ ∑ b, a b := (aux_sym_6589 _ aux_sym_6736 hi).trans
    (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b))) (pow_le_pow_right₀ aux_sym_6736 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)))
      (by positivity) aux_sym_9577)
  refine (pow_le_pow_left₀ v0 this 2).trans ?_
  rw [mul_pow, ← norm_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖y i ^ (∑ b, a b)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)) (by positivity)

theorem aux_sym_273 {k A' A : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {p q : ℕ} (a : Fin p → ℕ)
    (B : Fin p → ℝ) (i : A' →ₐ[k] A) (φ : A →ₐ[k] ℂ) (y : Fin (q + 1) → A') (aux_sym_3129 : y 0 = 1) (b : Fin p) (v : ℝ)
    (aux_sym_6589 : ∀ R : ℝ, 1 ≤ R → (∀ t, ‖φ (i (y t))‖ ≤ R) → v ≤ B b * R ^ a b) (v0 : 0 ≤ v) :
    v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ t, ‖φ (i (y t ^ ∑ b, a b))‖ ^ 2 := by
  simp only [map_pow]
  exact aux_sym_7449 a B (fun t => φ (i (y t))) (by rw [aux_sym_3129, map_one, map_one]) b v v0 aux_sym_6589

theorem aux_sym_79 {k A' A J : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {N p : ℕ} (θ : aux_sym_318 N J)
    (i : A' →ₐ[k] A) (G : J → aux_sym_123 N A') (F : J → aux_sym_123 N A) (h : ∀ j α, i ((G j).coeff α) = (F j).coeff α) (D : Derivation k A' A')
    (δ : Fin p → Derivation k A A) (v : Fin p → A) (hD : ∀ x, i (D x) = ∑ a, v a * δ a (i x)) (φ : A →ₐ[k] ℂ) :
    ‖θ (aux_sym_10091 (φ.comp i : A' →+* ℂ) G) (aux_decl_308 (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1)‖ =
      ‖θ (aux_sym_10091 (φ : A →+* ℂ) F) (aux_decl_308 δ F φ fun a => φ (v a))‖ := by
  have h1 : aux_sym_10091 (φ.comp i : A' →+* ℂ) G = aux_sym_10091 (φ : A →+* ℂ) F :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [aux_sym_10091, aux_sym_10091, coeff_map, coeff_map, ← h]
      rfl
  have h2 : (aux_decl_308 (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1) = aux_decl_308 δ F φ fun a => φ (v a) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [coeff_sum_eq_of_derivation_lem, coeff_sum_eq_of_derivation_lem, Fin.sum_univ_one, one_mul, AlgHom.comp_apply, hD, h, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_mul φ _ _
  rw [h1, h2]
end aux_sym_7646.DerivationMvpolyNs11

namespace aux_sym_7646
open aux_sym_4033.aux_sym_5162 MvPolynomial

theorem aux_lem_29004 : AuxStruct3 → auxDef_10510 → derivationMatrixRingHomDef_2 := by
  intro o co N n d p J _ c θ k E _ _ _ _ G₀ hθ hF
  obtain ⟨T, fin, hT⟩ := o.fld_2355 N n d 0 0 E _ _ hF
  refine ⟨(⋃ j, Set.range fun α => (G₀ j).coeff α) ∪ T, (Set.finite_iUnion fun j => coeff_lem_7 _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi h_step_36822 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ AuxNs1054.aux_decl_45 A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  choose G hG using fun j => aux_decl_44 (AuxNs1054.aux_decl_45 A' eA) (G₀ j) fun α => mem _ (hA _ (Or.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩)))
  have cG : ∀ j α, (G₀ j).coeff α = (((G j).coeff α : AuxNs1054.aux_decl_45 A' eA) : E) := fun j α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ j α, (G₀ j).coeff α = (((F j).coeff α : A) : E) := fun j α => by rw [← h_step_36822, aux_sym_10091, coeff_map]; rfl
  have aux_sym_425 := hT (AuxNs1054.aux_decl_45 A' eA) (AuxNs1054.aux_decl_45 A' eA).val.toRingHom G Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [aux_sym_10091, coeff_map, cG]; rfl)
  obtain ⟨q, y, aux_sym_3129, hy⟩ := aux_sym_1281 A' fg
  let _ := (Subalgebra.inclusion (AuxNs1054.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (AuxNs1054.aux_decl_45 A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := AuxNs1054.aux_decl_367 A' eA e0
  choose m B hB using fun j => DerivationMvpolyNs11.bound o.flow co o.aux_sym_3636 (A := AuxNs1054.aux_decl_45 A' eA) y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (aux_sym_81 A' (D j) (hD j).1)
    (aux_sym_81 _ (D j) (AuxNs1054.aux_sym_940 A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) aux_sym_425
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ (∑ j, m j)), (∑ j, |B j|) ^ 2, fun i => (y i ^ (∑ j, m j)).2, fun φ b => ?_⟩
  have le' := AuxNs1054.aux_decl_218 A' eA le e0 hi
  have h1 := DerivationMvpolyNs11.aux_sym_79 θ (Subalgebra.inclusion le') G F (fun β α => Subtype.ext ((cG β α).symm.trans (cF β α)))
    (aux_sym_81 _ (D b) (AuxNs1054.aux_sym_940 A' eA e0 _ (hD b).1 (hD b).2)) δ (M b) (fun x => Subtype.ext (by
      refine (hM b (Subalgebra.inclusion le' x)).trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl)) φ
  exact DerivationMvpolyNs11.aux_sym_273 m B (Subalgebra.inclusion le) φ y aux_sym_3129 b _
    (fun R hR hy => h1.ge.trans (hB b (φ.comp (Subalgebra.inclusion le')) R hR hy)) (norm_nonneg _)

end aux_sym_7646
