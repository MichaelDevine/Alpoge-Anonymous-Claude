import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma det_complex_of_matrix_lem_16 {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma complex_deriv_of_matrix_lem_7 {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((det_complex_of_matrix_lem_16 h).inv hd).mul (det_complex_of_matrix_lem_16 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma det_ne_zero_lem_16 (aux_sym_4302 : aux_sym_10416) {τ₀ τ : aux_sym_3628 g} (h₀ : τ₀ ∈ aux_sym_5808 g) (h : τ ∈ aux_sym_5808 g) :
    (τ - aux_sym_2528 τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := aux_sym_4302 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - aux_sym_2528 τ₀)⁻¹ + co τ₀ τ = (τ - aux_sym_2528 τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def aux_sym_4796 {m : ℕ} (b : Fin m → aux_sym_3628 g) (c : Fin m → ℂ) : aux_sym_3628 g := ∑ k, c k • b k

private def complexDef_356 (τ₀ : aux_sym_3628 g) (W : aux_decl_822 g ℂ) (s : aux_sym_3628 g) : aux_sym_3628 g :=
  aux_sym_9036 τ₀ * (1 - aux_sym_6817 τ₀ s) * aux_sym_387 W (aux_sym_255 τ₀ + (2 : ℂ) • aux_sym_6817 τ₀ s) * (1 + aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀

private lemma eq_of_ring_hom_lem_258 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : aux_decl_822 g R) (Y : AuxNs196 g R) :
    (aux_sym_387 v Y).map f = aux_sym_387 (v.map f) (Y.map f) := by
  ext i j
  simp [aux_sym_387, map_sum, map_mul]

private lemma mvpoly_complex_eq_lem_24 {m : ℕ} (τ₀ : aux_sym_3628 g) (b : Fin m → aux_sym_3628 g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g)) ⊕ Fin m) ℂ,
      ∀ (W : aux_decl_822 g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = complexDef_356 τ₀ W (aux_sym_4796 b c) p.1 p.2 := by
  classical
  let aux_sym_1951 : ℂ →+* MvPolynomial (((aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g)) ⊕ Fin m) ℂ := C
  let aux_sym_8803 := ∑ k, (X (Sum.inr k) : MvPolynomial (((aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g)) ⊕ Fin m) ℂ) • (b k).map aux_sym_1951
  let aux_sym_10500 := (aux_sym_1179 (aux_sym_2528 τ₀)).map aux_sym_1951 * aux_sym_8803 * (aux_sym_9036 (aux_sym_2528 τ₀)).map aux_sym_1951
  let WP : aux_decl_822 g (MvPolynomial (((aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let aux_sym_6520 := (aux_sym_9036 τ₀).map aux_sym_1951 * (1 - aux_sym_10500) * aux_sym_387 WP ((aux_sym_255 τ₀).map aux_sym_1951 + aux_sym_1951 2 • aux_sym_10500) * (1 + aux_sym_10500) * (aux_sym_1179 τ₀).map aux_sym_1951
  refine ⟨fun p => aux_sym_6520 p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map aux_sym_1951).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [aux_sym_1951]
  have hs : aux_sym_8803.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = aux_sym_4796 b c := by
    ext i j
    simp [aux_sym_8803, aux_sym_4796, aux_sym_1951, Matrix.sum_apply]
  have hxi : aux_sym_10500.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = aux_sym_6817 τ₀ (aux_sym_4796 b c) := by
    simp only [aux_sym_10500, Matrix.map_mul, hC, hs, aux_sym_6817]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : aux_sym_6520.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = complexDef_356 τ₀ W (aux_sym_4796 b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (aux_sym_10500 i j) = aux_sym_6817 τ₀ (aux_sym_4796 b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - aux_sym_10500).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - aux_sym_6817 τ₀ (aux_sym_4796 b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + aux_sym_10500).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + aux_sym_6817 τ₀ (aux_sym_4796 b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((aux_sym_255 τ₀).map aux_sym_1951 + aux_sym_1951 2 • aux_sym_10500).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        aux_sym_255 τ₀ + (2 : ℂ) • aux_sym_6817 τ₀ (aux_sym_4796 b c) := by
      ext i j; simp [aux_sym_1951, hx]
    simp only [aux_sym_6520, complexDef_356, Matrix.map_mul, hC, eq_of_ring_hom_lem_258, hW, h1, h2, h3]
  show eval _ (aux_sym_6520 p.1 p.2) = _
  rw [← key]; rfl

private lemma aux_eq_lem_8769 (W : aux_decl_822 g ℂ) (Y Z : AuxNs196 g ℂ) : aux_sym_387 W (Y + Z) = aux_sym_387 W Y + aux_sym_387 W Z := by
  ext i j
  simp [aux_sym_387, mul_add, Finset.sum_add_distrib]

private lemma aux_eq_lem_3926 (W : aux_decl_822 g ℂ) (e : ℂ) (Y : AuxNs196 g ℂ) : aux_sym_387 W (e • Y) = e • aux_sym_387 W Y := by
  ext i j
  simp [aux_sym_387, Finset.mul_sum, mul_left_comm]

private lemma eq_of_complex_lem_181 (τ₀ s : aux_sym_3628 g) (e : ℂ) : aux_sym_6817 τ₀ (e • s) = e • aux_sym_6817 τ₀ s := by
  simp [aux_sym_6817, Matrix.mul_smul, Matrix.smul_mul]

private lemma complex_eq_lem_62 (τ₀ : aux_sym_3628 g) (W : aux_decl_822 g ℂ) (s : aux_sym_3628 g) (e : ℂ) :
    complexDef_356 τ₀ W (e • s) = aux_sym_9036 τ₀ * aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_1179 τ₀ +
      e • (aux_sym_9036 τ₀ * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s) + aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * aux_sym_387 W (aux_sym_255 τ₀)) *
        aux_sym_1179 τ₀) +
      e ^ 2 • (aux_sym_9036 τ₀ * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s) * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s)) -
        aux_sym_6817 τ₀ s * aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀) +
      e ^ 3 • (aux_sym_9036 τ₀ * (-(aux_sym_6817 τ₀ s * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s)) * aux_sym_6817 τ₀ s)) * aux_sym_1179 τ₀) := by
  simp only [complexDef_356, eq_of_complex_lem_181, aux_eq_lem_8769, aux_eq_lem_3926]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma complex_deriv_lem_14 (τ₀ : aux_sym_3628 g) (W : aux_decl_822 g ℂ) (s : aux_sym_3628 g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => complexDef_356 τ₀ W (e • s) i j)
      ((aux_sym_9036 τ₀ * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s) + aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * aux_sym_387 W (aux_sym_255 τ₀)) *
        aux_sym_1179 τ₀) i j) 0 := by
  simp_rw [complex_eq_lem_62]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (aux_sym_9036 τ₀ * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s) + aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * aux_sym_387 W (aux_sym_255 τ₀)) *
    aux_sym_1179 τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((aux_sym_9036 τ₀ * aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_1179 τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((aux_sym_9036 τ₀ * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s) * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s)) -
        aux_sym_6817 τ₀ s * aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((aux_sym_9036 τ₀ * (-(aux_sym_6817 τ₀ s * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s)) * aux_sym_6817 τ₀ s)) * aux_sym_1179 τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma mvpoly_complex_lem_6 {m : ℕ} (A₀ : aux_sym_3628 g) (b : Fin m → aux_sym_3628 g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + aux_sym_4796 b c := by
  ext i j
  simp [aux_sym_4796, Matrix.sum_apply, map_sum]

private lemma mvpoly_poly_ne_zero_lem_8 {m : ℕ} (A₀ B : aux_sym_3628 g) (b : Fin m → aux_sym_3628 g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + aux_sym_4796 b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + aux_sym_4796 b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have aux_sym_5060 : AP.map (eval c) = A₀ + aux_sym_4796 b c := mvpoly_complex_lem_6 A₀ b c
  have aux_sym_6395 : eval c AP.det = (A₀ + aux_sym_4796 b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, aux_sym_5060]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + aux_sym_4796 b c).adjugate p.1 p.2 := by
    rw [← aux_sym_5060, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, aux_sym_6395] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, aux_sym_6395, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end aux_sym_9078

open Matrix Complex MvPolynomial aux_sym_9078 in
theorem aux_sym_9078.AuxNs2023.aux_decl_861 : aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.AuxNs1054 → aux_sym_9078.aux_sym_5722 → aux_sym_9078.aux_sym_2976 → aux_sym_9078.complex_aux_4 → aux_sym_9078.AuxNs475 := by
  intro aux_sym_4302 aux_sym_6505 aux_sym_7802 h_step_49062 h_step_36829 h_step_3915 g 𝔥 𝔩 N v τ w hτ hw hrk hw0 aux_sym_6589 hadm h_step_28412 h_step_38998
  classical
  set τ₀ := τ 0 with h_step_13602
  have h₀ : τ₀ ∈ aux_sym_5808 g := hadm.1
  obtain ⟨aux_sym_8282, h_step_2046, h_step_25274, -⟩ := aux_sym_4302 g τ₀ h₀
  obtain ⟨h_step_53620, h_step_1592, h_step_23906⟩ := h_step_3915 g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((aux_sym_6505 g τ₀ h₀).2.2.2 𝔩 h_step_28412).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → aux_sym_3628 g := fun k => (b k : aux_sym_3628 g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_5808 g := fun t ht => (h_step_38998 t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (aux_sym_7802 g 𝔩 τ₀ h_step_28412 (τ t) (hsg t ht)).1 (h_step_38998 t ht).1
  have h_step_26486 : ∀ x ∈ slice 𝔩 τ₀, aux_sym_4796 bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, aux_sym_4796 bv (c t) = co τ₀ (τ t) :=
    fun t ht => h_step_26486 _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← h_step_13602, h_step_25274]
  have hc : aux_sym_8435 c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine complex_deriv_of_matrix_lem_7 (A := fun t => τ t - aux_sym_2528 τ₀) (fun a b' => ?_)
      (fun t ht => det_ne_zero_lem_16 aux_sym_4302 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := mvpoly_complex_eq_lem_24 τ₀ bv
  have h_step_31211 : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (aux_sym_6188 w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := aux_sym_8282 (τ t) (hsg t ht)
    have hk : AuxNs5301 (w t) (auxDef_12087 τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (h_step_38998 t ht).2
    have h0 := h_step_1592 _ hd.1 (w t) hk
    rw [show aux_sym_6188 w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [complexDef_356, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] aux_sym_3628 g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = aux_sym_4796 bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have aux_sym_2511 : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (aux_sym_6188 w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := aux_sym_4796 bv y with hs
    have aux_sym_8119 : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : aux_decl_822 g ℂ := v.map (Int.cast : ℤ → ℂ)
    have h_step_55675 : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (aux_sym_6188 w 0) (c 0 + e • y)) (E p)) =
        fun e => complexDef_356 τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show aux_sym_6188 w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [aux_sym_4796, hs, Finset.smul_sum, smul_smul]
    have hD : aux_sym_9036 τ₀ * ((2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s) + aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * aux_sym_387 W (aux_sym_255 τ₀)) *
        aux_sym_1179 τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [h_step_55675, (complex_deriv_lem_14 τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (h_step_23906 𝔥 N v hadm aux_sym_6589).1
    have hinner : (2 : ℂ) • aux_sym_387 W (aux_sym_6817 τ₀ s) + aux_sym_387 W (aux_sym_255 τ₀) * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * aux_sym_387 W (aux_sym_255 τ₀) =
        (2 : ℂ) • (aux_sym_387 W (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (h_step_53620 s).1, (h_step_53620 s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : aux_sym_9036 τ₀ * (aux_sym_387 W (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (h_step_23906 𝔥 N v hadm aux_sym_6589).2 s (hsym s aux_sym_8119) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have h_step_25327 : mvpolyComplexDistDef_12 (1 + Module.finrank ℂ U) c := h_step_49062 _ (Fin g × Fin g) m 1 (aux_sym_6188 w) c E U hw hc hrk h_step_31211 aux_sym_2511
  rw [← hU]
  refine (h_step_36829 (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (aux_sym_6188 τ) hc hτ h_step_25327).2 fun p => ?_
  obtain ⟨P, hP⟩ := mvpoly_poly_ne_zero_lem_8 ((τ₀ - aux_sym_2528 τ₀)⁻¹) (aux_sym_2528 τ₀) bv p
  have h_step_52168 : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - aux_sym_2528 τ₀)⁻¹ + aux_sym_4796 bv (c t)).det ≠ 0 ∧
      aux_sym_6188 τ t p = (aux_sym_2528 τ₀ + ((τ₀ - aux_sym_2528 τ₀)⁻¹ + aux_sym_4796 bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := aux_sym_8282 (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(h_step_2046 _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show aux_sym_6188 τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (h_step_52168 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(h_step_52168 t ht).2]
  exact (hP _ (h_step_52168 t ht).1).2
