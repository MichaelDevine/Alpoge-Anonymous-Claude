import Proofs.PolynomialRings.PolynomialRingsValuesNs4ValuesWittSubspaceNs120Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs1192

variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hL : CombinatoricsGraphNs518) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem mvpoly_poly_inj_le_lem_8 (hL : CombinatoricsGraphNs518) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hL : CombinatoricsGraphNs518) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hL : CombinatoricsGraphNs518) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, deriv_coeff_nat_deg_le_lem_6, -⟩ := hL σ σ g 0 P 0
  exact deriv_coeff_nat_deg_le_lem_6 hP k

theorem prod_mem_of_mvpoly_poly_lem_12 {τ : Type} (hL : CombinatoricsGraphNs518) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, Bounded2 1 (F i)) : Bounded2 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, mvpoly_poly_submodule_exists_lem_6, -⟩ := hL σ τ 1 1 0 0
  have h := (mvpoly_poly_submodule_exists_lem_6 t F hF).2
  rw [mul_one] at h
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL ht h

theorem core_arithmetic_le_lem_6780 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end PolynomialRingsNs1192

open PolynomialRingsNs1192 in
theorem polynomial_rings_eq_lem_5674 : PolynomialRingsNs1192 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : Bounded2 (s + r) (∏ l, artinGaloisDef_50 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    prod_mem_of_mvpoly_poly_lem_12 hL Finset.univ _ (by simp) fun l _ => mvpoly_poly_inj_le_lem_8 hL _
  have hd : Bounded2 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, IsPolynomialRingsLePred192 (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    prod_mem_of_mvpoly_poly_lem_12 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [IsPolynomialRingsLePred192, le_refl, ↓reduceIte]
      exact mvpoly_poly_inj_le_lem_8 hL _
  unfold IsProdLePred16
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL (core_arithmetic_le_lem_6780 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (polynomial_rings_prop_of_mvpoly_poly_lem_300 hL (polynomial_rings_prop_of_mvpoly_poly_lem_318 hL hc D) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hL hd _))

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

theorem abs_eq_lem_1040 : IsPolynomialRingsEqPred1636 := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs matrix_linear_mem_lem_1702 hra hl hi IsTensorLiouvillePropPred10 hcol h_eq_hyp_1620
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (matrix_linear_mem_lem_1702 j f q)
  · rcases o with _ | j
    · exact hF _ _ (IsTensorLiouvillePropPred10 f)
    · exact hF _ _ (h_eq_hyp_1620 j f)

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

private theorem prod_eq_lem_450 {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem prod_eq_lem_440 : ProdStruct16 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prod_eq_lem_450 F N k hk, hE, mul_one]

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs974

theorem polynomial_rings_prop_lem_1906 {s r : ℕ} {φ γ R : Type} [CommRing R] (P : WittSubspaceNs422 s r φ) (c : γ → R)
    (x : WittSubspaceNs120 s r φ → R) (z : CoreArithmeticNs64 s r φ R)
    (hν : ∀ l k, z.ν l k = abelianHeightsDef_36 c x (coreArithmeticDef_2130 l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    abelianHeightsDef_36 c x (P.matrixDef_10 (polynomialRingsDef_908 (γ := γ)) j l k) = P.matrixDef_10 z j l k := by
  unfold WittSubspaceNs422.matrixDef_10
  split_ifs <;> simp [polynomialRingsDef_908, hν]

end PolynomialRingsNs974

theorem det_eq_lem_64 : PolynomialRingsNs974 := by
  intro s r φ γ R _ P c x z hν
  refine ⟨PolynomialRingsNs974.polynomial_rings_prop_lem_1906 P c x z hν, fun j => ?_⟩
  rw [polynomialRingsDef_1222, RingHom.map_det]
  congr 1
  ext a b
  simp [PolynomialRingsNs974.polynomial_rings_prop_lem_1906 P c x z hν]

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs1614

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev norm_iff_lem : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ WittSubspaceNs120 s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_10 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem polynomial_rings_eq_of_mvpoly_poly_lem_14 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 (c : γ → R) (x : WittSubspaceNs120 s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) (subst c P) =
      abelianHeightsDef_36 c x (rename norm_iff_lem (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, abelianHeightsDef_36]
  | add p q hp hq => simp only [polynomial_rings_eq_of_mvpoly_poly_lem_10, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_14, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, abelianHeightsDef_36, artinGaloisDef_50, norm_iff_lem]

theorem deriv_eq_of_mvpoly_poly_lem_182 (c : γ → R) (x : WittSubspaceNs120 s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) (pderiv (Sum.inr j) (subst c P)) =
      abelianHeightsDef_36 c x (rename norm_iff_lem (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [polynomial_rings_eq_of_mvpoly_poly_lem_10, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        abelianHeightsDef_36 c x (rename norm_iff_lem (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, abelianHeightsDef_36, artinGaloisDef_50, norm_iff_lem, pderiv_X, Pi.single_apply]
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_14, map_mul, pderiv_mul, map_add, hp, hX, polynomial_rings_eq_of_mvpoly_poly_lem_1238]

end PolynomialRingsNs1614

open PolynomialRingsNs1614 in
theorem det_eq_lem_200 : PolynomialRingsNs1614 := by
  intro s r φ R _ 𝓛 c x
  simp only [matrixDetDerivDef, polynomialRingsDef_294]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact deriv_eq_of_mvpoly_poly_lem_182 c x j (𝓛.ρ i)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs182

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 (c : γ → R) (x : WittSubspaceNs120 s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = abelianHeightsDef_36 c x (artinGaloisDef_50 (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = abelianHeightsDef_36 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (abelianHeightsDef_36 c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → WittSubspaceNs120 s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [abelianHeightsDef_36]) fun i => by
      rcases i with g | l
      · simp [abelianHeightsDef_36]
      · simp [hw l, artinGaloisDef_50, abelianHeightsDef_36]
  exact RingHom.congr_fun h Q

theorem mvpoly_poly_deriv_eq_lem_162 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem deriv_eq_of_mvpoly_poly_lem_6 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := mvpoly_poly_deriv_eq_lem_162 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end PolynomialRingsNs182

open PolynomialRingsNs182 in
theorem abs_eq_lem_304 : PolynomialRingsNs182 := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact polynomial_rings_eq_of_mvpoly_poly_lem_1238 c x z.x hx (𝓛.ρ i)
  · simp only [primePrimeDef, mvpolyPolyDef_284, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_1238 c x z.x hx]

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V PolynomialRingsValuesNs4

namespace MatrixLinearNs1504

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_eq_lem_286 {α : Type} [CommMonoid α] (F : PolynomialRingsStruct460 s r φ → α) (a : PolynomialRingsStruct460 s r φ)
    (n : ℕ) : ∏ x, F x ^ matrix_linear_eq_lem_138 a n x = F a ^ n := by
  simp [matrix_linear_eq_lem_138, pow_ite]

theorem prod_eq_lem_346 {α : Type} [CommMonoid α] (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : PolynomialRingsStruct460 s r φ → α) :
    ∏ x, F x ^ sumDef_512 P j f x = F (polynomialRingsDef_966 (P.shape f).real) * ∏ i, F (polynomialRingsDef_1048 j f i) := by
  simp only [sumDef_512, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_eq_lem_286]
  rw [Finset.prod_comm]
  simp only [prod_eq_lem_286, pow_one]

omit [Fintype φ] in
theorem matrix_linear_le_lem_106 (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ) (x : PolynomialRingsStruct460 s r φ) :
    sumDef_512 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : PolynomialRingsStruct460 s r φ, matrix_linear_eq_lem_138 a 1 x ≤ 1 := fun a => by
    unfold matrix_linear_eq_lem_138; split_ifs <;> simp
  simp only [sumDef_512, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end MatrixLinearNs1504

open MatrixLinearNs1504 in
theorem matrix_linear_ne_lem_102 : MatrixLinearNs1504 := by
  intro h_step_hyp_16372 h_step_hyp_39358 s r D W T θ e t g φ _ _ P 𝓛 h_closed_hyp_32 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)) = 0
    simp [polynomialRingsDef, polynomialRingsDef_106, hk']
  · show abelianHeightsDef_36 c x (IsPolynomialRingsLePred192 j f q) = 0
    simp [IsPolynomialRingsLePred192, not_le.mpr hq]
  set F : PolynomialRingsStruct460 s r φ → R := fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)
  have hE : E * ∏ i, F i ^ combinatoricsGraphDef_18 g = 1 := by
    rw [← hden, mul_comm]
    simp [mvpolyPolyDerivDef_4, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_closed_hyp_32; omega
  have hk : ∀ i, sumDef_512 P j f i ≤ combinatoricsGraphDef_18 g := fun i =>
    (matrix_linear_le_lem_106 P j f i).trans (by unfold combinatoricsGraphDef_18; nlinarith)
  have hfr : ∀ (k : PolynomialRingsStruct460 s r φ → ℕ) a,
      abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g k a) = abelianHeightsDef_36 c x a * ∏ i, F i ^ (combinatoricsGraphDef_18 g - k i) := by
    intro k a
    simp only [polynomialRingsDef, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (matrixDef_558 𝓛 j f).map (abelianHeightsDef_36 c x)
  set M := (matrixDef_350 P 𝓛 j f).map (abelianHeightsDef_36 c x)
  have diff_det_eq_of_matrix_lem_6 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show abelianHeightsDef_36 c x (IsPolynomialRingsLePred192 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [IsPolynomialRingsLePred192, hki']
  have h_le_hyp_9414 : ∏ i, F i ^ sumDef_512 P j f i = abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * B.det := by
    rw [prod_eq_lem_346, diff_det_eq_of_matrix_lem_6]; rfl
  set w := E * ∏ i, F i ^ (combinatoricsGraphDef_18 g - sumDef_512 P j f i) with hw
  have hwu : w * (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * B.det) = 1 := by
    have := h_step_hyp_16372 R (PolynomialRingsStruct460 s r φ) F (combinatoricsGraphDef_18 g) (sumDef_512 P j f) E 1 hk hE
    rwa [one_mul, h_le_hyp_9414] at this
  have h_mem_hyp_444 : (matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate).map (abelianHeightsDef_36 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (abelianHeightsDef_36 c x) _
  have hcol : ∀ i, abelianHeightsDef_36 c x (prodDef_72 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) * B.det := by
    intro i
    rw [prodDef_72, map_sub, map_mul, map_mul, map_intCast, map_prod, diff_det_eq_of_matrix_lem_6, ← h_mem_hyp_444]
    rfl
  have hY : ∀ i, E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i)) =
      w * abelianHeightsDef_36 c x (prodDef_72 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have h_integral_hyp_2 : ∀ i, E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)) =
      abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) := by
    intro i
    have := h_step_hyp_16372 R (PolynomialRingsStruct460 s r φ) F (combinatoricsGraphDef_18 g) 0 E (abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_step_hyp_50976 : M l k = abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * abelianHeightsDef_36 c x (size (P.shape f).real) ^
      P.σ j k * P.matrixDef_10 (polynomialRingsDef_670 P 𝓛 D W T e t g c x E) j l k := by
    show abelianHeightsDef_36 c x (matrixDef_350 P 𝓛 j f l k) = _
    simp only [matrixDef_350, map_mul, map_pow]
    rw [(h_step_hyp_39358 s r φ 𝓛.γ R P c x (polynomialRingsDef_670 P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * abelianHeightsDef_36 c x (size (P.shape f).real) ^ P.σ j k *
      P.matrixDef_10 (polynomialRingsDef_670 P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) *
      (E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)))) * B i k
  simp only [hY, h_integral_hyp_2, hcol, ← h_step_hyp_50976]
  have key : ∀ i, (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) * B.det)) +
      ((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i)) * B i k =
      abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * abelianHeightsDef_36 c x (polynomialRingsDef_106 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end Arithmetic2.FixedDegree

end
