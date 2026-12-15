import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties
namespace MatrixLinearNs340
variable {N n a b : ℕ} {A B J k : Type} [CommRing A] [CommRing B] [Fintype J] [Field k]

abbrev MatrixLinearNs1568 (N n a : ℕ) : Type := Fin N × (Fin a → Fin (n + 1) → Fin N)

theorem on (gb : IsDerivSumIffPred) (G : J → CombinatoricsGraphNs8 N A) (φ : A →+* B) (ψ : B →+* k) (x : Fin N → k) :
    ArtinGaloisNs2186 (gen (complexAnalyticDef_134 φ G)) ψ x ↔ ArtinGaloisNs2186 (gen G) (ψ.comp φ) x := by
  rw [((gb N B J _).1 k ψ x).1, ((gb N A J G).1 k _ x).1]
  simp only [complexAnalyticDef_134, eval₂_map]

theorem core_arithmetic_le_of_sum_lem {I : Ideal (CombinatoricsGraphNs8 N A)} {ψ : A →+* k} {x : Fin N → k} (o : ArtinGaloisNs2186 I ψ x) {f : CombinatoricsGraphNs8 N A} {e : ℕ}
    (h : ∀ l, X l ^ e * f ∈ I) : eval₂ ψ x f = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  have z := o.2 _ (h l)
  rw [eval₂_mul, eval₂_pow, eval₂_X] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ hl)

theorem matrix_linear_eq_zero_of_ideal_lem_8 {I : Ideal (CombinatoricsGraphNs8 N A)} {ψ : A →+* k} {x : Fin N → k} (o : ArtinGaloisNs2186 I ψ x) {u : A} {e : ℕ}
    (h : ∀ l, (C u : CombinatoricsGraphNs8 N A) * (X l : CombinatoricsGraphNs8 N A) ^ e ∈ I) : ψ u = 0 :=
  (eval₂_C ψ x u).symm.trans (core_arithmetic_le_of_sum_lem o fun l => (mul_comm (C u : CombinatoricsGraphNs8 N A) _) ▸ h l)

omit [Fintype J] in
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (cr : MatrixLinearNs724) (G : J → CombinatoricsGraphNs8 N A) (n a c e : ℕ) :
    ∃ M : ((Fin c → J) × (Fin c → Fin N) × (Fin (n + 1) → Fin N)) × MatrixLinearNs1568 N n a × MatrixLinearNs1568 N n a × Fin N → MatrixLinearNs1568 N n a → CombinatoricsGraphNs8 N A,
      ∀ (B : Type) [CommRing B] (φ : A →+* B) (g : MatrixLinearNs1568 N n a → CombinatoricsGraphNs8 N B) ι κ μ s s' l,
        ∑ i, map φ (M ((ι, κ, μ), s, s', l) i) * g i =
          X l ^ e * rel e (fun l S => g (l, S)) (complexAnalyticDef_134 φ G ∘ ι) κ μ s.1 s'.1 s.2 s'.2 := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : (Fin c → J) × (Fin c → Fin N) × (Fin (n + 1) → Fin N) → MatrixLinearNs1568 N n a → CombinatoricsGraphNs8 N A,
      ∀ (B : Type) [CommRing B] (φ : A →+* B) ι κ μ s, map φ (P (ι, κ, μ) s) =
        X s.1 ^ e * ∏ t, (Matrix.of fun i j => sum_eq_lem_1670 (complexAnalyticDef_134 φ G ∘ ι) κ (μ i) (X (s.2 t j))).det := by
    refine ⟨fun y s => X s.1 ^ e * ∏ t, (Matrix.of fun i j => sum_eq_lem_1670 (G ∘ y.1) y.2.1 (y.2.2 i) (X (s.2 t j))).det,
      fun B _ φ ι κ μ s => ?_⟩
    rw [map_mul, map_pow, map_X, map_prod]
    refine congrArg _ (Finset.prod_congr rfl fun t _ => (RingHom.map_det _ _).trans (congrArg Matrix.det ?_))
    ext1 i j
    have u := (cr N c A (G ∘ ι) κ (μ i)).2.2.2.2 B φ (X (s.2 t j))
    rw [map_X] at u
    exact u.symm
  refine ⟨fun y i => X y.2.2.2 ^ e * ((if i = y.2.1 then P y.1 y.2.2.1 else 0) - if i = y.2.2.1 then P y.1 y.2.1 else 0),
    fun B _ φ g ι κ μ s s' l => ?_⟩
  rw [rel, ← hP, ← hP]
  simp only [map_mul, map_pow, map_X, map_sub, apply_ite (map φ), map_zero, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.mk.eta]

theorem artinGaloisDef_40 (artin_galois_le_lem_2234 : IsIdealIffPred12) (matrix_linear_exists_lem_470 : PolynomialRingsDerivativeNs) (G : J → CombinatoricsGraphNs8 N k) {c e e₀ : ℕ} (matrix_linear_le_lem_2338 : IdealStruct78 c G)
    (reg : IsIdealExistsPred80 e₀ (gen G)) {γ : polynomialRingsDef_1168 N n a k} (h : WittSubspaceNs614 n a b e (gen G) γ) :
    ∃ g : MatrixLinearNs1568 N n a → CombinatoricsGraphNs8 N k, WittSubspaceNs614 n a b e₀ (gen G) fun l S => g (l, S) := by
  have ex := fun s : MatrixLinearNs1568 N n a => (reg (e₀ + a * (n + 1) + b) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).2 e
    (fun l => X s.1 ^ e₀ * γ l s.2) (fun l => by
      convert (isHomogeneous_X_pow s.1 e₀).mul (h.1 l s.2) using 1
      ring) fun l l' => matrix_linear_exists_lem_470 N c k J G matrix_linear_le_lem_2338 _ (AlgebraicClosure k) (algebraMap _ _) fun x hx => by
      obtain ⟨w, t, -, -, -, v⟩ := h.2 _ _ x hx.1 hx.2
      simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, v]
      ring
  choose g g1 g2 using ex
  refine ⟨g, fun l S => g1 (l, S), fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, t, abelianHeightsDef_260, complexAnalyticDef_38, t0, v⟩ := h.2 K φ x x0 hx
  obtain ⟨l, hl⟩ := Function.ne_iff.1 x0
  refine ⟨w, t, abelianHeightsDef_260, complexAnalyticDef_38, t0, fun l₀ S => mul_left_cancel₀ (pow_ne_zero e hl) ?_⟩
  have z := (((artin_galois_le_lem_2234 N k (gen G)).2.2.2.1 K φ x).1.2 ⟨x0, hx⟩).2 _ (g2 (l₀, S) l)
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, v] at z
  linear_combination -z

theorem tensorPower {I : Ideal (CombinatoricsGraphNs8 N k)} {e : ℕ} (reg : IsIdealExistsPred80 e I) {f : CombinatoricsGraphNs8 N k} (h : ∀ r, homogeneousComponent r f ∈ IsAbsExistsPred10 I)
    (l : Fin N) : X l ^ e * f ∈ I := by
  rw [← f.sum_homogeneousComponent, Finset.mul_sum]
  exact sum_mem fun r _ => (reg (e + r) (Nat.le_add_right _ _)).1 _
    ((isHomogeneous_X_pow l e).mul (homogeneousComponent_isHomogeneous r f)) ((IsAbsExistsPred10 I).mul_mem_left _ (h r))

theorem hom {q r : ℕ} (φ : A →+* B) (c : Fin q → B) {z : Fin q → CombinatoricsGraphNs8 N A} (h : ∀ t, (z t).IsHomogeneous r) :
    (∑ t, C (c t) * map φ (z t)).IsHomogeneous r := IsHomogeneous.sum _ _ _ fun t _ => ((h t).map φ).C_mul _

theorem lin_indep_exists_lem (gb : IsDerivSumIffPred) {ι : Type} [Fintype ι] {q : ℕ} (G : J → CombinatoricsGraphNs8 N A) (z : Fin q → ι → CombinatoricsGraphNs8 N A) (φ : A →+* B)
    (c : Fin q → B) (ψ : B →+* k) (x : Fin N → k) :
    ArtinGaloisNs2186 (gen (Sum.elim (complexAnalyticDef_134 C G) fun i => ∑ t, C (X t) * map C (z t i) : J ⊕ ι → CombinatoricsGraphNs8 N (MvPolynomial (Fin q) A)))
      (ψ.comp (eval₂Hom φ c)) x ↔ ArtinGaloisNs2186 (gen (complexAnalyticDef_134 φ G)) ψ x ∧ ∀ i, eval₂ ψ x (∑ t, C (c t) * map φ (z t i)) = 0 := by
  rw [← on gb, ((gb N B _ _).1 k ψ x).1, ((gb N B J _).1 k ψ x).1, Sum.forall, and_assoc]
  simp only [complexAnalyticDef_134, Sum.elim_inl, Sum.elim_inr, map_sum, map_mul, map_C, map_map, eval₂Hom_comp_C, eval₂Hom_X']

end MatrixLinearNs340

open MatrixLinearNs340 in
theorem matrix_linear_prop_lem_1720 : IsIdealIffPred12 → IsDerivSumIffPred → MatrixLinearNs724 → PolynomialRingsDerivativeNs → IsMatrixLinearIffPred112 → IsMvpolyPolyIdealExistsPred64 → IsSumExistsPred86 → MatrixLinearNs2330 → IsMatrixLinearEqPred784 →
    IsMatrixLinearEqPred1886 := by
  intro artin_galois_le_lem_2234 gb cr matrix_linear_exists_lem_470 ci nz matrix_linear_le_lem_1054 polynomial_rings_eq_lem_3886 subsetLogPrice N n d a b A E J _ _ _ _ _ _ _ G hG
  have inj := IsFractionRing.injective A E
  by_cases hN : n + 1 ≤ N
  · obtain ⟨u₁, a₁, h₁⟩ := subsetLogPrice N (N - (n + 1)) d A E J G hG
    obtain ⟨e₀, tensorLiouvilleDef_56, a₂, h₂⟩ := polynomial_rings_eq_lem_3886 N A J G (fun _ => d) hG
    obtain ⟨M, hM⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 cr G n a (N - (n + 1)) e₀
    obtain ⟨q, z, hz, u₃, a₃, h₃⟩ := matrix_linear_le_lem_1054 N A J _ _ G (fun _ => d) M (fun _ => e₀ + a * (n + 1) + b) hG
    refine ⟨u₁ * tensorLiouvilleDef_56 * u₃, mul_ne_zero (mul_ne_zero a₁ a₂) a₃, fun L _ φ hu ⟨hL, matrix_linear_le_lem_2338, e, γ, hc⟩ => ?_⟩
    rw [map_mul, map_mul] at hu
    have h_eq_hyp_3292 := h₁ L φ (left_ne_zero_of_mul (left_ne_zero_of_mul hu)) matrix_linear_le_lem_2338
    have reg := h₂ L φ (right_ne_zero_of_mul (left_ne_zero_of_mul hu))
    obtain ⟨g, hg⟩ := artinGaloisDef_40 artin_galois_le_lem_2234 matrix_linear_exists_lem_470 _ matrix_linear_le_lem_2338 reg hc
    have eq := (ci N n a b e₀ L J _ _ matrix_linear_le_lem_2338 hN hg.1).1 hg
    obtain ⟨c, hcg⟩ := h₃ L φ (right_ne_zero_of_mul hu) g (fun i => hg.1 i.1 i.2) (by
      rintro ⟨⟨ι, κ, μ⟩, s, s', l⟩
      rw [hM]
      exact tensorPower reg (((gb N L J _).2.1 (fun _ => d) hL).2.1 _ (matrix_linear_exists_lem_470 N _ L J _ matrix_linear_le_lem_2338 _ (AlgebraicClosure L) (algebraMap _ _)
        fun x hx => (eq _ _ x hx).2 ι κ μ _ _ _ _)) l)
    obtain ⟨u, r, u0, hu'⟩ := nz N (MvPolynomial (Fin q) A) (J ⊕ MatrixLinearNs1568 N n a) L
      (Sum.elim (complexAnalyticDef_134 C G) fun i => ∑ t, C (X t) * map C (z t i)) (Sum.elim (fun _ => d) fun _ => e₀ + a * (n + 1) + b)
      (eval₂Hom φ c) (Sum.forall.2 ⟨fun j => (hG j).map _, fun i => hom C X fun t => (hz t).1 i⟩) fun k _ ψ x hx => by
        obtain ⟨o, v⟩ := (lin_indep_exists_lem gb G z φ c ψ x).1 hx
        obtain ⟨l, S, w⟩ := (eq k ψ x o).1
        exact w ((congrArg (eval₂ ψ x) (hcg (l, S))).trans (v _))
    have : Infinite E := .of_injective _ inj
    obtain ⟨c₀, h₀⟩ : ∃ c₀ : Fin q → E, eval₂Hom (algebraMap A E) c₀ u ≠ 0 := by
      by_contra! w
      have z0 : map (algebraMap A E) u = 0 := MvPolynomial.funext fun y => (eval_map _ _ _).trans ((w y).trans (map_zero _).symm)
      rw [(map_eq_zero_iff _ (map_injective _ inj)).1 z0, map_zero] at u0
      exact u0 rfl
    refine ⟨fun j => (hG j).map _, h_eq_hyp_3292, e₀, fun l S => ∑ t, C (c₀ t) * map (algebraMap A E) (z t (l, S)),
      (ci N n a b e₀ E J _ _ h_eq_hyp_3292 hN fun l S => hom _ c₀ fun t => (hz t).1 (l, S)).2 fun k _ ψ x o =>
        ⟨?_, fun ι κ μ l l' S S' => core_arithmetic_le_of_sum_lem o (e := e₀) fun l₀ => ?_⟩⟩
    · by_contra! w
      exact h₀ ((map_eq_zero ψ).1 (matrix_linear_eq_zero_of_ideal_lem_8 ((lin_indep_exists_lem gb G z _ c₀ ψ x).2 ⟨o, fun i => w i.1 i.2⟩) hu'))
    · rw [← hM E (algebraMap A E) (fun i => ∑ t, C (c₀ t) * map (algebraMap A E) (z t i)) ι κ μ (l, S) (l', S') l₀,
        ((gb N A J G).2.2.2 E _).1]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_mem fun t _ => ?_
      have m := Ideal.mul_mem_left _ (C (c₀ t)) (Ideal.mem_map_of_mem (map (algebraMap A E))
        ((hz t).2 ((ι, κ, μ), (l, S), (l', S'), l₀)))
      simpa only [map_sum, map_mul, Finset.mul_sum, mul_left_comm] using m
  · refine ⟨1, one_ne_zero, fun L _ φ _ ⟨_, _, e, γ, hc⟩ => ?_⟩
    obtain ⟨u, r, u0, hu⟩ := nz N A J L G (fun _ => d) φ hG fun k _ ψ x hx => by
      have o := (on gb G φ ψ x).2 hx
      obtain ⟨w, t, abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := hc.2 k ψ x o.1 o.2
      exact hN ((((gb N L J _).1 k ψ x).2 o).2 n w ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩).1
    have no : ∀ (k : Type) [Field k] (ψ : E →+* k) x, ¬ ArtinGaloisNs2186 (gen (complexAnalyticDef_134 (algebraMap A E) G)) ψ x := fun k _ ψ x o => by
      rw [(map_eq_zero_iff _ inj).1 ((map_eq_zero ψ).1 (matrix_linear_eq_zero_of_ideal_lem_8 ((on gb G _ ψ x).1 o) hu)), map_zero] at u0
      exact u0 rfl
    exact ⟨fun j => (hG j).map _, fun k _ ψ x o => (no k ψ x o).elim, 0, 0, fun l S => isHomogeneous_zero _ _ _,
      fun k _ ψ x x0 hx => (no k ψ x ⟨x0, hx⟩).elim⟩

end ProjectiveVarieties
