import Proofs.CoreArithmetic.PolynomialRingsNs1144ArtinGaloisExists
import Proofs.PolynomialRings.PolynomialRingsNs1144LineNormEq92
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs1006PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs698PolynomialRingsNs2228
set_option autoImplicit false
namespace CoreArithmeticNs192.PolynomialRingsNs1144
open Matrix Complex Set CoreArithmeticNs192.ConvexMeasureNs1588 CoreArithmeticNs192.CoreArithmeticNs2082 CoreArithmeticNs192.MatrixLinearNs2598 CoreArithmeticNs192.CoreArithmeticNs1006 CoreArithmeticNs192.MatrixLinearNs1270
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie MatrixLinearNs1568 IsAbsExistsPred6 absDef_314 arithmeticAction den artin_galois_exists_of_submodule_lem matrix_linear_eq_zero_of_mvpoly_poly_lem_124 polynomial_rings_prop_of_mvpoly_poly_lem_412 submoduleAbsDef ArtinGaloisNs1668 ConvexMeasureCellNs8 NormStruct20 MvpolyPolyIdealStruct116 cone_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k M : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {Λ G₀ : Subgroup G}
  {Δ : Subgroup (IsMultiplicativeSpectrumPoint g)} {f : ArtinGaloisNs1088 g → ℂ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem combinatorics_graph_eq_lem_24 (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    (den (δ * γ).1 τ).det = (den δ.1 (arithmeticAction γ.1 τ)).det * (den γ.1 τ).det :=
  (congrArg det ((((MatrixLinearNs2372.abelian_heights_eq_lem_1568 g).2.1 γ).2 τ h).2 δ)).trans (det_mul _ _)
theorem artin_galois_ne_zero_of_matrix_det_lem (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : (den γ.1 τ).det ≠ 0 := (((MatrixLinearNs2372.abelian_heights_eq_lem_1568 g).2.1 γ).2 τ h).1
theorem card_prod_mem_lem_62 (d : SchemesCurvesNs262 𝔥 a j w) (δ γ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : j (δ * γ) τ = j δ (a γ τ) * j γ τ :=
  (((d.mul τ h).2 γ).2 δ).2
theorem combinatorics_graph_eq_lem_5128 (d : SchemesCurvesNs262 𝔥 a j w) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : j 1 τ ^ 2 = (den (1 : IsMultiplicativeSpectrumPoint g).1 τ).det ^ (2 * w) := by
  have e1 := card_prod_mem_lem_62 d 1 1 h
  have e2 := combinatorics_graph_eq_lem_24 1 1 h.1
  rw [mul_one, (d.mul τ h).1] at e1
  rw [mul_one, core_arithmetic_eq_lem_248] at e2
  rw [(mul_eq_right₀ (artin_galois_ne_zero_lem_398 d 1 h)).1 e1.symm, (mul_eq_right₀ (artin_galois_ne_zero_of_matrix_det_lem 1 h.1)).1 e2.symm, one_pow, one_pow]
def polynomialRingsDef_1026 (d : SchemesCurvesNs262 𝔥 a j w) : Subgroup (G × IsMultiplicativeSpectrumPoint g) where
  carrier := {p | ∀ σ ∈ IsAbsExistsPred6 𝔥, a p.1 σ = arithmeticAction p.2.1 σ ∧ j p.1 σ ^ 2 = (den p.2.1 σ).det ^ (2 * w)}
  mul_mem' := fun {p q} hp hq σ t => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hp _ (core_arithmetic_mem_lem_340 d q.1 t)
    rw [Prod.fst_mul, Prod.snd_mul, core_arithmetic_eq_lem_12912 d _ _ t, card_prod_mem_lem_62 d _ _ t, core_arithmetic_eq_lem_24950 _ _ t.1, combinatorics_graph_eq_lem_24 _ _ t.1, mul_pow, mul_pow,
      mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, (hq σ t).2, (hq σ t).1]
    exact ⟨rfl, rfl⟩
  one_mem' := fun σ t => ⟨(d.mul σ t).1.trans core_arithmetic_eq_lem_248.symm, combinatorics_graph_eq_lem_5128 d t⟩
  inv_mem' := fun {p} hp σ t => by
    have m := core_arithmetic_mem_lem_340 d p.1⁻¹ t
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hp _ m
    have e : a p.1⁻¹ σ = arithmeticAction (p.2⁻¹).1 σ := by rw [← CoreArithmeticNs1006.core_arithmetic_eq_lem_17706 p.2 m.1, ← mvpoly_poly_eq_lem_1986, core_arithmetic_iff_lem_708 d _ t]
    have e1 := combinatorics_graph_eq_lem_5128 d t
    rw [← mul_inv_cancel p.1, ← mul_inv_cancel p.2, card_prod_mem_lem_62 d _ _ t, combinatorics_graph_eq_lem_24 _ _ t.1, mul_pow, mul_pow, polynomial_rings_eq_lem_4406, ← e] at e1
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (artin_galois_ne_zero_of_matrix_det_lem _ m.1)) e1⟩
theorem IsArtinGaloisLtPred2 {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup K) (h : L.FiniteIndex) :
    (L.map p).relIndex p.range ≠ 0 :=
  Subgroup.index_comap _ p ▸ (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map p L)).index_ne_zero
theorem polynomial_rings_finite_lem_24 {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup A) (h : L.FiniteIndex) :
    (L.comap p).FiniteIndex := ⟨(Subgroup.index_comap L p).symm ▸ Subgroup.FiniteIndex.index_ne_zero⟩
structure Pair (d : SchemesCurvesNs262 𝔥 a j w) (M : ℕ) (Λ : Subgroup G) (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop where
  matrix_linear_prop_lem_2132 : Λ.Normal
  fin : Λ.FiniteIndex
  le : Δ ≤ artin_galois_exists_of_submodule_lem g M
  up : ∀ γ ∈ Λ, ∃ δ ∈ Δ, (γ, δ) ∈ polynomialRingsDef_1026 d
  deriv_norm_integral_le_lem_2 : ∀ δ ∈ Δ, ∃ γ ∈ Λ, (γ, δ) ∈ polynomialRingsDef_1026 d
  cof : ∀ W ⊆ IsAbsExistsPred6 𝔥, W.Nonempty → MatrixLinearNs1254 M W (Δ ⊓ core_arithmetic_prop_of_tendsto_lem_2 W)
theorem IsCoreArithmeticExistsPred22 (S : AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯) (artin_galois_mem_lem_526 : Λ.FiniteIndex) : ∃ Λ₀ ≤ Λ, ∃ Δ, Pair S.matrix_linear_eq_lem_14106 M Λ₀ Δ := by
  let p := (MonoidHom.fst G (IsMultiplicativeSpectrumPoint g)).comp (polynomialRingsDef_1026 S.matrix_linear_eq_lem_14106).subtype
  let q := (MonoidHom.snd G (IsMultiplicativeSpectrumPoint g)).comp (polynomialRingsDef_1026 S.matrix_linear_eq_lem_14106).subtype
  have s := polynomial_rings_finite_lem_24 q _ (MatrixLinearNs2372.core_arithmetic_le_lem_1154 g M 𝒯 S.polynomial_rings_prop_lem_952).2.2.1
  have := S.fin
  have r : p.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ u => (S.rep γ u).elim fun δ v =>
    ⟨⟨(γ, δ), fun σ t => ⟨(v σ t).1, by rw [(v σ t).2, ← pow_mul, mul_comm]⟩⟩, rfl⟩
  have f1 : (((artin_galois_exists_of_submodule_lem g M).comap q).map p).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_ne_zero_trans (IsArtinGaloisLtPred2 p _ s) ((Subgroup.relIndex_top_right p.range).trans_ne r.index_ne_zero)⟩
  have f2 : (Λ ⊓ ((artin_galois_exists_of_submodule_lem g M).comap q).map p).normalCore.FiniteIndex := inferInstance
  have le := (Λ ⊓ ((artin_galois_exists_of_submodule_lem g M).comap q).map p).normalCore_le
  have := polynomial_rings_finite_lem_24 p _ f2
  have matrix_linear_le_lem_2210 : (((Λ ⊓ ((artin_galois_exists_of_submodule_lem g M).comap q).map p).normalCore.comap p ⊓ (artin_galois_exists_of_submodule_lem g M).comap q).map q) ≤ artin_galois_exists_of_submodule_lem g M :=
    fun _ ⟨_, u, e⟩ => e ▸ u.2
  refine ⟨_, le.trans inf_le_left, _, inferInstance, f2, matrix_linear_le_lem_2210, fun γ u => ?_, fun _ ⟨x, u, e⟩ => ⟨_, u.1, e ▸ x.2⟩,
    fun W hW ⟨τ, t⟩ => ⟨inf_le_left.trans matrix_linear_le_lem_2210, inf_le_right, ⟨?_⟩⟩⟩
  · obtain ⟨x, v, rfl⟩ := (le u).2
    exact ⟨_, ⟨x, ⟨u, v⟩, rfl⟩, x.2⟩
  · rw [Subgroup.inf_subgroupOf_right]
    exact Subgroup.relIndex_ne_zero_trans (IsArtinGaloisLtPred2 q _ inferInstance) fun z => (core_arithmetic_eq_lem_24590 S.polynomial_rings_prop_lem_952 W).fin.index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (K := q.range) (fun δ u => (S.sep δ u.1 τ (hW t) (hW ((u.2 τ (hW t).1).2 t))).elim
        fun γ v => ⟨⟨(γ, δ), v.2⟩, rfl⟩) z)

theorem det_exists_lem_46 (H : MatrixLinearNs698.PolynomialRingsNs2228) : IsDetNormMemPred g := fun γ _ h => (MatrixLinearNs698.det_norm_mem_lem H.ac γ h).2.2
theorem matrix_linear_exists_of_poly_lem (H : MatrixLinearNs698.PolynomialRingsNs2228) (l : ConvexMeasureCellNs8 g M 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ δ ∈ artin_galois_exists_of_submodule_lem g M, ∀ τ ∈ absDef_314 g, ∀ s : ℂ,
    matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction δ.1 τ) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ → s ^ (2 * e) = (den δ.1 τ).det ^ e := by
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 l
  refine ⟨e, e0, fun δ m τ t s hs => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 τ t)
  have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t
  simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hi) e1
theorem low (H : MatrixLinearNs698.PolynomialRingsNs2228) (l : ConvexMeasureCellNs8 g M 𝒯) : ∃ B : ℝ, ∀ τ ∈ absDef_314 g, 1 ≤ B * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2 * polynomial_rings_eq_lem_2 τ := by
  obtain ⟨-, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, constantZero, hB⟩ := MatrixLinearNs698.polynomial_rings_le_lem_608 (g := g) H.witt_subspace_eq_lem_3180 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨(1 + B) / δ ^ 2, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (H.val_mem_lem_44 g).2.1 c₁ c _ hc cc r
  obtain ⟨i, hi⟩ := (hD _ r).1
  have mvpoly_poly_eq_lem_1986 := pow_le_pow_left₀ δ0.le (hi.trans (norm_le_pi_norm _ i)) 2
  have polynomial_rings_eq_lem_4406 : polynomial_rings_eq_lem_2 (arithmeticAction γ.1 τ) * ‖(den γ.1 τ).det‖ = polynomial_rings_eq_lem_2 τ := (card_eq_lem_12 (det_exists_lem_46 H) ⊤).IsAbsExistsPred342 ⟨γ, trivial⟩ ⟨τ, t⟩
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := core_arithmetic_ne_zero_lem_14 r.1
  have core_arithmetic_le_lem_4402 := (hB _ r).2.2.1.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left r.1.2.det_pos.le
    (one_le_pow₀ (n := g) one_le_two)).trans_eq polynomial_rings_exists_lem_690.symm) constantZero.le)
  have val_fld_2500 : 1 ≤ (1 + B) * polynomial_rings_eq_lem_2 (arithmeticAction γ.1 τ) := by
    by_contra z
    have := mul_pos constantZero polynomial_rings_eq_lem_3516
    nlinarith
  rw [(H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t] at mvpoly_poly_eq_lem_1986
  rw [← polynomial_rings_eq_lem_4406, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact (one_mul _).ge.trans ((mul_le_mul val_fld_2500 mvpoly_poly_eq_lem_1986 (by positivity) (by positivity)).trans_eq (by ring))
theorem polynomial_rings_lt_lem_262 (H : MatrixLinearNs698.PolynomialRingsNs2228) (l : ConvexMeasureCellNs8 g M 𝒯) (le : Δ ≤ artin_galois_exists_of_submodule_lem g M) (h : MatrixLinearNs1340 Δ k f) :
    ∃ e b : ℕ, 0 < e ∧ NormStruct26 (absDef_314 g) Δ M b fun τ => f τ ^ e := by
  obtain ⟨e, e0, he⟩ := matrix_linear_exists_of_poly_lem H l
  obtain ⟨B, hB⟩ := low H l
  obtain ⟨C, hC⟩ := (h.pow e).bdd
  refine ⟨e, 2 * (k * e), e0, (h.pow e).artin_galois_prop_lem_1672, ?_, C * B ^ (k * e), fun τ t => ?_⟩
  · rintro τ t _ - s ⟨⟨δ, u, rfl⟩, v⟩
    rw [(h.pow e).inv δ u τ t, mul_comm k, ← mul_assoc, pow_mul s, he δ (le u) τ t s v, pow_mul]
  · have p := (core_arithmetic_ne_zero_lem_14 t).1
    have q := pos_of_mul_pos_left (one_pos.trans_le (hB τ t)) p.le
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k * e) (hB τ t))).trans ?_
    rw [mul_pow, mul_left_comm, mul_assoc, pow_mul _ 2, ← mul_pow B, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC τ t) (by positivity)
theorem tensor_liouville_le_lem_202 {W W' : Set (ArtinGaloisNs1088 g)} {Δ' : Subgroup (IsMultiplicativeSpectrumPoint g)} (h : NormStruct26 W Δ M k f) (s : W' ⊆ W) (le : Δ' ≤ Δ) :
    NormStruct26 W' Δ' M k f :=
  ⟨h.artin_galois_prop_lem_1672.mono fun _ u => s u, fun τ t τ' t' c ⟨⟨δ, u, e⟩, v⟩ => h.inv τ (s t) τ' (s t') c ⟨⟨δ, le u, e⟩, v⟩,
    h.bdd.imp fun _ u τ t => u τ (s t)⟩
theorem polynomial_rings_exists_lem_582 (H : MatrixLinearNs698.PolynomialRingsNs2228) (S : AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯) (P : Pair S.matrix_linear_eq_lem_14106 M Λ Δ) (h : NormStruct26 (absDef_314 g) Δ M k f)
    {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯) : ∃ n, 0 < n ∧ (fun τ => (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ * f τ) ^ n) ∈ forms 𝔥 a j w Λ := by
  obtain ⟨e, e0, he⟩ := matrix_linear_exists_of_poly_lem H S.polynomial_rings_prop_lem_952
  obtain ⟨st, -, -, -, -, -, -, artinGaloisDef_1592⟩ := H.a2 g M 𝒯 S.polynomial_rings_prop_lem_952
  have ch : NormStruct20 M (4 ^ g) (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T) := by
    convert artinGaloisDef_1592 _ _ (MatrixLinearNs698.mvpoly_poly_prod_mem_lem_6 S.polynomial_rings_prop_lem_952 hT) using 1
    funext τ
    simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]
  have v := matrix_linear_eq_lem_784 (core_arithmetic_eq_lem_316 subset_rfl ch) h
  obtain ⟨C, δ, n, C0, δ0, hs⟩ := MatrixLinearNs698.core_arithmetic_le_lem_104 H S (matrix_linear_eq_lem_13952 1)
  obtain ⟨K, hK⟩ := MatrixLinearNs698.exp_le_lem_480 δ0 (g * (4 ^ g + k))
  obtain ⟨C', hC'⟩ := h.bdd
  have polynomial_rings_lt_lem_158 := S.matrix_linear_eq_lem_14106.pos
  simp only [norm_one] at hs
  generalize 4 ^ g = N at v hs hK
  refine ⟨4 * (e * w), by positivity, 2 * (e * (N + k)), (v.artin_galois_prop_lem_1672.mono fun _ u => u.1).pow _, fun γ u τ t => ?_,
    ((C * C') ^ 4 * C ^ (N + k) * K) ^ (2 * (e * w)), 0, fun τ t _ _ => ?_⟩
  · obtain ⟨d, d1, d2⟩ := P.up γ u
    obtain ⟨s, -, hs⟩ := (st d).1 (P.le d1) τ t.1
    have e1 : a γ τ = arithmeticAction d.1 τ := (d2 τ t).1
    have e2 : j γ τ ^ 2 = (den d.1 τ).det ^ (2 * w) := (d2 τ t).2
    have matrix_linear_eq_lem_9940 : (s ^ (N + k)) ^ (4 * (e * w)) = j γ τ ^ (2 * (e * (N + k))) :=
      calc _ = (s ^ (2 * e)) ^ (2 * w * (N + k)) := by ring
        _ = _ := by rw [he d (P.le d1) τ t.1 s hs, pow_mul (j γ τ), e2]; ring
    rw [e1, v.inv τ t.1 _ (CoreArithmeticNs1006.polynomial_rings_mem_lem_578 d t.1) s ⟨⟨d, d1, rfl⟩, hs⟩, mul_pow, matrix_linear_eq_lem_9940]
  · obtain ⟨x, x0, -, h2, h3⟩ := hs τ t
    have p := det_lt_lem t
    have mvpoly_poly_eq_lem_1986 := pow_le_pow_left₀ (by positivity) (mul_le_mul (h2 T hT) (hC' τ t.1) (norm_nonneg _) (by positivity)) 4
    have polynomial_rings_eq_lem_4406 := pow_le_pow_left₀ (by positivity) h3 (N + k)
    have polynomial_rings_eq_lem_3516 : Real.exp (-(δ * x)) ^ 4 ≤ Real.exp (-(δ * x)) :=
      pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num)
    have polynomial_rings_exists_lem_690 : ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ * f τ‖ ^ 4 * (τ.map im).det ^ (N + k) ≤ (C * C') ^ 4 * C ^ (N + k) * K :=
      calc _ ≤ _ := norm_mul (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ) (f τ) ▸ mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (pow_pos p (N + k)).le
        _ = (C * C') ^ 4 * (Real.exp (-(δ * x)) ^ 4 * (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det) ^ (N + k)) := by ring
        _ ≤ (C * C') ^ 4 * (Real.exp (-(δ * x)) * (C * (1 + x) ^ g) ^ (N + k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406 (by positivity) (by positivity)) (by positivity)
        _ = (C * C') ^ 4 * C ^ (N + k) * (Real.exp (-(δ * x)) * (1 + x) ^ (g * (N + k))) := by
          rw [mul_pow C (_ ^ g), ← pow_mul]
          generalize (1 + x) ^ _ = z
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK x x0) (by positivity)
    rw [pow_zero, mul_one, norm_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) polynomial_rings_exists_lem_690 _)
    generalize ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ * f τ‖ = z
    ring

theorem polynomial_rings_eq_lem_4332 (hF : MvpolyPolyIdealStruct116) (H : MatrixLinearNs698.PolynomialRingsNs2228) (S : AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯) (P : Pair S.matrix_linear_eq_lem_14106 M Λ Δ) {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g}
    (hN : ArtinGaloisNs1668 𝔩 τ₀) (hW : submoduleAbsDef 𝔩 τ₀ ⊆ IsAbsExistsPred6 𝔥) : Subvariety (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) (IsAbsExistsPred10 a Λ (submoduleAbsDef 𝔩 τ₀)) := by
  have d := S.matrix_linear_eq_lem_14106
  have t₀ : τ₀ ∈ submoduleAbsDef 𝔩 τ₀ := (MatrixLinearNs2372.matrix_linear_mem_lem_1424 g 𝔩 τ₀ hN).1
  have matrixLinearDef_1370 := core_arithmetic_subset_lem_70 (core_arithmetic_eq_lem_18654 d Λ) hW
  refine ⟨closed_iff_lem.2 ⟨core_arithmetic_subset_lem_18 (core_arithmetic_eq_lem_18654 d Λ) hW, fun q hq n => by_contra fun z => n ?_⟩, ⟨_, matrixLinearDef_1370 t₀⟩,
    fun Y Z y z u => ?_⟩
  · have := P.fin
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id S.polynomial_rings_prop_lem_952
    obtain ⟨T, hT, hq'⟩ := bs.polynomial_rings_prop_of_mvpoly_poly_lem_412 q hq.1
    obtain ⟨k, f, f1, f2, linear_recurrence_eq_lem_228⟩ := sum_exists_lem_6 (det_exists_lem_46 H) Δ hq.1 ((finite_range fun c : G ⧸ Λ => a c.out⁻¹ q).inter_of_left
      {t | ∀ δ ∈ Δ, arithmeticAction δ.1 q ≠ t}) fun _ ⟨⟨c, e⟩, v⟩ => ⟨e ▸ (core_arithmetic_mem_lem_340 d _ hq).1, v⟩
    obtain ⟨e, b, e0, u⟩ := polynomial_rings_lt_lem_262 H S.polynomial_rings_prop_lem_952 P.le f1
    obtain ⟨s, s0, σ, hσ, hx⟩ := artinGaloisDef_14 hF S.polynomial_rings_prop_lem_952 hN (P.cof _ hW ⟨_, t₀⟩) (fun _ : Unit => b) (fun _ τ => f τ ^ e)
      (fun _ => tensor_liouville_le_lem_202 u (fun _ v => v.1) inf_le_left) (Sum.elim (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M q) fun _ => f q ^ e) (fun R hR => by
        set B : MatrixLinearNs1568 g M ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => b
        set U : MatrixLinearNs1568 g M ⊕ Unit → ArtinGaloisNs1088 g → ℂ := Sum.elim (fun i τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) fun _ τ => f τ ^ e
        have hU : ∀ i, NormStruct26 (absDef_314 g) Δ M (B i) (U i) := by
          rintro (i | i)
          exacts [core_arithmetic_eq_lem_316 subset_rfl (by
            simpa [B, U] using (H.a2 g M 𝒯 S.polynomial_rings_prop_lem_952).2.2.2.2.2.2.2 1 _ (MvPolynomial.isHomogeneous_X ℂ i)), u]
        have convexMeasureDef_642 : ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, poly_eq_lem_2 B U τ R = 0 := fun τ t => Polynomial.eq_zero_of_infinite_isRoot _
          ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs =>
            (matrix_linear_eq_of_mvpoly_poly_lem_430 B U τ R s).trans (hR _ ⟨s, hs, τ, t, fun _ => rfl⟩))
        have l1 : poly_eq_lem_2 B U q R = 0 := Polynomial.ext fun n => by_contra fun ne => by
          obtain ⟨m, m0, k', F⟩ := polynomial_rings_exists_lem_582 H S P (coeff_eq_of_mvpoly_poly_lem_264 hU R n) hT
          refine z ⟨_, ⟨k', F⟩, pow_ne_zero _ (mul_ne_zero hq' ne), ?_⟩
          rintro _ ⟨γ, v, τ, t, rfl⟩
          refine (F.inv γ v τ (hW t)).trans ?_
          rw [convexMeasureDef_642 τ t, Polynomial.coeff_zero, mul_zero, zero_pow m0.ne', mul_zero]
        have sqrtNormIntegralDef := matrix_linear_eq_of_mvpoly_poly_lem_430 B U q R 1
        rw [l1, Polynomial.eval_zero, show (fun i => 1 ^ B i * U i q) = Sum.elim (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M q) fun _ => f q ^ e from
          funext (by rintro (i | i) <;> simp [U])] at sqrtNormIntegralDef
        exact sqrtNormIntegralDef.symm) ⟨T, hT, hq'⟩
    have m := hW hσ
    have linear_recurrence_eq_lem_836 : f σ ≠ 0 := fun v => pow_ne_zero e f2 ((hx (.inr ())).trans (by simp [v, e0.ne']))
    obtain ⟨δ, h_step_hyp_59176, abelianHeightsDef_210⟩ := bs.sep σ hσ.1 q hq.1 ⟨s, s0, funext fun i => by simpa using hx (.inl i)⟩
    obtain ⟨γ, -, h_step_hyp_49720⟩ := S.sep δ h_step_hyp_59176 σ m (abelianHeightsDef_210 ▸ hq)
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul Λ γ
    have e1 : a (γ : G ⧸ Λ).out⁻¹ q = a r.1⁻¹ σ := by
      rw [hr, abelianHeightsDef_210, ← (h_step_hyp_49720 σ m).1, ← core_arithmetic_eq_lem_12912 d _ _ m, _root_.mul_inv_rev, inv_mul_cancel_right]
    obtain ⟨β, h_le_hyp_11092, h_le_hyp_1686⟩ := P.up _ (inv_mem r.2)
    by_contra n
    refine mul_ne_zero (pow_ne_zero k (artin_galois_ne_zero_of_matrix_det_lem β hσ.1)) linear_recurrence_eq_lem_836 ((f1.inv β h_le_hyp_11092 σ hσ.1).symm.trans
      (linear_recurrence_eq_lem_228 _ ⟨⟨γ, e1.trans (h_le_hyp_1686 σ m).1⟩, fun δ' v e' => n ?_⟩))
    obtain ⟨γ', v1, v2⟩ := P.deriv_norm_integral_le_lem_2 δ' v
    exact ⟨γ'⁻¹ * r.1⁻¹, mul_mem (inv_mem v1) (inv_mem r.2), σ, hσ, by
      rw [core_arithmetic_eq_lem_12912 d _ _ m, ((h_le_hyp_1686 σ m).1.trans e'.symm).trans (v2 q hq).1.symm, det_eq_lem_222 d _ hq]⟩
  · have k : ∀ Y, Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) Y → ¬ IsAbsExistsPred10 a Λ (submoduleAbsDef 𝔩 τ₀) ⊆ Y → ∃ f, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) f ∧
        (∃ x ∈ submoduleAbsDef 𝔩 τ₀, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y y n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, linear_recurrence_eq_lem_228⟩ := (closed_iff_lem.1 y).2 x (hW t) fun c => n (core_arithmetic_exists_lem_890 d y γ v x c)
      exact ⟨f, f1.holo, ⟨x, t, f2⟩, linear_recurrence_eq_lem_228⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, linear_recurrence_eq_lem_228⟩ := k Y y fun c => n (.inl c)
    obtain ⟨f', h_log_le_hyp_674, ⟨x', t', h_log_le_hyp_206⟩, h_log_le_hyp_36⟩ := k Z z fun c => n (.inr c)
    obtain ⟨D, Φ, c⟩ := MatrixLinearNs2372.matrix_linear_eq_lem_1338 g 𝔩 τ₀ hN
    obtain ⟨p, hp, rfl⟩ := c.IsAbsExistsPred156.ge t
    obtain ⟨p', hp', rfl⟩ := c.IsAbsExistsPred156.ge t'
    exact ((MatrixLinearNs2372.convex_measure_eq_zero_lem_822 _ D _ c.op c.conv (diff_on_diff_eq_lem_20 c (u := f) (f1.mono fun _ v => hW v))).2 _
      (diff_on_diff_eq_lem_20 c (u := f') (h_log_le_hyp_674.mono fun _ v => hW v)) fun x v => mul_eq_zero.2
        ((u (matrixLinearDef_1370 (c.IsAbsExistsPred156.le ⟨x, v, rfl⟩))).imp (linear_recurrence_eq_lem_228 _) (h_log_le_hyp_36 _))).elim (fun v => f2 (v p hp)) fun v => h_log_le_hyp_206 (v p' hp')

end CoreArithmeticNs192.PolynomialRingsNs1144
