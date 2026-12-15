import Proofs.MatrixLinear.OptimalSubvarietiesLogCardSum
import Proofs.MatrixLinear.OptimalSubvarietiesSumLeCard
import Proofs.MatrixLinear.CMatrixLinear412
import Proofs.MatrixLinear.MatrixLinearNs1036MatrixLinearNs2040
import Proofs.MatrixLinear.CoreArithmeticNs104CardExists80

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1036
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric MvPolynomial OptimalSubvarieties.N
open ArtinGaloisNs298 (IsAbsLePred72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : Sub r}

abbrev derivCoeffNatDegDef (n : ℕ) := (artinGaloisDef_1040 n × artinGaloisDef_1040 n) × artinGaloisDef_1040 n × artinGaloisDef_1040 n
def box (n Y : ℕ) : Finset (derivCoeffNatDegDef n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Y) Y
def matrix_linear_prop_of_mvpoly_poly_lem_2 (H : derivCoeffNatDegDef (g + r) → ℤ) : Set (ArtinGaloisNs1088 (g + r)) := {T ∈ absDef_574 g r | matrixLinearDef_1292 T ∈ matrix_linear_eq_lem_14106 fun x => (H x : ℂ)}
def IsSubmoduleAbsExistsPred36 (g r e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, IsAbsLePred72 T → ConvexMeasureNs1540 𝔥 T → MatrixLinearNs466 𝔥 N →
  ∃ h : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → AbelianHeightsNs14 (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    core_arithmetic_le_lem 𝔥 = Submodule.span ℂ (Set.range fun k => toC (combinatoricsGraphDef_32 (h k)))
def MvpolyPolyCardStruct70 (g r M δ K : ℕ) : Prop := ∀ (L β : Type) (S : Finset (ArtinGaloisNs1088 (g + r))) (f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ)
  (Q : L → MvPolynomial (Empty ⊕ EuclideanPlaneR2 (g + r)) ℂ), (∀ k, CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ δ (f k)) → (∀ l, (Q l).totalDegree ≤ δ) →
  (∀ p ∈ S, IsAbsLePred72 p ∧ (∀ k, eval (co M p) (f k) = 0) ∧ ∀ d l, eval (Sum.elim d (matrix_linear_eq_lem_166 p)) (Q l) = 0) → K < S.card →
  ∃ p ∈ S, ∃ T : ℂ → ArtinGaloisNs1088 (g + r), IsTensorLiouvilleMemPred8 T ∧ T 0 = p ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∃ d, ∀ l, eval (Sum.elim d (matrix_linear_eq_lem_166 (T t))) (Q l) = 0
theorem val_iff_lem_12 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) : OptimalSubvarieties.B.CoreArithmeticNs104 :=
  ⟨G.f.val_fld_4024, G.f.val_fld_3636, G.f.val_fld_578, l.val_fld_388, l.val_fld_346, l.val_fld_1226, l.val_fld_5166, b.val_fld_3134, b.hB1, b.val_fld_5592⟩

section
variable (D : TensorLiouvilleNs16 g r M 𝔲) {w δ : ℕ} (c₀ : Fin D.n) (j : Fin w → Fin D.n) (s : Fin w → ℂ) (Z : CoreArithmeticStepNs2 g r M 𝔲)
def matrix_norm_sum_eq_lem : Set (ArtinGaloisNs1088 (g + r)) := {T ∈ Z.CoreArithmeticNs16 ∩ Z.Z | D.θ T c₀ ≠ 0 ∧ F.linear_recurrence_le_lem D.θ c₀ T ∘ j = s}
variable (d1 : ∀ i, (D.α i).degree ≤ δ) (d2 : ∀ i, (Z.β' i).degree ≤ δ)
include d1 d2
theorem polynomial_rings_eq_lem_1588 : ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ) (u : β' → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ (∀ k, ∃ n, (u k).IsHomogeneous n) ∧ ∀ T ∈ absDef_574 g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ T ∈ matrix_norm_sum_eq_lem D c₀ j s Z := by
  refine ⟨_, _, inferInstance, Sum.elim (fun i => monomial (D.α (j i)) 1 - C (s i) * monomial (D.α c₀) 1)
    fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, Sum.elim (fun _ : Unit => monomial (D.α c₀) 1)
    (Sum.elim (fun i => monomial (Z.β i) 1) fun i => monomial (Z.β' i) 1), ?_, ?_, fun T hT => ?_⟩
  · rintro (i | i)
    exacts [⟨_, d1 c₀, (isHomogeneous_monomial 1 (D.hom (j i) c₀).1).sub ((isHomogeneous_monomial 1 rfl).C_mul _)⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  · rintro (i | i | i) <;> exact ⟨_, isHomogeneous_monomial 1 rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, OptimalSubvarieties.C.supp_iff_lem_56, one_mul, sub_eq_zero]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨⟨⟨hT, fun i => ⟨polynomial_rings_le_lem_1128 i, polynomial_rings_le_lem_1056 i⟩⟩, hT, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩, fun ⟨⟨a1, a2⟩, a3, polynomial_rings_le_lem_1128⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun polynomial_rings_le_lem_1128 i),
      congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1, fun i => (a1.2 i).2⟩⟩
theorem MvpolyPolyStruct410 (X : OptimalSubvarieties.B.CoreArithmeticNs104) (hM : 0 < M) (h2 : 2 ∣ M) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) :
    ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ) (u : β' → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ ∀ T ∈ absDef_574 g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ arithmeticAction γ.1 T ∈ matrix_norm_sum_eq_lem D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := polynomial_rings_eq_lem_1588 D c₀ j s Z d1 d2
  choose n n1 polynomial_rings_not_lem_24 using a1
  choose m log_sum_prod_exists_lem using a2
  choose f' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun k => X.mvpoly_poly_iff_lem_80 hM h2 h (polynomial_rings_not_lem_24 k)
  choose u' _ polynomial_rings_eq_lem_3516 using fun k => X.mvpoly_poly_iff_lem_80 hM h2 h (log_sum_prod_exists_lem k)
  exact ⟨β, β', i, f', u', fun k => ⟨_, n1 k, mvpoly_poly_eq_lem_1986 k⟩, fun T hT => (and_congr (forall_congr' fun k => polynomial_rings_eq_lem_4406 k T hT)
    (forall_congr' fun k => (polynomial_rings_eq_lem_3516 k T hT).not)).trans (a3 _ (X.polynomial_rings_mem_lem_578 h hT))⟩
variable {D c₀ j s Z}
theorem matrix_linear_mem_lem_2676 {T T' : ArtinGaloisNs1088 (g + r)} (h : T ∈ matrix_norm_sum_eq_lem D c₀ j s Z) (h' : T' ∈ absDef_574 g r) (p : ConvexMeasureNs1122 (co M T) (co M T')) :
    T' ∈ matrix_norm_sum_eq_lem D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := polynomial_rings_eq_lem_1588 D c₀ j s Z d1 d2
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (a3 T h.1.1.1).2 h
  refine (a3 T' h').1 ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, -, e⟩ := a1 k
    exact (convex_measure_eq_zero_lem_1000 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).2 (mvpoly_poly_eq_lem_1986 k)
  · obtain ⟨n, e⟩ := a2 k
    exact _root_.mt (convex_measure_eq_zero_lem_1000 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).1 (polynomial_rings_eq_lem_4406 k)
theorem matrix_linear_prop_of_abs_lem_14 (b : IsFinrankExistsPred178) {c : ℝ} {𝒯} (hg : CoreArithmeticNs3170 g M c 𝒯) {S : Set (ArtinGaloisNs1088 (g + r))}
    (hc : (F.linear_recurrence_le_lem D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.linear_recurrence_le_lem D.θ c₀ τ ∘ j = s}).Countable) : (S ∩ matrix_norm_sum_eq_lem D c₀ j s Z).Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ matrix_norm_sum_eq_lem D c₀ j s Z | F.linear_recurrence_le_lem D.θ c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨F.linear_recurrence_le_lem D.θ c₀ T, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ matrix_norm_sum_eq_lem D c₀ j s Z | F.linear_recurrence_le_lem D.θ c₀ T = x} with e | ⟨T₁, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have : Countable (AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine ((Set.countable_univ (α := IsMultiplicativeSpectrumPoint (g + r))).image2 ((b.val_fld_2866 g r M c 𝒯 hg 𝔲 D).2 Z T₁ a1.1.1).2.1
    fun γ T => arithmeticAction γ.1 T).mono fun T ⟨a2, e⟩ => ?_
  obtain ⟨γ, mvpoly_poly_eq_lem_1986, T', polynomial_rings_eq_lem_4406, rfl⟩ := (D.sep T₁ a1.1.1.1 T a2.1.1.1).1 ⟨D.θ T c₀ / D.θ T₁ c₀, div_ne_zero a2.2.1 a1.2.1,
    funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [F.linear_recurrence_le_lem, Pi.smul_apply, smul_eq_mul, TensorLiouvilleNs16.θ]; ring)⟩
  exact ⟨γ, trivial, T', ⟨polynomial_rings_eq_lem_4406, (matrix_linear_mem_lem_2676 d1 d2 a2 polynomial_rings_eq_lem_4406.1
    (matrix_linear_eq_lem_3008 ((((b.val_fld_5832 g r M c 𝒯 hg).mem _).1 mvpoly_poly_eq_lem_1986).2 T' polynomial_rings_eq_lem_4406.1))).1.2⟩, rfl⟩
end

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯)
  {e N : ℕ} (ms : IsSubmoduleAbsExistsPred36 g r e) {Γ : Finset (IsMultiplicativeSpectrumPoint (g + r))} (hΓ : ∀ γ, MatrixLinearNs1276 γ → ∃ γ' ∈ Γ, MatrixLinearNs1276 γ' ∧ γ'⁻¹ * γ ∈ artin_galois_eq_lem_4852 g r M)
  (D : TensorLiouvilleNs16 g r M 𝔲)
include G l b combinatoricsGraphDef_88 hg ms hΓ
theorem norm_integral_eq_of_measurable_lem {S : Set (ArtinGaloisNs1088 (g + r))} (h : D.CoreArithmeticNs2664 S N) {q : ArtinGaloisNs1088 (g + r)} (hq : q ∈ S) : ∃ δ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y,
    MatrixLinearNs1276 δ ∧ IsAbsLePred72 y ∧ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 H ∧ ComplexAnalyticNs60 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (matrix_linear_eq_lem_14106 fun x => (H x : ℂ)) ∧
      ConvexMeasureNs1122 (co M q) (co M (arithmeticAction δ⁻¹.1 y)) ∧ S = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (arithmeticAction δ⁻¹.1 '' matrix_linear_prop_of_mvpoly_poly_lem_2 H) := by
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M c 𝒯 hg
  obtain ⟨𝔥, T, a₀, z, rfl⟩ := h
  obtain ⟨ε, e1, x, hx, rfl⟩ := hq
  have a := a₀.artin_galois_iff_lem_678.1 hx
  rw [← a₀.closed_eq_lem_28 a]
  obtain ⟨γ, hγ, red⟩ := OptimalSubvarieties.ArtinGaloisNs1838.abs_le_lem_1750 G.f.val_fld_4024 l.val_fld_388 l.val_fld_346 l.val_fld_1226 combinatoricsGraphDef_88 a.1
  obtain ⟨h_step_hyp_41076, val_lt_lem_128⟩ := matrix_linear_exists_lem_996 G γ 𝔥
  obtain ⟨t1, -, t⟩ := matrix_linear_dvd_lem_14 G l hγ val_lt_lem_128
  obtain ⟨δ, hδ, i, m⟩ := hΓ γ hγ
  have a' := (t x a.1).2.1 a
  obtain ⟨h, h1, h2⟩ := ms _ _ N red a' (t1 N z)
  have dt : matrix_linear_eq_lem_14106 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = core_arithmetic_le_lem h_step_hyp_41076 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  have matrixLinearDef_510 : matrix_linear_prop_of_mvpoly_poly_lem_2 (fun x => h x.1 x.2.1 x.2.2) = arithmeticAction γ.1 '' submoduleAbsDef 𝔥 x := by
    rw [(t x a.1).2.2.1, matrix_linear_prop_of_mvpoly_poly_lem_2, dt]
    exact Set.ext fun y => ⟨fun b => a'.artin_galois_iff_lem_678.2 ⟨b.1, a'.2.1, b.2⟩, fun b => ⟨b.1, (a'.artin_galois_iff_lem_678.1 b).2.2⟩⟩
  refine ⟨δ, hδ, fun x => h x.1 x.2.1 x.2.2, Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1 (by
    exact_mod_cast h1 x.1 x.2.1 x.2.2)), arithmeticAction γ.1 x, i, red, matrixLinearDef_510.ge ⟨x, matrix_linear_mem_lem_1500 _ a.1, rfl⟩, dt ▸ matrix_linear_prop_lem_1892 l _ a', ?_, ?_⟩
  · rw [← core_arithmetic_eq_lem_24950 G l hγ (matrix_linear_eq_lem_3084 l i) a.1]
    exact OptimalSubvarieties.C.matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 (((coreArithmeticDef_2492.mem _).1 e1).2 x a.1)) (((coreArithmeticDef_2492.mem _).1 m).2 x a.1)
  · rw [matrixLinearDef_510, Set.image_image, Set.image_congr fun y (h : y ∈ submoduleAbsDef 𝔥 x) => (core_arithmetic_eq_lem_24950 G l hγ (matrix_linear_eq_lem_3084 l i) h.1).symm]
    symm
    refine Set.Subset.antisymm (OptimalSubvarieties.C.matrix_linear_eq_lem_8302 G l (fun _ h => h.1) ?_) (OptimalSubvarieties.C.matrix_linear_eq_lem_8302 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (matrix_linear_eq_lem_4446 G l (tensor_liouville_eq_lem_816 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l m) hy.1]

theorem card_ncard_abs_le_lem_2 (N : ℕ) : {S | D.PolynomialRingsNs272 S ∧ D.CoreArithmeticNs2664 S N}.ncard ≤ Γ.card * (box (g + r) ((N + 2) ^ e)).card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (arithmeticAction x.1⁻¹.1 '' matrix_linear_prop_of_mvpoly_poly_lem_2 x.2))))
  obtain ⟨𝔥, T, a, -, e⟩ := id h.2
  obtain ⟨δ, a1, H, a2, -, -, -, -, -, -, a3⟩ := norm_integral_eq_of_measurable_lem G l b combinatoricsGraphDef_88 hg ms hΓ D h.2 (e.ge (artin_galois_mem_lem_1248 _ (matrix_linear_mem_lem_1500 _ a.1)))
  exact Finset.mem_image.2 ⟨(δ, H), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem card_le_of_deg_abs_lem {δ K w : ℕ} (card_le_of_mvpoly_poly_lem_20 : MvpolyPolyCardStruct70 g r M δ K) (d1 : ∀ i, (D.α i).degree ≤ δ) (d3 : (4 * ((g + r) * (g + r)) + 1) * 2 ≤ δ)
    {S : Set (ArtinGaloisNs1088 (g + r))} (cl : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 S) (h : D.CoreArithmeticNs2664 S N) (c₀ : Fin D.n) (j : Fin w → Fin D.n)
    (s : Fin w → ℂ) (hc : (F.linear_recurrence_le_lem D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.linear_recurrence_le_lem D.θ c₀ τ ∘ j = s}).Countable)
    (Q : Finset (ArtinGaloisNs1088 (g + r))) (h1 : ∀ p ∈ Q, p ∈ S ∧ D.θ p c₀ ≠ 0 ∧ F.linear_recurrence_le_lem D.θ c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, ConvexMeasureNs1122 (D.θ p) (D.θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs1568 g M) * (Γ.card * (box (g + r) ((N + 2) ^ e)).card)) := by
  classical
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M c 𝒯 hg
  choose Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using OptimalSubvarieties.C.deg_ne_zero_lem (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree ≤ δ := fun o i => (matrix_linear_mem_lem_1776 o i).trans_le (by omega)
  obtain ⟨n, hn⟩ := OptimalSubvarieties.C.deg_abs_exists_lem D
  have key : ∀ p : Q, ∃ o, ∃ γ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y, MatrixLinearNs1276 γ ∧ IsAbsLePred72 y ∧ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 H ∧
      ComplexAnalyticNs60 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (matrix_linear_eq_lem_14106 fun x => (H x : ℂ)) ∧ S = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (arithmeticAction γ⁻¹.1 '' matrix_linear_prop_of_mvpoly_poly_lem_2 H) ∧
      arithmeticAction γ⁻¹.1 y ∈ matrix_norm_sum_eq_lem D c₀ j s (Z o) ∧ ConvexMeasureNs1122 (D.θ p) (D.θ (arithmeticAction γ⁻¹.1 y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := artin_galois_subset_lem_16 cl a1
    choose o ho using (coreArithmeticDef_2492.off p m).2
    obtain ⟨polynomial_rings_eq_lem_3516, -, -, _, -, polynomial_rings_exists_lem_690⟩ := (b.val_fld_2866 g r M c 𝒯 hg 𝔲 D).2 _ p (matrix_linear_ne_zero_lem_38 o p m ho)
    obtain ⟨-, -, -, polynomial_rings_not_lem_24⟩ := ((l.val_fld_3830 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ q ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) p, q ∈ (Z o).Z :=
      ⟨_, polynomial_rings_not_lem_24.ge ⟨_, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m).1, rfl⟩, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m).2⟩
    have matrix_linear_eq_lem_11610 : ConvexMeasureNs1122 (D.θ p) (D.θ q) := (D.sep p m q witt_subspace_eq_lem_336.1).2 (artin_galois_mem_lem_1248 _ witt_subspace_eq_lem_336)
    obtain ⟨γ, hγ, H, hH, y, i, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := norm_integral_eq_of_measurable_lem G l b combinatoricsGraphDef_88 hg ms hΓ D h (witt_subspace_mem_lem_272 cl a1 witt_subspace_eq_lem_336.1 matrix_linear_eq_lem_11610)
    refine ⟨o, γ, hγ, H, hH, y, i, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, h_eventually_hyp_96, matrix_linear_mem_lem_2676 d1 (d2 o) ⟨⟨polynomial_rings_eq_lem_3516 witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, ?_⟩ (polynomial_rings_mem_lem_578 G l (matrix_linear_eq_lem_3084 l i) core_arithmetic_le_lem_1694.1) IsWittSubspaceLtPred50,
      OptimalSubvarieties.C.matrix_linear_eq_lem_12252 matrix_linear_eq_lem_11610 (OptimalSubvarieties.C.matrix_linear_prop_of_deg_lem hn IsWittSubspaceLtPred50)⟩
    obtain ⟨t, t0, e⟩ := matrix_linear_eq_lem_11610
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, F.linear_recurrence_le_lem, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o γ linear_recurrence_eq_lem_486 H linear_recurrence_eq_lem_500 y linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem core_arithmetic_eq_lem_21820 core_arithmetic_eq_lem_17608 core_arithmetic_eq_lem_2572 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := complexAnalyticDef_96 r → MatrixLinearNs1568 g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, γ p, H p)) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨linear_recurrence_eq_lem_486 p, linear_recurrence_eq_lem_500 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ γ p = γ p₁ ∧ H p = H p₁ := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  obtain ⟨𝒬, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := core_arithmetic_le_of_matrix_zmod_lem p₁
  obtain ⟨β, β', _, f, u, f1, f2⟩ := MvpolyPolyStruct410 D c₀ j s (Z (o p₁)) d1 (d2 _) (val_iff_lem_12 G l b) hg.polynomial_rings_prop_lem_952.1
    (dvd_trans ⟨2, rfl⟩ hg.polynomial_rings_prop_lem_952.2.1) (matrix_linear_eq_lem_3084 l (linear_recurrence_eq_lem_320 p₁))
  have linear_recurrence_eq_lem_228 := fun p hp => (f2 _ (linear_recurrence_eq_lem_844 p).1).2 (by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact core_arithmetic_eq_lem_17608 p)
  obtain ⟨_, a, T, t1, t2, ⟨t, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, matrix_linear_eq_lem_12402⟩ := card_le_of_mvpoly_poly_lem_20 𝒬 β (U.image y) f Subtype.val (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun P => (witt_subspace_eq_lem_336 P.1 P.2).trans d3) (Finset.forall_mem_image.2 fun p hp => ⟨linear_recurrence_eq_lem_844 p, (linear_recurrence_eq_lem_228 p hp).1,
      fun d P => (core_arithmetic_exists_lem_182 d _ (linear_recurrence_eq_lem_844 p).1).2 (by rw [← (hU p hp).2.2]; exact (linear_recurrence_eq_lem_372 p).2) P.1 P.2⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (OptimalSubvarieties.C.matrix_linear_eq_lem_12252 (core_arithmetic_eq_lem_2572 p) (by
        rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact matrix_linear_eq_lem_3008 (core_arithmetic_eq_lem_2572 p'))))])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a
  refine matrix_linear_lt_lem_352 ((matrix_linear_mem_lem_2552 t1.1 ((matrix_linear_prop_of_abs_lem_14 d1 (d2 (o p₁)) b hg hc).image (arithmeticAction (γ p₁).1)) ?_ t matrix_linear_le_lem_2088).trans t2)
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k =>
    (mvpoly_poly_tot_deg_exists_lem_30 (artin_galois_eq_lem_3802 b t1 M) (u k) 0 (mem_ball_self one_pos)).continuousAt.eventually_ne (y := 0)
      (show eval (co M (T 0)) (u k) ≠ 0 by rw [t2]; exact (linear_recurrence_eq_lem_228 p hp).2 k)] with t a1 a2
  have m := t1.2 t a1
  obtain ⟨a3, d, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_12402 t a1
  have := matrix_linear_eq_lem_4446 G l (matrix_linear_eq_lem_3084 l (linear_recurrence_eq_lem_320 p₁)) m
  rw [inv_inv] at this
  exact ⟨_, ⟨(core_arithmetic_eq_lem_21820 p₁).ge (artin_galois_mem_lem_1248 _ ⟨_, ⟨m, (core_arithmetic_exists_lem_182 d _ m).1 fun P h => polynomial_rings_le_lem_1128 ⟨P, h⟩⟩, rfl⟩), (f2 _ m).1 ⟨a3, a2⟩⟩, this⟩

end OptimalSubvarieties.MatrixLinearNs1036
