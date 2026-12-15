import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.ArtinGalois.MatrixLinearNs352CoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs16MatrixEq668
import Proofs.PolynomialRings.PolynomialRingsNs1908PolynomialRingsEq
import Proofs.ArtinGalois.GArtinGalois2418
import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.MatrixLinear.JLt18
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102.ComplexAnalyticNs76
section
open PureShimura MvPolynomial TensorLiouvilleNs194 U.CoreArithmeticNs16
variable {n r M R R' : ℕ} {L : MatrixMatrixSumStruct n} {J J' : Fin n → ℝ} {θ : Fin r → MatrixLinearNs718 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem card_iff_lem_48 : MvpolyPolyStruct254 L J θ Λ R ζ ↔ IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (artin_galois_iff_lem_622 L).1 (c i), fun j f hf => e j f ((artin_galois_iff_lem_622 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (artin_galois_iff_lem_622 L).2 (e i), fun j f hf => g j f ((artin_galois_iff_lem_622 L).1 hf)⟩, p, q, s, t⟩⟩
theorem complex_analytic_iff_lem_44 : MvpolyPolyStruct254 L J θ (core_arithmetic_eq_of_matrix_lem_476 L J M) R ζ ↔ ArtinGaloisNs80 L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem mvpoly_poly_eq_lem_212 (h : MvpolyPolyStruct254 L J θ Λ R ζ) (l : R ≤ R') : MvpolyPolyStruct254 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, MatrixLinearNs466 R P → MatrixLinearNs466 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem complex_analytic_exists_lem_58 (m : J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (h : MvpolyPolyStruct254 L J θ Λ R ζ) : ∃ θ', MvpolyPolyStruct254 L J' θ' Λ R ζ ∧ cone_2 L J' θ' = cone_2 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') (fun _ => Λ) θ' 0 R ζ ∧
      artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') θ' = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) θ := by
    rw [← artin_galois_mem_lem_216 L m, ← artin_galois_eq_lem_982 L m]
    exact ⟨θ, card_iff_lem_48.1 h, rfl⟩
  exact ⟨θ', card_iff_lem_48.2 p, q⟩
theorem matrix_linear_eq_lem_13672 (m : J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (h : Pair L J Λ M R) : Pair L J' Λ M R := by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h
  obtain ⟨witt_fld, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_exists_lem_58 m b
  obtain ⟨θ', c1, c2⟩ := complex_analytic_exists_lem_58 m (complex_analytic_iff_lem_44.2 c)
  rw [artin_galois_eq_lem_1026 (artin_galois_mem_lem_216 L m)] at c1
  exact ⟨r, r', witt_fld, θ', g, ζ, Z, a, mvpoly_poly_eq_lem_1986, complex_analytic_iff_lem_44.1 c1, fun y u => by rw [polynomial_rings_eq_lem_4406, c2]; exact d y ((artin_galois_mem_lem_216 L m).ge u)⟩
theorem IsArtinGaloisLtPred2 {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩

end
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.CoreArithmeticNs1482 TensorLiouvilleNs194 U.CoreArithmeticNs16 MvPolynomial

theorem matrix_linear_le_lem_612 (R : ℕ) : R < A 1 R := lt_ack_right 6 R
theorem abelianHeightsDef_64 (R : ℕ) : R ≤ A 1 R := (lt_ack_right 6 R).le
attribute [local irreducible] A
theorem matrix_linear_eq_lem_12264 {n M R R' : ℕ} {L : MatrixMatrixSumStruct n} {J Λ} (h : Pair L J Λ M R) (l : R ≤ R') : Pair L J Λ M R' :=
  let ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h; ⟨r, r', Θ, θ, g, ζ, Z, a, mvpoly_poly_eq_lem_212 b l, complex_analytic_iff_lem_44.1 (mvpoly_poly_eq_lem_212 (complex_analytic_iff_lem_44.2 c) l), d⟩
section
variable {D : PolynomialRingsNs280} {M k r j N m c : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (matrixLinearDef_768 D.n)}
theorem triv (z : ContainsSpecialLinear c) : ConvexMeasureNs1758 D M (k * j) (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) (D.core_arithmetic_eq_of_matrix_lem_476 M) 0 ∧
    PolynomialRingsNs8 c (X (.inr none) : MvPolynomial (Fin r ⊕ Option (Fin 0)) ℂ) ∧ ArtinGaloisNs2824 (X (.inr none)) D (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) θ j :=
  ⟨⟨⟨fun _ a => a.elim0, fun _ _ => ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Function.injective_of_subsingleton _, le_rfl,
    fun _ h => iff_of_true h fun _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨(totalDegree_X _).trans_le (le_trans (by decide) z), fun μ => artin_galois_le_lem_174 z (by rw [coeff_X']; split_ifs <;> simp)⟩,
    fun _ _ _ _ _ _ => by simp [PolynomialRingsNs2102.ev], 0, fun _ _ => (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (zero_mul _).ge⟩
theorem matrix_linear_exists_lem_1324 (z : ContainsSpecialLinear c) (l : r + j + m ≤ c) (l' : k ≤ c) :
    ∃ n, k * (j + 1) + n ≤ A 1 c ∧ Nonempty (Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) r 0 := ⟨show r ≤ c by omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) j 0 := ⟨show j ≤ c by omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) m 0 := ⟨show m ≤ c by omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) k 0 := ⟨l'⟩
  exact ⟨Fintype.card ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)), polynomial_rings_le_of_abs_lem_2 z _, ⟨(Fintype.equivFin _).symm⟩⟩
variable (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k)
include M0 LinearRecurrenceNs110 B wt
theorem IsCoreArithmeticEqPred2 (polynomial_rings_eq_lem_3886 : mvpolyPolyDef_1148) (re : LinIndepAbsStruct) (finrankDef_12 : IsArtinGaloisExistsPred424) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (ideal_zmod_eventually_lem : 0 < j) (z : ContainsSpecialLinear c)
    (l : r + j + m ≤ c) (l' : k ≤ c) (matrix_exists_lem_224 : IsArtinGaloisEqPred1512 c (· ∈ ArtinGaloisNs2926 D.X θ)) {u : _ → Fin N → Fin m → ℂ} {q Φ} (p : PolynomialRingsNs8 c Φ)
    (c1 : ConvexMeasureNs1758 D M (k * j) u Γ q) (matrix_linear_eventually_lem_124 : ArtinGaloisNs2824 Φ D u θ j) : Pair D.L D.y₀ Γ M (A 20 (A 1 c)) := by
  obtain ⟨c2, p2, polynomial_rings_le_lem_1078⟩ := triv (D := D) (M := M) (k := k) (j := j) (θ := θ) z
  have complexAnalyticDef_134 : 65536 ≤ A 1 c := Nat.le_trans z (abelianHeightsDef_64 c)
  obtain ⟨ζ, finrankDef_12⟩ := finrankDef_12 (A 1 c) complexAnalyticDef_134
  have polynomial_rings_lt_lem_158 : 0 < k * (j + 1) := Nat.mul_pos wt.1 j.succ_pos
  obtain ⟨n₁, l₁, ⟨e₁⟩⟩ := matrix_linear_exists_lem_1324 (𝒯 := 𝒯) z l l'
  obtain ⟨n₂, l₂, ⟨e₂⟩⟩ := matrix_linear_exists_lem_1324 (𝒯 := 𝒯) (j := j) (m := 0) z (by omega) l'
  obtain ⟨Θ, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := @finrankDef_12 D Γ (c1.2.2.1.trans le) (k * (j + 1)) _ (_) (fun y => artinGaloisDef_98 𝒯 j (θ y) (u y q)) n₁ e₁ polynomial_rings_lt_lem_158 l₁
    (polynomial_rings_eq_lem_3886 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt one j N m u Γ q Φ c ideal_zmod_eventually_lem z l matrix_exists_lem_224 p c1 matrix_linear_eventually_lem_124)
    (re D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt one j N m u Γ q ideal_zmod_eventually_lem c1)
  obtain ⟨θ', combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := @finrankDef_12 D (D.core_arithmetic_eq_of_matrix_lem_476 M) le (k * (j + 1)) _ (_) (fun y => artinGaloisDef_98 𝒯 j (θ y) Fin.elim0) n₂ e₂ polynomial_rings_lt_lem_158 l₂
    (polynomial_rings_eq_lem_3886 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 _ c ideal_zmod_eventually_lem z (by omega) matrix_exists_lem_224 p2 c2 polynomial_rings_le_lem_1078)
    (re D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 ideal_zmod_eventually_lem c2)
  refine ⟨n₂, n₁, Θ, θ', e₁.symm ∘ Prod.map id (Sum.map id Fin.elim0) ∘ e₂, ζ, _, e₁.symm.injective.comp ((Function.injective_id.prodMap
    (Function.injective_id.sumMap (Function.injective_of_subsingleton _))).comp e₂.injective), matrix_linear_eq_lem_12938, complex_analytic_iff_lem_44.1 combinatoricsGraphDef_290,
    fun y u => ⟨combinatoricsGraphDef_634 y u, (polynomial_rings_prop_lem_1164 y u).trans (congrArg _ (funext fun x => funext fun i => ?_))⟩⟩
  simp only [Function.comp, Equiv.apply_symm_apply]
  obtain ⟨p, a | a⟩ := e₂ i
  exacts [rfl, a.elim0]
theorem polynomial_rings_iff_lem_290 (idealSubmoduleDef : IsArtinGaloisExistsPred236) (sh : IsArtinGaloisExistsPred272) {F : ℕ → ℕ} {R R' : ℕ} (Q : PolynomialRingsNs1402.CoreArithmeticNs842 F D R) (h : R ≤ R') (v : CoreArithmeticNs3740.ConvexMeasureCellNs8 D Γ R') (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M)
    (i0 : Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) ≠ 0) (z : ContainsSpecialLinear c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.deriv_eq_zero_lem D, ∃ (u : _ → Fin (Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M)) → Fin m → ℂ), ∃ o, ConvexMeasureNs1758 D M (k * j) u Γ o :=
  sh D M (k * j) _ Γ le LinearRecurrenceNs110 i0 (fun n f => Q.dim R' h Γ _ n f v)
    (idealSubmoduleDef D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (idealSubmoduleDef : IsArtinGaloisExistsPred236) (sh : IsArtinGaloisExistsPred272) (matrix_linear_le_lem_2338 : IsPolynomialRingsEventuallyPred22) (polynomial_rings_eq_lem_3886 : mvpolyPolyDef_1148) (re : LinIndepAbsStruct) (finrankDef_12 : IsArtinGaloisExistsPred424) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ} (b : ContainsSpecialLinear R)
    (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 a) (Q : PolynomialRingsNs1402.CoreArithmeticNs842 F D ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1)) (primeDef_258 : WittSubspaceNs16 D.L D.y₀ Γ R)
    (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) (polynomial_rings_not_lem_24 : k ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) (matrix_exists_lem_224 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 9) (· ∈ ArtinGaloisNs2926 D.X θ)) :
    Pair D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) M ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 99) := by
  obtain ⟨T, t1, t2⟩ := primeDef_258.2
  obtain ⟨i0, core_arithmetic_le_lem_4728⟩ := IsArtinGaloisLtPred2 (Λ := D.core_arithmetic_eq_of_matrix_lem_476 M) fun γ u => t2 γ (((PureShimura.L.card_abs_eq_lem_4 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 core_arithmetic_le_lem_4728
  have v := CoreArithmeticNs3740.J.polynomial_rings_prop_lem_952 (D := D) PureShimura.L.card_abs_eq_lem_4 M0
  rw [inf_eq_left.2 (le 3 LinearRecurrenceNs110)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.core_arithmetic_eq_of_matrix_lem_476 3) inf_le_right (le 3 LinearRecurrenceNs110)
  obtain ⟨j, coreArithmeticDef_1900⟩ : ∃ j, j = A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) := ⟨_, rfl⟩
  have ideal_zmod_eventually_lem : 0 < j := (Nat.zero_le _).trans_lt ((matrix_linear_le_lem_612 _).trans_eq coreArithmeticDef_1900.symm)
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) M 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) D.n 0 := ⟨l'⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) r 2 := ⟨n1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) k 2 := ⟨polynomial_rings_not_lem_24⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) j 3 := ⟨coreArithmeticDef_1900.le.trans (abs_sum_eq_lem_10 g b 2 1 le_rfl)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3 := absDef _ _ _
  obtain ⟨m, m1, u, q, IsNormLePred22⟩ := polynomial_rings_iff_lem_290 M0 LinearRecurrenceNs110 B wt idealSubmoduleDef sh Q (R' := (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3) (coreArithmeticDef_1832 g b).up ⟨inf_le_right.trans (le 3 LinearRecurrenceNs110),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (core_arithmetic_le_lem_4728.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 2) (absDef _ _ _) n1 polynomial_rings_not_lem_24 coreArithmeticDef_1900.ge
  generalize (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M).relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) = N at u q IsNormLePred22 core_arithmetic_le_lem_4728
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) N 0 := ⟨core_arithmetic_le_lem_4728.trans t1⟩
  have a2 : (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 4 * (k * j + 1) ^ D.n ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 9 := absDef _ _ _
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((coreArithmeticDef_1832 g b).computable_eq_lem_30 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 12 := absDef _ _ _
  have polynomial_rings_le_lem_1128 : r + j + m ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15 := absDef _ _ _
  have polynomial_rings_le_lem_1056 : F ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 12 := ((coreArithmeticDef_1832 g b).computable_eq_lem_30 1).ge.trans (coreArithmeticDef_1832 g b).up
  obtain ⟨Φ, u', q', p1, c1, matrix_linear_eventually_lem_124⟩ := matrix_linear_le_lem_2338 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt j N m u _ q _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 12) a3
    (PolynomialRingsNs1402.core_arithmetic_le_lem_6114 (Q.gen _ le_rfl M ⟨M0, LinearRecurrenceNs110, absDef _ _ _⟩) polynomial_rings_le_lem_1056) (P.matrix_linear_eq_lem_5486 matrix_exists_lem_224 (coreArithmeticDef_1832 g b).up) IsNormLePred22
  have e : A 20 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 12) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15 := (abs_sum_eq_lem_10 g b 12 3 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have e' : A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 16 := (abs_sum_eq_lem_10 g b 15 1 le_rfl).trans (coreArithmeticDef_1832 g b).up
  exact matrix_linear_eq_lem_12264 (IsCoreArithmeticEqPred2 M0 LinearRecurrenceNs110 B wt polynomial_rings_eq_lem_3886 re finrankDef_12 one (le 1 (one_dvd M)) ideal_zmod_eventually_lem ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) polynomial_rings_le_lem_1128 (absDef _ _ _) (P.matrix_linear_eq_lem_5486 matrix_exists_lem_224 (coreArithmeticDef_1832 g b).up)
    ⟨p1.1.trans e, fun μ => artin_galois_le_lem_3056 (p1.2 μ) e⟩ c1 matrix_linear_eventually_lem_124) ((abs_sum_eq_lem_10 g b 16 3 e').trans (coreArithmeticDef_1832 g b).up)
end
theorem mvpoly_poly_eq_lem_28 : IsComplexAnalyticEqPred332 := fun idealSubmoduleDef sh matrix_linear_le_lem_2338 polynomial_rings_eq_lem_3886 re finrankDef_12 F ok al n L J M s m sl M0 LinearRecurrenceNs110 l Γ primeDef_258 => by
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i := fun i => le_self_add.trans ((coreArithmeticDef_1832 g b).up (Nat.zero_le i))
  have matrix_linear_exists_lem_1100 : ∀ i, ConvexMeasurePermNs L ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ok.sumDef_200 n L _ b (matrix_linear_exists_lem_1100 0) J m
  rw [← artin_galois_eq_lem_1026 (artin_galois_mem_lem_216 L mvpolyPolyDef_950)]
  refine matrix_linear_eq_lem_13672 mvpolyPolyDef_950 ?_
  replace primeDef_258 : WittSubspaceNs16 L J' Γ s := by
    unfold WittSubspaceNs16 at primeDef_258 ⊢
    rwa [mvpoly_poly_eq_lem_2572 (artin_galois_mem_lem_216 L mvpolyPolyDef_950)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ mvpolyPolyDef_950⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : ArtinGaloisNs818 D ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨(coreArithmeticDef_1832 g b).abs_lt_lem_418 1, matrix_linear_exists_lem_1100 1, core_arithmetic_eq_lem_9840⟩
  have lv : ConvexMeasureSitesNs M ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨M0, LinearRecurrenceNs110, l.trans (o 1)⟩
  obtain ⟨S, N, core_arithmetic_le_lem_4224⟩ := artin_galois_exists_lem_848 ok.finrankDef_12
  have e2 := (coreArithmeticDef_1832 g b).computable_eq_lem_30 1
  have u0 : artinGaloisDef_144 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2 := (ok.matrixLinearDef_1292.1.linear_recurrence_eq_lem_96 _).trans e2.ge
  obtain ⟨n1, ⟨k, polynomial_rings_not_lem_24, -, linear_recurrence_eq_lem_476, polynomial_rings_iff_lem_218, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.artin_galois_exists_lem_744 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.matrixLinearDef_1292 D D α 0 M M _ sd sd lv lv a1 (fun _ => artin_galois_le_lem_174 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have matrix_exists_lem_224 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 9) (· ∈ ArtinGaloisNs2926 D.X ((S.C D).θ M)) := P.matrix_linear_eq_lem_5486 ((((CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g b) (P.matrix_linear_eq_lem_5486 gp u0)).comp _
    (fun x => (x, x)) _).polynomial_rings_eq_lem_78 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((coreArithmeticDef_1832 g b).up (by decide))
  have B := ((S.C D).base M M0 LinearRecurrenceNs110).1
  have artinGaloisDef_260 := fun γ => ((PureShimura.L.card_abs_eq_lem_4 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 a := fun a d γ u =>
    ((PureShimura.L.card_abs_eq_lem_4 D a).1 γ).2 ⟨(artinGaloisDef_260 γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((artinGaloisDef_260 γ u).2 i j)⟩
  have wt : AbelianHeightsNs16.ConvexMeasureNs1494 D M ((S.C D).θ M) k := ⟨linear_recurrence_eq_lem_476, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 (PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 p).1 e, fun γ u y v => by
    rw [e y v, e _ ((artinGaloisDef_260 γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 p).2 γ u y v⟩⟩⟩
  exact matrix_linear_eq_lem_12264 (mid M0 LinearRecurrenceNs110 B wt idealSubmoduleDef sh matrix_linear_le_lem_2338 polynomial_rings_eq_lem_3886 re finrankDef_12 g b one le (al D _ sd).1 ⟨primeDef_258.1, primeDef_258.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩ (l.trans (o 0))
    (matrix_linear_exists_lem_1100 0).1 (n1.trans u0) (polynomial_rings_not_lem_24.trans u0) matrix_exists_lem_224) (G.artin_galois_le_lem_3654 g ok.matrixLinearDef_1292.2 s b)

end PureShimuraBounds.PolynomialRingsNs2102.ComplexAnalyticNs76
