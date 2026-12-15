import Proofs.MatrixLinear.MAbsLe158
import Proofs.MatrixLinear.MCoreArithmetic8

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs646
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.MatrixLinearNs832.Q (card_sum_le_lem_134)
open PureShimura.LT.A (B)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_linear_eq_of_matrix_lem_974 CoreArithmeticNs3214)
open PureShimura.CoreArithmeticNs3762 (IsFinrankEqZeroPred coeff_deg_sum_mem_lem)
open PureShimura.Top.MatrixLinearNs2288 (matrix_linear_eq_zero_of_inj_lem_4)
variable {Φ : ℕ → ℕ} {S : WittSubspaceNs1120}
theorem matrix_linear_mem_lem_2810 {n : ℕ} {L : MatrixMatrixSumStruct n} {s t : Set (IsPolynomialRingsEqPred490 n ℚ)} {V : MatrixLinearNs1520 n} (h : ∀ x ∈ s, ∀ y ∈ t, ad L ℚ x *ᵥ y ∈ V) {x y} (a : x ∈ Submodule.span ℚ s)
    (b : y ∈ Submodule.span ℚ t) : ad L ℚ x *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap (ad L ℚ x).mulVecLin)).2 (fun y b => Set.mem_of_eq_of_mem (s := V) (matrix_eq_lem_1910 (L := L) x y) (V.neg_mem
    ((Submodule.span_le (p := V.comap (ad L ℚ y).mulVecLin)).2 (fun x c => Set.mem_of_eq_of_mem (s := V) (matrix_eq_lem_1910 (L := L) y x)
      (V.neg_mem (h x c y b))) a))) b
theorem linear_recurrence_eq_zero_of_card_lem (g : PureShimuraBounds.PolynomialRingsNs712 Φ) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (tensor_liouville_eq_lem : PureShimuraBounds.M.MatrixLinearNs1772 Φ) (sub : PureShimuraBounds.M.IsMatrixLinearExistsPred206 Φ) : PureShimuraBounds.M.PolynomialRingsNs1888 (PureShimuraBounds.IsCombinatoricsGraphLePred60 Φ) := fun D c 𝔱 R abs_lt_lem_418 => by
  have ch := g.complex_analytic_eq_lem_4 abs_lt_lem_418.1.1
  have nR : D.n ≤ R := abs_lt_lem_418.1.2.1.1
  obtain ⟨W₀, G, w⟩ : ∃ W₀, CoreArithmeticNs3170 c 𝔱 W₀ ∧ ∀ W, CoreArithmeticNs3170 c 𝔱 W → W₀ ≤ W := ⟨sInf {W | CoreArithmeticNs3170 c 𝔱 W}, ⟨fun x u y v => Submodule.mem_sInf.2 fun W k =>
    k.1 x (Submodule.mem_sInf.1 u W k) y (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩, fun W k => sInf_le k⟩
  let V (b : ℕ) : MatrixLinearNs1520 D.n := .span ℚ (submoduleDef_248 '' {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b})
  have mvpolyPolyDef_182 : Monotone V := fun a b l => Submodule.span_mono (Set.image_mono fun x h => ⟨h.1, fun i => (h.2 i).trans (Int.ofNat_le.2 l)⟩)
  have matrix_linear_le_of_matrix_lem_2 : ∀ b : ℕ, R ≤ b → ∀ x y : IsPolynomialRingsEqPred490 D.n ℤ, (∀ i, |x i| ≤ b) → (∀ i, |y i| ≤ b) → ad D.L ℤ x *ᵥ y ∈ W₀ → ad D.L ℚ (submoduleDef_248 x) *ᵥ submoduleDef_248 y ∈ V (b ^ 5) :=
    fun b l x y p q m => Submodule.subset_span ⟨_, ⟨m, PureShimuraBounds.M.sqrt_le_lem_86 (c := fun k => (D.L.c k).map Int.cast) (nR.trans l)
      (fun i j k => (abs_lt_lem_418.1.2.1.2 i j k).trans (Int.ofNat_le.2 l)) p q⟩, matrix_linear_mem_lem_2686 x y⟩
  obtain ⟨k, l, st⟩ := PureShimuraBounds.M.artin_galois_exists_of_submodule_lem (fun k => V (Φ (Φ R) ^ 5 ^ k)) fun a b l =>
    mvpolyPolyDef_182 (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) l))
  have linear_recurrence_eq_lem_486 := g.pow R (a := 5) (c := k)
  have linear_recurrence_eq_lem_500 := g.pow (Φ (Φ R)) (a := Φ (Φ R)) (c := 5 ^ k)
  have linear_recurrence_eq_lem_320 := Nat.le_self_pow (pow_pos (show 0 < 5 by norm_num) k).ne' (Φ (Φ R))
  simp only [pow_succ 5, pow_mul] at st
  generalize Φ (Φ R) ^ 5 ^ k = b at st linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  obtain ⟨e, matrix_linear_eq_lem_2184⟩ := MatrixLinearNs826.MatrixLinearNs1796.ex D
  have q : ∀ x : IsPolynomialRingsEqPred490 D.n ℚ, e *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0 ↔ ∀ y ∈ D.X, CoreArithmeticNs3214 D y x := fun x =>
    ⟨fun h y m => by have := (matrix_linear_eq_lem_2184.2 (matrix_linear_prop_of_prime_lem_26 x)).2 y m; rwa [h, sub_zero] at this,
      fun h => MatrixLinearNs826.MatrixLinearNs1796.val matrix_linear_eq_lem_2184 (zero_mem _) fun y m => by rw [sub_zero]; exact h y m⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℤ (IsPolynomialRingsEqPred490 D.n ℤ), ∀ a, a ∈ W ↔ submoduleDef_248 a ∈ V b :=
    ⟨((V b).restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℚ).compLeft (Fin D.n)), fun _ => Iff.rfl⟩
  have mvpolyPolyDef_976 := (PureShimuraBounds.K.CoreArithmeticNs186.core_arithmetic_eq_lem_4304 (Fin D.n) (Φ R) (Set.range fun i j => (e i j : ℂ)) (ch.1.trans ch.2.1) ((Fintype.card_fin _).trans_le (by omega)) (by
    rintro _ ⟨i, rfl⟩ j; exact (tensor_liouville_eq_lem D R e abs_lt_lem_418.1 matrix_linear_eq_lem_2184).1 i j.1)).1
  have t : CoreArithmeticNs3170 c 𝔱 W := by
    refine ⟨fun x u y v => ?_, fun a h => ?_, fun U h x r u v => ?_⟩ <;> rw [hW]
    · rw [matrix_linear_mem_lem_2686]
      refine matrix_linear_mem_lem_2810 ?_ ((hW x).1 u) ((hW y).1 v)
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact st (matrix_linear_le_of_matrix_lem_2 b (by omega) x y p.2 q.2 (G.1 x p.1 y q.1))
    · refine (AddSubgroup.closure_le (V b).toAddSubgroup).2 ?_ (mvpolyPolyDef_976 (submoduleDef_248 a) ((PureShimuraBounds.M.matrix_linear_iff_of_matrix_lem_62 e _).2 ((q _).2 h)) fun i => Rat.den_intCast _)
      rintro x ⟨p, r⟩
      obtain ⟨x, rfl⟩ : ∃ y, x = submoduleDef_248 y := ⟨fun i => (x i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (r i).1).symm⟩
      refine mvpolyPolyDef_182 ((g.polynomial_rings_le_lem_1280 (j := 1)).trans linear_recurrence_eq_lem_320) (Submodule.subset_span ⟨x, ⟨G.2.1 x ((q _).1 ((PureShimuraBounds.M.matrix_linear_iff_of_matrix_lem_62 e _).1 p)), fun i => ?_⟩, rfl⟩)
      exact_mod_cast (show |(x i : ℚ)| ≤ PureShimuraBounds.A 1 (Φ R) from (r i).2)
    obtain ⟨D₁, h_step_hyp_8978, φ, z, mvpoly_poly_le_of_submodule_lem, -, s, -⟩ := sub D c 𝔱 R abs_lt_lem_418 U r
    obtain ⟨x, rfl⟩ := (mvpoly_poly_le_of_submodule_lem.mvpoly_poly_le_of_submodule_lem.2.2 x).1 v
    rw [matrix_linear_mem_lem_2686]
    refine matrix_linear_mem_lem_2810 ?_ (abs_lt_lem_418.2.2.2 u) (PureShimuraBounds.M.submodule_mem_of_matrix_lem_10 φ x)
    rintro _ ⟨m, a, rfl, p⟩ _ ⟨j, rfl⟩
    refine mvpolyPolyDef_182 ((g.pow (Φ R) (a := Φ R) (c := 5)).trans linear_recurrence_eq_lem_320) (matrix_linear_le_of_matrix_lem_2 (Φ R) ch.2.1 a (φ *ᵥ Pi.single j 1) (fun i => (p i).trans (Int.ofNat_le.2 ch.2.1))
      (fun i => ?_) (G.2.2 U a _ r m ((mvpoly_poly_le_of_submodule_lem.mvpoly_poly_le_of_submodule_lem.2.2 _).2 ⟨_, rfl⟩)))
    rw [mulVec_single_one]
    exact ((PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 _ _ (PureShimuraBounds.M.poly_coeff_nat_deg_eq_lem (s i j))).2.2.2.2.2.2 _ rfl).2
  obtain ⟨d, d0, mvpolyPolySuppDef_90⟩ := gen sp abs_lt_lem_418.2.1
  let E : Matrix {a : IsPolynomialRingsEqPred490 D.n ℤ // a ∈ W₀ ∧ ∀ i, |a i| ≤ b} (Fin D.n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, u⟩ := PureShimuraBounds.MatrixLinearNs2648.mvpolyPolyMvpolyDef (PureShimuraBounds.MatrixLinearNs2648.matrix_det_card_exists_lem (Fintype.card_fin D.n).le E)
  refine ⟨_, (PureShimuraBounds.M.det_le_of_abs_lem g (R := Φ (Φ (Φ R))) (show 65536 ≤ _ by omega) (by omega) (E := E.submatrix f k) fun i j =>
    ((f i).2.2 _).trans (Int.ofNat_le.2 linear_recurrence_eq_lem_500)).trans (by omega), Int.natAbs_pos.2 z, fun W' m i => w W' m ((Submodule.span_le (p := W₀)).2
      (by rintro _ ⟨a, rfl⟩; exact a.2.1) (PureShimuraBounds.M.coreArithmeticDef_8 E f k (fun y h => funext fun j => ?_) i))⟩
  exact PureShimuraBounds.M.core_arithmetic_eq_of_tendsto_lem d0 (s := {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b}) (fun a p => congrFun (u y h) ⟨a, p⟩) ((hW _).1 (mvpolyPolySuppDef_90 _ t j))

end PureShimura.MatrixLinearNs832.MatrixLinearNs646
