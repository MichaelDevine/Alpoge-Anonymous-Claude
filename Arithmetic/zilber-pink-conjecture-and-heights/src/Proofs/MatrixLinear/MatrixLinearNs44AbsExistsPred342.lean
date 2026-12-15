import Proofs.MatrixLinear.MatrixLinearNs44Mono
import Proofs.ArtinGalois.PureShimuraMvpolyPolyAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 MvPolynomial
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 core_arithmetic_subset_lem_24)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 CoreArithmeticNs78)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)
variable {D' : PolynomialRingsNs280} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {δ r : ℕ}

variable (θ δ) in
def IsAbsExistsPred342 (y : Fin r → IsPolynomialRingsEqPred490 D'.n ℝ) : Set (IsPolynomialRingsEqPred490 D'.n ℝ) := {p ∈ {p ∈ D'.X | PolynomialRingsNs64 θ δ (Fin.cons p y : Fin (r + 1) → _)} |
  ¬ CoreArithmeticNs78 D'.X θ D'.matrixLinearDef_428 {p ∈ D'.X | PolynomialRingsNs64 θ δ (Fin.cons p y : Fin (r + 1) → _)} p}
variable (v : ConvexMeasureNs1330) (zp : ZilberPink) (fb : MvpolyPolyIdealStruct148) (B : D'.Base 3 θ 𝒯)
include v zp fb B
theorem propIndicator (t : ℕ) : ∀ (D : PolynomialRingsNs280) (π : Fin r → IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D'.n ℝ) 𝓕, (∀ l, MatrixLinearNs2330 D D' (π l)) → ConvexMeasureSitesNs D (D.core_arithmetic_eq_of_matrix_lem_476 3) 𝓕 →
    ∀ Z, MatrixLinearNs2372.F.Subvariety D.X 𝓕 Z → ∃ Y c, MatrixLinearNs2372.F.Closed2 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < MatrixLinearNs2372.F.defect D.X 𝓕 D.PolynomialRingsNs272 Z + t → FewOptimal θ c (IsAbsExistsPred342 θ δ fun l => π l x) := by
  induction t with
  | zero => exact fun D π 𝓕 _ a Z z => (a.IsTensorLiouvilleLtPred v zp z).imp fun Y y => ⟨0, y.1, y.2.1, fun x u w k =>
      absurd (y.2.2 x u w) (by simpa using k)⟩
  | succ t ih =>
    intro D π 𝓕 p a Z z
    obtain ⟨E, e, h⟩ := matrix_eq_lem_36 D D'
    have b := polynomial_rings_prop_lem_952 v (artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 E).1 3 three_pos))
    have a' := norm_abs_le_lem_8 v B
    have n0 : ¬ Z ⊆ ∅ := fun l => z.2.1.ne_empty (subset_empty_iff.1 l)
    have c0 := (v.n1 _ _ _ b.n).1 _ _ (matrix_linear_eq_lem_7424 h v (matrix_linear_exists_lem_814 h v) a a' b z.1 (V := D'.X) ⟨∅, empty_subset _, by simp⟩)
      (abs_mem_lem_40 v B b (δ := δ) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
        (Fin.cases (matrixDef_8 v h).2 fun l => (p l).comp (matrixDef_8 v h).1))
    have q : ∀ x y, (fun l => (Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)) :
        Fin (r + 1) → IsPolynomialRingsEqPred490 E.n ℝ → IsPolynomialRingsEqPred490 D'.n ℝ) l (tendstoDef_18 e x y)) = Fin.cons y fun l => π l x := fun x y =>
      funext (Fin.cases (core_arithmetic_exists_lem_1236 _ _) fun l => congrArg (π l) (core_arithmetic_eq_lem_6668 _ _))
    by_contra H
    obtain ⟨W, l, w, k⟩ := IsConvexMeasureLePred100 v.n1 b.n (T := fun W => ∃ Y c, MatrixLinearNs2372.F.Closed2 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < MatrixLinearNs2372.F.defect D.X 𝓕 D.PolynomialRingsNs272 Z + (t + 1 : ℕ) → FewOptimal θ c (IsAbsExistsPred342 θ δ (fun l => π l x) ∩ idealIdealDef e x W))
      ⟨∅, 0, a.n.empty, n0, fun _ _ _ _ => matrix_linear_eq_lem_630 fun _ u => u.2.elim⟩
      (fun _ _ _ ⟨Y, c, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ ⟨Y', c', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ l => ⟨_, _, a.n.union _ _ core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776,
        fun m => (z.2.2 _ _ core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776 m).elim y2 matrix_linear_ne_zero_lem_38, fun x u w k => ((h_val_hyp_172 x u (not_or.1 w).1 k).convex_measure_prop_of_measurable_lem (matrix_linear_mem_lem_616 x u (not_or.1 w).2 k)).mono
          fun _ s => (l s.2).imp (And.intro s.1) (And.intro s.1)⟩) c0
      fun ⟨Y, c, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ => H ⟨Y, c, core_arithmetic_le_lem_1694, y2, fun x u w k => (h_val_hyp_172 x u w k).mono fun y s => ⟨s, polynomial_rings_mem_lem_214.2 ⟨u, s.1.1⟩,
        (core_arithmetic_iff_lem_788 h x y).2 ⟨core_arithmetic_subset_lem_24 z.1 u, s.1.1⟩, (congrArg (PolynomialRingsNs64 θ δ) (q x y)).mpr s.1.2⟩⟩
    have polynomial_rings_lt_lem_158 : ¬ W ⊆ ∅ := fun l => w.2.1.ne_empty (subset_empty_iff.1 l)
    obtain ⟨m, c, W', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := coreArithmeticDef_844 v B a h b w fb z fun x y u => (polynomial_rings_mem_lem_214.1 (l u).1).1
    have m0 : m ≠ 0 := fun o => k W' f1 f2 ⟨∅, c, a.n.empty, n0, fun x _ _ _ => (linear_recurrence_eq_lem_360 o x).mono inter_subset_right⟩
    obtain ⟨Y, c', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := ih E (fun l z => π l fun i => z (e (.inl i))) _ (fun l => (p l).comp (matrixDef_8 v h).1) b W w
    refine k _ (b.n.union _ _ f1 core_arithmetic_le_lem_1694) (fun m => (w.2.2 _ _ f1 core_arithmetic_le_lem_1694 m).elim f2 y2) ⟨∅, c', a.n.empty, n0, fun x _ _ d =>
      matrix_linear_eq_lem_630 fun y u => ?_⟩
    obtain ⟨F, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := linear_recurrence_eq_lem_836 x y ⟨u.2.1, (not_or.1 u.2.2).1⟩
    have s := abs_sum_eq_lem_10 v B a h b w (Z := Z) (V := {p ∈ D'.X | PolynomialRingsNs64 θ δ (Fin.cons p fun l => π l x : Fin (r + 1) → _)})
      (fun Y core_arithmetic_le_lem_1694 y2 => by_contra fun h_val_hyp_172 => k ∅ b.n.empty polynomial_rings_lt_lem_158 ⟨Y, 0, core_arithmetic_le_lem_1694, h_val_hyp_172, fun x _ o _ =>
      matrix_linear_eq_lem_630 fun y u => (o (y2 x y u.2.1)).elim⟩) g1 g2 coreArithmeticDef_2204 (fun s i => ⟨core_arithmetic_subset_lem_24 g1.1 i,
        (congrArg (PolynomialRingsNs64 θ δ) (q x s)).mp (l (coreArithmeticDef_2204 s i)).2.2⟩) (by omega) (by omega) u.1.2
    have := h_val_hyp_172 _ u.2.1 (not_or.1 u.2.2).2 (by omega)
    simp only [core_arithmetic_eq_lem_6668] at this
    exact this.mono inter_subset_left
theorem lin_indep_exists_lem (δ r : ℕ) : ∃ c, ∀ y : Fin r → IsPolynomialRingsEqPred490 D'.n ℝ, (∀ l, y l ∈ D'.X) → FewOptimal θ c (IsAbsExistsPred342 θ δ y) := by
  obtain ⟨D, π, p, o⟩ := tensorPower v D' r
  have a := polynomial_rings_prop_lem_952 v (artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 D).1 3 three_pos))
  by_contra H
  obtain ⟨Z, -, z, k⟩ := IsConvexMeasureLePred100 v.n1 a.n (T := fun W => ∃ c, ∀ x ∈ W, FewOptimal θ c (IsAbsExistsPred342 θ δ fun l => π l x)) (V := D.X) ⟨0, nofun⟩
    (fun _ _ _ ⟨c, y⟩ ⟨c', z⟩ l => ⟨c + c', fun x u => (l u).elim (fun s => (y x s).le le_self_add) fun s => (z x s).le le_add_self⟩)
    ⟨∅, empty_subset _, by simp⟩ fun ⟨c, y⟩ => H ⟨c, fun s u => let ⟨x, i, j⟩ := o s u; j ▸ y x i⟩
  obtain ⟨Y, c, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := propIndicator v zp fb B (δ := δ) (D.n + 1) D π _ p a Z z
  refine k Y core_arithmetic_le_lem_1694 y2 ⟨c, fun x u => h_val_hyp_172 x u.1 u.2 ?_⟩
  obtain ⟨T, t⟩ := (a.snd v).2 Z z
  have := matrix_linear_le_lem_2452 v.n1 a.n t.1.2
  have : D.sd x ≤ D.n := (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
  rw [abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 a.n t]
  omega
theorem abs_sum_le_of_matrix_det_lem (δ : ℕ) : ∃ c, ∀ V, CutOutInWeight D'.X θ δ V → FewOptimal θ c {p ∈ V | ¬ CoreArithmeticNs78 D'.X θ D'.matrixLinearDef_428 V p} := by
  obtain ⟨μ, h⟩ := IsAbsExistsPred14 (X := D'.X) (θ := θ) δ
  choose c k using lin_indep_exists_lem v zp fb B δ
  refine ⟨(Finset.range (μ + 1)).sup c, fun V u => ?_⟩
  obtain ⟨r, l, y, a, rfl⟩ := h V u
  exact (k r y a).le (Finset.le_sup (Finset.mem_range_succ_iff.2 l))

end PureShimura.MatrixLinearNs44
