import Proofs.MatrixLinear.MatrixLinearNs44SubmoduleAbsExists
import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 MvPolynomial
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 core_arithmetic_subset_lem_24)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 CoreArithmeticNs78)

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝓕 : Set (A → ℂ)} {c c' δ : ℕ} {V V' : Set A}
theorem FewOptimal.mono (h : FewOptimal θ c V) (l : V' ⊆ V) : FewOptimal θ c V' := fun S a => h S (a.trans l)
theorem FewOptimal.le (h : FewOptimal θ c V) (l : c ≤ c') : FewOptimal θ c' V := fun S a b => (h S a b).trans l
theorem matrix_linear_eq_lem_630 (h : ∀ p ∈ V, FewOptimal θ c V) : FewOptimal θ c V := fun S a =>
  S.eq_empty_or_nonempty.elim (fun z _ => by simp [z]) fun ⟨p, u⟩ => h p (a u) S a
theorem FewOptimal.convex_measure_prop_of_measurable_lem (h : FewOptimal θ c V) (h' : FewOptimal θ c' V') : FewOptimal θ (c + c') (V ∪ V') := fun S a b => by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· ∈ V)]
  have k := fun (P : A → Prop) p (u : p ∈ S.filter P) q (w : q ∈ S.filter P) => b p (Finset.mem_filter.1 u).1 q (Finset.mem_filter.1 w).1
  exact add_le_add (h _ (fun _ u => (Finset.mem_filter.1 u).2) (k _))
    (h' _ (fun _ u => (a (Finset.mem_filter.1 u).1).resolve_left (Finset.mem_filter.1 u).2) (by convert k fun p => p ∉ V))
theorem IsConvexMeasureLePred100 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (n : MatrixLinearNs2372.F.ArtinGaloisStruct628 X 𝓕) {T : Set A → Prop} (t0 : T ∅) (t1 : ∀ Y Z W, T Y → T Z → W ⊆ Y ∪ Z → T W)
    (v : MatrixLinearNs2372.F.Closed2 X 𝓕 V) (h : ¬ T V) :
    ∃ W ⊆ V, MatrixLinearNs2372.F.Subvariety X 𝓕 W ∧ ∀ W', MatrixLinearNs2372.F.Closed2 X 𝓕 W' → ¬ W ⊆ W' → ¬ T (W \ W') := by
  obtain ⟨W, ⟨a, b, c⟩, m⟩ := n.wf {W | MatrixLinearNs2372.F.Closed2 X 𝓕 W ∧ W ⊆ V ∧ ¬ T W} ⟨V, v, subset_rfl, h⟩ fun _ u => u.1
  have k : ∀ Y, MatrixLinearNs2372.F.Closed2 X 𝓕 Y → ¬ W ⊆ Y → T (W ∩ Y) := fun Y y z => by_contra fun t =>
    z ((m ⟨(n1 _ _ _ n).1 W Y a y, inter_subset_left.trans b, t⟩ inter_subset_left).trans inter_subset_right)
  exact ⟨W, b, ⟨a, nonempty_iff_ne_empty.2 fun z => c (z ▸ t0), fun Y Z y z l => by_contra fun t => c (t1 _ _ _
    (k Y y (not_or.1 t).1) (k Z z (not_or.1 t).2) fun p u => (l u).imp (And.intro u) (And.intro u))⟩,
    fun Y y z t => c (t1 _ _ _ (k Y y z) t (inter_union_diff W Y).ge)⟩
variable (θ δ) in
def PolynomialRingsNs64 {r : ℕ} (y : Fin r → A) : Prop :=
  ∀ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous δ) → (of fun i l => eval (θ (y l)) (P i)).det = 0
theorem IsAbsExistsPred14 [Fintype κ] (δ : ℕ) : ∃ μ : ℕ, ∀ V, CutOutInWeight X θ δ V → ∃ r ≤ μ, ∃ y : Fin r → A, (∀ l, y l ∈ X) ∧
    V = {p ∈ X | PolynomialRingsNs64 θ δ (Fin.cons p y : Fin (r + 1) → A)} := by
  refine ⟨Module.finrank ℂ (restrictTotalDegree κ ℂ δ), fun V ⟨T, t, e⟩ => ?_⟩
  have IsMvpolyPolyCardExistsPred10 : Module.finrank ℂ (restrictTotalDegree κ ℂ δ) ∈ upperBounds {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ PolynomialRingsNs64 θ δ y} := by
    rintro r ⟨y, -, d⟩
    obtain ⟨P, d⟩ := not_forall.1 d
    obtain ⟨p, d⟩ := Classical.not_imp.1 d
    simpa using (LinearIndependent.of_comp (v := fun i => (⟨P i, (mem_restrictTotalDegree _ _ _).2 (p i).totalDegree_le⟩ :
      restrictTotalDegree κ ℂ δ)) ((LinearMap.pi fun l => (aeval (θ (y l))).toLinearMap).comp (Submodule.subtype _))
      (linearIndependent_rows_of_det_ne_zero d)).fintype_card_le_finrank
  have m := Nat.sSup_mem (s := {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ PolynomialRingsNs64 θ δ y}) ⟨0, Fin.elim0, nofun, fun d => one_ne_zero (det_fin_zero.symm.trans (d Fin.elim0 nofun))⟩ ⟨_, IsMvpolyPolyCardExistsPred10⟩
  obtain ⟨y, a, d⟩ := id m
  refine ⟨_, IsMvpolyPolyCardExistsPred10 m, y, fun l => (e.le (a l)).1, Subset.antisymm (fun p u => ⟨(e.le u).1, by_contra fun z =>
    (Nat.lt_succ_self _).not_ge (le_csSup ⟨_, IsMvpolyPolyCardExistsPred10⟩ ⟨_, Fin.cases u a, z⟩)⟩) fun p u => e.ge ⟨u.1, fun Q q => by_contra fun z =>
      d fun P w => ?_⟩⟩
  have := u.2 (Fin.cons Q P) (Fin.cases (t Q q) w)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by simp [(e.le (a l)).2 Q q], add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa using z)
end

variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {𝓕 : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ)} {𝓖 : Set (IsPolynomialRingsEqPred490 E.n ℝ → ℂ)} {δ r : ℕ}
structure MatrixLinearNs2330 (D D' : PolynomialRingsNs280) (π : IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D'.n ℝ) : Prop where
  mem : ∀ x ∈ D.X, π x ∈ D'.X
  finrankDef_12 : ∀ f ∈ D'.IsNormAbsExistsPred8, (fun x => f (π x)) ∈ D.IsNormAbsExistsPred8
  eqv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ D'.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x, π (arithmeticAction γ x) = arithmeticAction β (π x)
theorem MatrixLinearNs2330.comp {π ρ} (a : MatrixLinearNs2330 D D' π) (b : MatrixLinearNs2330 E D ρ) : MatrixLinearNs2330 E D' fun z => π (ρ z) :=
  ⟨fun z u => a.mem _ (b.mem z u), fun f u => b.finrankDef_12 _ (a.finrankDef_12 f u), fun γ u =>
    let ⟨β, w, k⟩ := b.eqv γ u; (a.eqv β w).imp fun _ t => ⟨t.1, fun z => (congrArg π (k z)).trans (t.2 _)⟩⟩
variable (v : ConvexMeasureNs1330)
include v
theorem matrixDef_8 (h : MatrixLinearStruct24 e) : MatrixLinearNs2330 E D (fun z i => z (e (.inl i))) ∧ MatrixLinearNs2330 E D' fun z i => z (e (.inr i)) := by
  refine ⟨⟨fun z u => ?_, fun _ => polynomial_rings_mem_lem_274 h v.ch, fun γ u => ?_⟩, fun z u => ?_, fun _ => polynomial_rings_mem_lem_628 h v.ch, fun γ u => ?_⟩
  · obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e z
    exact (core_arithmetic_eq_lem_6668 x y).symm ▸ ((core_arithmetic_iff_lem_788 h x y).1 u).1
  · obtain ⟨α, a, β, -, rfl⟩ := (matrix_linear_exists_lem_814 h v γ).1 u
    exact ⟨α, a, fun z => by obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e z; rw [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_6668, core_arithmetic_eq_lem_6668]⟩
  · obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e z
    exact (core_arithmetic_exists_lem_1236 x y).symm ▸ ((core_arithmetic_iff_lem_788 h x y).1 u).2
  · obtain ⟨α, -, β, a, rfl⟩ := (matrix_linear_exists_lem_814 h v γ).1 u
    exact ⟨β, a, fun z => by obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e z; rw [core_arithmetic_iff_lem_100, core_arithmetic_exists_lem_1236, core_arithmetic_exists_lem_1236]⟩
theorem tensorPower (D' : PolynomialRingsNs280) (r : ℕ) : ∃ (D : PolynomialRingsNs280) (π : Fin r → IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D'.n ℝ), (∀ l, MatrixLinearNs2330 D D' (π l)) ∧
    ∀ y : Fin r → IsPolynomialRingsEqPred490 D'.n ℝ, (∀ l, y l ∈ D'.X) → ∃ x ∈ D.X, (fun l => π l x) = y := by
  induction r with
  | zero => exact ⟨D', Fin.elim0, nofun, fun _ _ => ⟨_, ArtinGaloisStruct12 D', funext nofun⟩⟩
  | succ r ih =>
    obtain ⟨D, π, a, b⟩ := ih
    obtain ⟨E, e, h⟩ := matrix_eq_lem_36 D D'
    refine ⟨E, Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)),
      Fin.cases (matrixDef_8 v h).2 fun l => (a l).comp (matrixDef_8 v h).1, fun y u => ?_⟩
    obtain ⟨x, w, k⟩ := b (fun l => y l.succ) fun l => u _
    exact ⟨_, (core_arithmetic_iff_lem_788 h x _).2 ⟨w, u 0⟩, funext (Fin.cases (core_arithmetic_exists_lem_1236 _ _) fun l => (congrArg (π l) (core_arithmetic_eq_lem_6668 _ _)).trans (congrFun k l))⟩
variable (B : D'.Base 3 θ 𝒯) (a : ConvexMeasureSitesNs D (D.core_arithmetic_eq_of_matrix_lem_476 3) 𝓕)
include B a
theorem abs_mem_lem_40 {π : Fin r → IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D'.n ℝ} (p : ∀ l, MatrixLinearNs2330 D D' (π l)) :
    MatrixLinearNs2372.F.Closed2 D.X 𝓕 {x ∈ D.X | PolynomialRingsNs64 θ δ fun l => π l x} := by
  refine (a.cl _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨fun _ u => u.1, fun x u n => ?_⟩, artin_galois_eq_lem_3646.2 fun γ g x u => ⟨polynomial_rings_mem_lem_578 v.lv g u.1, fun P w => ?_⟩⟩
  · obtain ⟨P, d⟩ := not_forall.1 fun z => n ⟨u, z⟩
    obtain ⟨w, d⟩ := Classical.not_imp.1 d
    refine ⟨fun x => (of fun i l => eval (θ (π l x)) (P i)).det, ?_, d, fun y t => t.2 P w⟩
    simp only [det_apply', of_apply]
    exact artin_galois_lt_of_sum_lem (R := finrankDef_12 D) fun s _ => mul_mem (mvpoly_poly_mem_lem_186 _) (card_prod_ne_zero_lem_2 (R := finrankDef_12 D) fun l _ => (p l).finrankDef_12 _ (mvpoly_poly_mem_lem_102 B.artin_galois_prop_lem_1672 _))
  · choose β b k using fun l => (p l).eqv γ g
    choose s _ t using fun l => (B.sep _ ((p l).mem x u.1) _ (polynomial_rings_mem_lem_578 v.lv (b l) ((p l).mem x u.1))).2 ⟨_, b l, rfl⟩
    simp only [k, t, fun i => polynomial_rings_eq_of_mvpoly_poly_lem_856 (w i)]
    exact (det_mul_row (fun l => s l ^ δ) _).trans (mul_eq_zero_of_right _ (u.2 P w))
variable (h : MatrixLinearStruct24 e) (b : ConvexMeasureSitesNs E (E.core_arithmetic_eq_of_matrix_lem_476 3) 𝓖) {Z : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {W : Set (IsPolynomialRingsEqPred490 E.n ℝ)} (w : MatrixLinearNs2372.F.Subvariety E.X 𝓖 W)
include h b w
theorem coreArithmeticDef_844 (fb : MvpolyPolyIdealStruct148) (z : MatrixLinearNs2372.F.Subvariety D.X 𝓕 Z) (l : ∀ x y, tendstoDef_18 e x y ∈ W → x ∈ Z) :
    ∃ (m c : ℕ) (W' : Set (IsPolynomialRingsEqPred490 E.n ℝ)), MatrixLinearNs2372.F.Closed2 E.X 𝓖 W' ∧ ¬ W ⊆ W' ∧ MatrixLinearNs2372.F.dim E.X 𝓖 W ≤ MatrixLinearNs2372.F.dim D.X 𝓕 Z + m ∧
      (∀ x y, tendstoDef_18 e x y ∈ W \ W' → ∃ F, MatrixLinearNs2372.F.Subvariety D'.X (polynomial_rings_iff_lem_218 θ) F ∧ y ∈ F ∧ (∀ t ∈ F, tendstoDef_18 e x t ∈ W) ∧
        m ≤ MatrixLinearNs2372.F.dim D'.X (polynomial_rings_iff_lem_218 θ) F) ∧ (m = 0 → ∀ x, FewOptimal θ c {y | tendstoDef_18 e x y ∈ W \ W'}) := by
  obtain ⟨_, η, 𝒰, B'⟩ := v.poly_prop_of_coeff_lem_4 D 3 three_pos dvd_rfl
  have e1 := a.e.symm.trans (norm_abs_le_lem_8 v B').e
  have e2 := b.e.symm.trans (b.congr fun W => (v.polynomial_rings_eq_lem_6206 D D' E e h 3 _ _ η 𝒰 θ 𝒯 three_pos dvd_rfl B' B W).symm).e
  unfold MatrixLinearNs2372.F.Subvariety at z w
  unfold MatrixLinearNs2372.F.dim MatrixLinearNs2372.F.chains_2 MatrixLinearNs2372.F.Subvariety
  rw [e1] at z ⊢
  rw [e2] at w ⊢
  exact fb _ _ _ _ _ _ _ _ (tendstoDef_18 e) η θ _ 𝒰 𝒯 B'.model B.model (core_arithmetic_iff_lem_196 e) (fun x y => ⟨core_arithmetic_iff_lem_788 h x y, polynomial_rings_eq_lem_5854 η θ⟩) Z W z w l
theorem abs_sum_eq_lem_10 {x y F V} (d : ∀ Y, MatrixLinearNs2372.F.Closed2 D.X 𝓕 Y → (∀ x y, tendstoDef_18 e x y ∈ W → x ∈ Y) → Z ⊆ Y)
    (f : MatrixLinearNs2372.F.Subvariety D'.X (polynomial_rings_iff_lem_218 θ) F) (u : y ∈ F) (l : F ⊆ idealIdealDef e x W) (l' : F ⊆ V) (m : 1 ≤ MatrixLinearNs2372.F.dim D'.X (polynomial_rings_iff_lem_218 θ) F)
    (m' : MatrixLinearNs2372.F.dim E.X 𝓖 W ≤ MatrixLinearNs2372.F.dim D.X 𝓕 Z + MatrixLinearNs2372.F.dim D'.X (polynomial_rings_iff_lem_218 θ) F) (j : ¬ CoreArithmeticNs78 D'.X θ D'.matrixLinearDef_428 V y) :
    E.sd (tendstoDef_18 e x y) + MatrixLinearNs2372.F.defect D.X 𝓕 D.PolynomialRingsNs272 Z < D.sd x + MatrixLinearNs2372.F.defect E.X 𝓖 E.PolynomialRingsNs272 W := by
  have a' := norm_abs_le_lem_8 v B
  obtain ⟨T, t⟩ := (b.snd v).2 W w
  obtain ⟨G, g, rfl, k⟩ := sum_eq_lem_20 h v (matrix_linear_exists_lem_814 h v) a' b t.1.1 f (fun _ s => t.1.2 (l s)) u
  have i := a.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 (matrix_linear_eq_lem_7956 h g))
  have linear_recurrence_eq_lem_486 := matrix_linear_le_lem_542 (X := D.X) (𝓕 := 𝓕) (polynomial_rings_eq_lem_6584 (matrix_linear_eq_lem_7956 h g)) (d _ i.1.1 fun p q s => by
    obtain ⟨γ, c, z, o, s⟩ := t.1.2 s
    obtain ⟨α, c', β, -, rfl⟩ := (matrix_linear_exists_lem_814 h v γ).1 c
    obtain ⟨p', q', rfl⟩ := core_arithmetic_iff_lem_196 e z
    rw [core_arithmetic_iff_lem_100] at s
    exact ⟨α, c', p', ⟨((core_arithmetic_iff_lem_788 h _ _).1 o.1).1, matrix_linear_iff_lem_256.2 ⟨_, (congrArg (· ∈ matrixLinearDef_666 G) (core_arithmetic_eq_lem_4378 _ _ _ _)).mp o.2⟩⟩, ((core_arithmetic_iff_lem_662 _ _ _ _).1 s).1⟩)
  have n := (matrix_linear_eq_lem_9980 h g).1
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (v.val_fld_5530 D' _ y).2 n
  have linear_recurrence_eq_lem_844 := (v.core_arithmetic_le_lem_6338 D' _ y (L.matrix_linear_mem_lem_2098 n (L.abelian_heights_eq_lem_404 (L.matrix_linear_eq_lem_13516 n.1)))).2.2.2.2.2.2.1
  rw [PolynomialRingsNs280.slice, L.submodule_iff_lem_50, inf_inf_distrib_right] at linear_recurrence_eq_lem_844
  rw [PolynomialRingsNs280.slice, PolynomialRingsNs280.slice, linear_recurrence_eq_lem_844] at linear_recurrence_eq_lem_320
  have linear_recurrence_eq_lem_372 := matrix_linear_le_lem_1408 h g
  have o : ∀ p ∈ F, MatrixLinearNs2372.F.dim D'.X (polynomial_rings_iff_lem_218 θ) (D'.matrixLinearDef_428 p) = D'.sd p := fun p s =>
    (a'.mvpoly_poly_le_of_submodule_lem _ p (L.abelian_heights_eq_lem_404 (L.matrix_linear_eq_lem_13516 (core_arithmetic_subset_lem_24 f.1 s)))).2
  have core_arithmetic_le_of_matrix_zmod_lem : ¬ D'.finrankDef_12 (tensorKronecker e G ⊔ D'.submoduleDef_14 y) y ≤ D'.sd y + MatrixLinearNs2372.F.dim D'.X (polynomial_rings_iff_lem_218 θ) F := fun z => j ⟨F, f, u, l', m, fun p s => by
    rw [o p s, o y u]
    exact ((a'.matrix_linear_le_lem_1994 v (polynomial_rings_eq_lem_6584 linear_recurrence_eq_lem_500) (matrix_linear_subset_lem_24 (fun _ c => And.intro c.1 (L.matrix_linear_iff_lem_238.2 le_sup_left c.2)) (k s))).trans
      (a'.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 linear_recurrence_eq_lem_500)).2.le).trans z⟩
  rw [abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 b.n t, (b.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 g)).2, matrix_linear_eq_lem_12734 h g]
  rw [i.2] at linear_recurrence_eq_lem_486
  change MatrixLinearNs2372.F.defect D.X 𝓕 D.PolynomialRingsNs272 Z ≤ _ at linear_recurrence_eq_lem_486
  omega

end PureShimura.MatrixLinearNs44
