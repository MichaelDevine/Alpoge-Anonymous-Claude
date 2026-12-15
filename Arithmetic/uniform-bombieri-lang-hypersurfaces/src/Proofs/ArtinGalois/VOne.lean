import Proofs.ArtinGalois.UniformBoundsCoeffStruct6
import Proofs.MatrixLinear.MatrixLinearNs682ProdLe6
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.CoreArithmeticNs510.V
open ArtinGaloisNs3042 Submodule Set Filter UniformBounds UniformBounds.MatrixLinearNs682 MatrixLinearNs2160.MatrixLinearNs718.J
variable {Ω R κ ι : Type} [Field Ω] [Field R] [Algebra Ω R]
theorem one' (J : (κ → R) → R) {W Y : Finset R} (core_arithmetic_le_lem_1694 : 1 ∈ Y) {M m q : ℕ} {x : Fin M → R} {A : Submodule Ω R}
    (hA : ∀ t u, t ≠ 0 → (∀ o : Option κ, t * o.elim 1 u ∈ range x) → t ^ q * J u ∈ A) (hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ Y, (∏ w ∈ T, w) * μ = a) {s : R}
    (h : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ∃ (u : κ → R) (a : R), a * J u ^ m = s ∧ (a ∈ O ∧ a ∈ W) ∧ ∀ i, u i ∈ O ∧ u i ∈ W) :
    ∀ᶠ N in atTop, span Ω {s} * span Ω (range x) ^ (N + m * q) ≤ A ^ m * span Ω (range x) ^ N := by
  classical
  let T := span Ω (range x) ^ (m * q + 1) ⊓ (A ^ m * span Ω (range x)).comap (LinearMap.mulLeft Ω s)
  have a := MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs32.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (T := T) (s := m * q + 1) (x := x) fun j => MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs32.mvpoly_poly_eq_lem _ inf_le_left fun O o _ => by
    obtain ⟨u, a, e, ha, hu⟩ := h O o
    obtain ⟨μ, h_step_hyp_40150, h_le_hyp_3918⟩ := Y.exists_max_image O.valuation ⟨1, core_arithmetic_le_lem_1694⟩
    obtain ⟨T', t1, μ', m', t2⟩ := (hx _).1 (mem_range_self j)
    set t := (∏ w ∈ W.filter (· ∉ O), w) * μ with ht
    have t0 : t ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w k z => (Finset.mem_filter.1 k).2 (z ▸ O.zero_mem)) fun z => by simpa [z] using h_le_hyp_3918 1 core_arithmetic_le_lem_1694
    have r1 : t ∈ range x := (hx _).2 ⟨_, Finset.filter_subset _ _, μ, h_step_hyp_40150, rfl⟩
    have r2 : ∀ w, w ∈ O ∧ w ∈ W → t * w ∈ range x := fun w k => (hx _).2 ⟨insert w (W.filter (· ∉ O)),
      Finset.insert_subset k.2 (Finset.filter_subset _ _), μ, h_step_hyp_40150, by rw [Finset.prod_insert fun l : w ∈ W.filter (· ∉ O) => (Finset.mem_filter.1 l).2 k.1, mul_assoc, mul_comm]⟩
    have matrix_linear_le_lem_238 : ∀ o : Option κ, t * o.elim 1 u ∈ range x := fun o => by
      rcases o with _ | i
      · exact (mul_one t).symm ▸ r1
      · exact r2 _ (hu i)
    have matrix_linear_le_lem_1950 := hA t u t0 matrix_linear_le_lem_238
    refine ⟨t ^ (m * q + 1), ⟨pow_mem_pow _ (subset_span r1) _, ?_⟩, ?_⟩
    · show s * t ^ (m * q + 1) ∈ A ^ m * span Ω (range x)
      rw [show s * t ^ (m * q + 1) = (t ^ q * J u) ^ m * (t * a) by rw [← e]; ring]
      exact mul_mem_mul (pow_mem_pow _ matrix_linear_le_lem_1950 m) (subset_span (r2 a ha))
    · rw [map_pow, ← t2, ht, map_mul, map_mul]
      exact pow_le_pow_left' (mul_le_mul' (val_prod_le_lem_6 O t1) (h_le_hyp_3918 _ m')) _
  obtain ⟨c, a⟩ := eventually_atTop.1 a
  refine eventually_atTop.2 ⟨c + 1, fun n k => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [show n + 1 + m * q = m * q + 1 + n by omega, pow_succ' (span Ω (range x)) n, ← mul_assoc]
  refine (mul_le_mul' le_rfl (a n (by omega))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' (mul_le.2 fun b hb v core_arithmetic_eq_lem_15176 => ?_) le_rfl
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hb
  rw [smul_mul_assoc]
  exact smul_mem _ _ core_arithmetic_eq_lem_15176.2

theorem IsCoreArithmeticEqPred2 {T V A S S' : Submodule Ω R} {N m c l J q : ℕ} (a : T * V ≤ S' ^ J * S ^ c) (p : S ^ c * V ^ (N + J * (l * q) + c * (m * q)) ≤ (A ^ m) ^ c * V ^ (N + J * (l * q)))
    (p' : S' ^ J * V ^ (N + J * (l * q)) ≤ (A ^ l) ^ J * V ^ N) : T * V ^ (N + (m * c + l * J) * q + 1) ≤ A ^ (m * c + l * J) * V ^ N := by
  rw [pow_succ', ← mul_assoc, show N + (m * c + l * J) * q = N + J * (l * q) + c * (m * q) by ring, pow_add A, pow_mul, pow_mul, mul_assoc (_ ^ c)]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl p).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl p'
variable [CharZero Ω] [Fintype κ] [DecidableEq κ] [Finite ι] {y : κ → R} {D : κ → Derivation Ω R R}
theorem frames (artin_galois_mem_lem_1100 : UniformBounds.IsMatrixLinearEqPred1546) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 y D) {m : ℕ} (m0 : 0 < m) (s : ι → R) (h : ∀ j, s j ∈ CombinatoricsGraphNs470 D m) : ∃ W : Finset R, ∀ j (O : ValuationSubring R), (∀ c, algebraMap Ω R c ∈ O) →
    ∃ (u : κ → R) (a : R), a * IsDerivExistsPred14 D u ^ m = s j ∧ (a ∈ O ∧ a ∈ W) ∧ ∀ i, u i ∈ O ∧ u i ∈ W := by
  choose U hU using fun j => MatrixLinearNs2160.Val.matrix_linear_exists_lem_198 (k := Ω) (fun (p : (κ → R) × R) O => p.2 * IsDerivExistsPred14 D p.1 ^ m = s j ∧ p.2 ∈ O ∧ ∀ i, p.1 i ∈ O) fun O o => by
    obtain ⟨u, k, l⟩ := artin_galois_mem_lem_1100 Ω R polynomial_rings_iff_lem_218.fg κ y D polynomial_rings_iff_lem_218 m m0 _ (submodule_iff_lem_30.1 (h j)) O o
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨(u, a), insert a.1 (range u), (finite_range u).insert _, insert_subset a.2 (range_subset_iff.2 k),
      fun O' t => ⟨e, t (mem_insert _ _), fun i => t (mem_insert_of_mem _ (mem_range_self i))⟩⟩
  refine ⟨(finite_iUnion fun j => (U j).finite_toSet.biUnion fun p _ => (finite_range p.1).insert p.2).toFinset, fun j O o => ?_⟩
  obtain ⟨p, k, e, a, b⟩ := hU j O o
  exact ⟨p.1, p.2, e, ⟨a, (Finite.mem_toFinset _).2 (mem_iUnion.2 ⟨j, mem_biUnion k (.inl rfl)⟩)⟩, fun i => ⟨b i, (Finite.mem_toFinset _).2 (mem_iUnion.2 ⟨j, mem_biUnion k (.inr ⟨i, rfl⟩)⟩)⟩⟩
omit [CharZero Ω] in
theorem mvpoly_poly_sum_exists_lem_2 {W W' Y : Finset R} (core_arithmetic_le_lem_1694 : 1 ∈ Y) (w : W' ⊆ W) {M m : ℕ} {x : Fin M → R} (hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ Y, (∏ w ∈ T, w) * μ = a) {s : ι → R}
    (h : ∀ j (O : ValuationSubring R), (∀ c, algebraMap Ω R c ∈ O) → ∃ (u : κ → R) (a : R), a * IsDerivExistsPred14 D u ^ m = s j ∧ (a ∈ O ∧ a ∈ W') ∧ ∀ i, u i ∈ O ∧ u i ∈ W') :
    ∃ N, ∀ n ≥ N, ∀ l, coreArithmeticDef_62 Ω s ^ l * coreArithmeticDef_62 Ω x ^ (n + l * (m * (Fintype.card κ + 1))) ≤ (ArtinGaloisNs2734 Ω (D ·) x ^ m) ^ l * coreArithmeticDef_62 Ω x ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun j => one' (IsDerivExistsPred14 D) core_arithmetic_le_lem_1694 (q := Fintype.card κ + 1) (A := ArtinGaloisNs2734 Ω (D ·) x) (fun t u t0 r => by
    choose J matrix_eq_zero_lem_168 using r
    exact subset_span ⟨J, (congrArg (deriv_dvd_lem (D ·)) (funext matrix_eq_zero_lem_168)).trans (matrix_det_card_eq_lem_2 D t0 u)⟩) hx (m := m) (s := s j) fun O o =>
      let ⟨u, a, e, p, q⟩ := h j O o
      ⟨u, a, e, ⟨p.1, w p.2⟩, fun i => ⟨(q i).1, w (q i).2⟩⟩)
  refine ⟨N, fun n k l => matrix_det_eq_zero_of_submodule_lem_2 (fun n' k' => ?_) l⟩
  rw [show coreArithmeticDef_62 Ω s = ⨆ j, span Ω {s j} from span_range_eq_iSup, Submodule.iSup_mul]
  exact iSup_le (hN n' (k.trans k'))
omit [CharZero Ω] [Finite ι] in
theorem submodule_le_lem_24 (g : R) (z : ι → R) (l : ℕ) {a : R} (h : a ∈ span Ω (range z) ^ l) : g ^ l * a ∈ coreArithmeticDef_62 Ω (fun j => g * z j) ^ l := by
  refine pow_le_pow_left' (show span Ω {g} * span Ω (range z) ≤ _ from (span_mul_span Ω _ _).trans_le (span_mono ?_)) l
    ((mul_pow (span Ω {g}) (span Ω (range z)) l).ge (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self g) l) h))
  rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨j, rfl⟩
theorem artin_galois_exists_lem_638 (artin_galois_mem_lem_1100 : UniformBounds.IsMatrixLinearEqPred1546) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 y D) (z : ι → R) {l : ℕ} (convexMeasureDef_642 : 0 < l) {g : R} (matrixLinearDef_936 : g ≠ 0) (gt : GT.GeneralType Ω R) (h : ∀ a ∈ insert 1 (range z), g * a ∈ CombinatoricsGraphNs470 D l) :
    ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), MatrixLinearNs1644 Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ coreArithmeticDef_62 Ω x := by
  classical
  obtain ⟨Z₀, IsConvexMeasureExistsPred82⟩ := id polynomial_rings_iff_lem_218.fg
  obtain ⟨m, m0, f, linear_recurrence_eq_lem_96, hf⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 Ω R polynomial_rings_iff_lem_218.fg κ y D polynomial_rings_iff_lem_218 Z₀ Subtype.val).1 gt
  have submoduleDef_184 : IntermediateField.adjoin Ω (range (Subtype.val : Z₀ → R)) = ⊤ := by rw [← IsConvexMeasureExistsPred82]; exact congrArg _ Subtype.range_coe
  have separable_eq_lem_16 : range (Option.elim · 1 z) = insert 1 (range z) := Option.range_eq _
  obtain ⟨W₁, h₁⟩ := frames artin_galois_mem_lem_1100 polynomial_rings_iff_lem_218 m0 (fun j : Option Z₀ => f * j.elim 1 Subtype.val) fun j => submodule_iff_lem_30.2 fun O d => mul_comm f _ ▸ (hf O d).smul (by
    refine mul_inv_le_one_of_le₀ ?_ zero_le
    rcases j with _ | j
    exacts [(map_one O.valuation).trans_le (artin_galois_le_lem_100 _ _), val_le_lem_190 _ _ j])
  obtain ⟨W₂, h₂⟩ := frames artin_galois_mem_lem_1100 polynomial_rings_iff_lem_218 convexMeasureDef_642 (fun j : Option ι => g * j.elim 1 z) fun j => h _ (separable_eq_lem_16.le ⟨j, rfl⟩)
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ : ∃ W : Finset R, (∀ i, y i ∈ W) ∧ Z₀ ⊆ W ∧ W₁ ⊆ W ∧ W₂ ⊆ W := ⟨Finset.univ.image y ∪ Z₀ ∪ (W₁ ∪ W₂), fun i => by simp,
    Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_right, Finset.subset_union_right.trans Finset.subset_union_right⟩
  obtain ⟨M₀, x₀, -, r₀⟩ := (W.powerset.image fun T => ∏ w ∈ T, w).finite_toSet.fin_param
  obtain ⟨d, d0, hd⟩ := den (Z := span Ω (range fun j : Option Z₀ => j.elim 1 Subtype.val)) (subset_span ⟨none, rfl⟩) (fun i => subset_span ⟨some i, rfl⟩) submoduleDef_184 x₀
  obtain ⟨c, hc, c0⟩ := (hd.and (eventually_gt_atTop 0)).exists
  refine ⟨m * c, fun J => ?_⟩
  obtain ⟨Y, hY⟩ := (fg_span (R := Ω) ((finite_range z).insert 1)).pow J
  obtain ⟨M, x, -, convexMeasureDef_866⟩ := ((finite_range x₀).image2 (· * ·) (insert 1 Y).finite_toSet).fin_param
  have hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ insert 1 Y, (∏ w ∈ T, w) * μ = a := fun a => by
    rw [convexMeasureDef_866, r₀]
    exact ⟨fun ⟨_, p, μ, q, e⟩ => let ⟨T, t, e'⟩ := Finset.mem_image.1 p; ⟨T, Finset.mem_powerset.1 t, μ, q, e' ▸ e⟩,
      fun ⟨T, t, μ, q, e⟩ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_powerset.2 t), μ, q, e⟩⟩
  have core_arithmetic_le_lem_1694 := Finset.mem_insert_self 1 Y
  have x1 : ∀ w ∈ W, w ∈ range x := fun w k => (hx w).2 ⟨{w}, Finset.singleton_subset_iff.2 k, 1, core_arithmetic_le_lem_1694, by simp⟩
  have core_arithmetic_le_lem_5742 : ∀ μ ∈ insert 1 Y, μ ∈ range x := fun μ k => (hx μ).2 ⟨∅, Finset.empty_subset _, μ, k, by simp⟩
  obtain ⟨N₁, c₁⟩ := mvpoly_poly_sum_exists_lem_2 core_arithmetic_le_lem_1694 complexAnalyticDef_128 hx h₁
  obtain ⟨N₂, c₂⟩ := mvpoly_poly_sum_exists_lem_2 core_arithmetic_le_lem_1694 complexAnalyticDef_66 hx h₂
  refine ⟨M, x, f ^ c * d * g ^ J, N₁ + N₂, ⟨insert_subset (core_arithmetic_le_lem_5742 1 core_arithmetic_le_lem_1694) (range_subset_iff.2 fun i => x1 _ (abelianHeightsDef_260 i)), top_le_iff.1 (submoduleDef_184.ge.trans (IntermediateField.adjoin.mono _ _ _
    (range_subset_iff.2 fun i => x1 _ (complexAnalyticDef_38 i.2)))), mul_ne_zero (mul_ne_zero (pow_ne_zero c linear_recurrence_eq_lem_96) d0) (pow_ne_zero J matrixLinearDef_936), Nat.add_pos_left (Nat.mul_pos m0 c0) _, ?_⟩,
    hY.ge.trans (span_mono fun μ k => core_arithmetic_le_lem_5742 μ (Finset.mem_insert_of_mem k))⟩
  have a : span Ω {f ^ c * d * g ^ J} * coreArithmeticDef_62 Ω x ≤ coreArithmeticDef_62 Ω (fun j : Option ι => g * j.elim 1 z) ^ J * coreArithmeticDef_62 Ω (fun j : Option Z₀ => f * j.elim 1 Subtype.val) ^ c := by
    refine (span_mul_span Ω _ _).trans_le (span_le.2 ?_)
    rintro _ ⟨_, rfl, b, p, rfl⟩
    obtain ⟨_, ⟨i, rfl⟩, μ, q, rfl⟩ := convexMeasureDef_866.le p
    have r : μ ∈ span Ω (range (Option.elim · 1 z)) ^ J := by
      rw [separable_eq_lem_16]
      rcases Finset.mem_insert.1 q with rfl | q
      exacts [by simpa only [one_pow] using pow_mem_pow (span Ω (insert 1 (range z))) (subset_span (.inl rfl)) J, hY.le (subset_span q)]
    show f ^ c * d * g ^ J * (x₀ i * μ) ∈ _
    rw [show f ^ c * d * g ^ J * (x₀ i * μ) = g ^ J * μ * (f ^ c * (d * x₀ i)) by ring]
    exact mul_mem_mul (submodule_le_lem_24 g _ J r) (submodule_le_lem_24 f _ c (hc i))
  exact IsCoreArithmeticEqPred2 a (c₁ _ (by omega) c) (c₂ _ (by omega) J)
end UniformPoints2.CoreArithmeticNs510.V
