import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.ArtinGalois.LinearRecurrenceNs142ConvexMeasureCone

namespace CoreArithmeticNs2522

open Matrix Submodule LinearRecurrenceNs142.LinearRecurrenceNatNs8 LinearRecurrenceNs142.ArtinGaloisNs1542

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem linear_recurrence_iff_lem_74 {w : ι → F} : w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h => by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

theorem matrix_mem_of_submodule_lem_2 [DecidableEq ι] {W : Submodule F (ι → F)} : (∀ v, (∀ r ∈ R, v ⬝ᵥ r = 0) → v ∈ W) ↔
    ∃ P : Matrix ι ι F, ∀ i, P i ∈ span F R ∧ (fun j => (if j = i then 1 else 0) - P j i) ∈ W := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ v k => ?_⟩
  · let U : Submodule F (ι → F) := ⨅ r ∈ R, LinearMap.ker (dotProductBilin F F r)
    have mem (v) : v ∈ U ↔ ∀ r ∈ R, v ⬝ᵥ r = 0 := by simp [U, dotProduct_comm v]
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    refine ⟨1 - LinearMap.toMatrix' (U.subtype ∘ₗ π), fun i => ⟨linear_recurrence_iff_lem_74.2 fun d k => ?_, ?_⟩⟩
    · have := congrArg (·.1 i) (LinearMap.congr_fun hπ ⟨d, (mem d).2 k⟩)
      rw [dotProduct_comm]
      change ((1 - LinearMap.toMatrix' (U.subtype ∘ₗ π)) *ᵥ d) i = 0
      rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      exact sub_eq_zero.2 this.symm
    · convert h _ ((mem _).1 (π (Pi.single i 1)).2) using 2 with j
      simp [Matrix.one_apply]
  · convert W.sum_mem fun i (_ : i ∈ Finset.univ) => W.smul_mem (v i) (h i).2 using 1
    funext j
    have := linear_recurrence_iff_lem_74.1 (h j).1 v k
    simp only [dotProduct] at this
    simp [mul_sub, this]

end

open SchemesCurvesGaloisNs4

theorem linear_recurrence_eq_lem_964 {t : ℕ} (v : Fin t → AlgebraicNumbers) : card_prod_exists_lem t (List.ofFn v) = v := funext fun i => by simp [card_prod_exists_lem]

theorem linear_recurrence_eq_lem_648 {t : ℕ} (f : ℕ → AlgebraicNumbers) : card_prod_exists_lem t ((List.range t).map f) = fun i : Fin t => f i :=
  funext fun i => by simp [card_prod_exists_lem]

theorem linear_recurrence_eq_lem_386 (t : ℕ) (a b : List AlgebraicNumbers) :
    card_prod_exists_lem t a ⬝ᵥ card_prod_exists_lem t b = ((List.range t).map fun i => a.getD i 0 * b.getD i 0).sum :=
  Fin.sum_univ_eq_sum_range (fun i => a.getD i 0 * b.getD i 0) t

theorem abs_iff_lem_76 {t : ℕ} {p : (Fin t → AlgebraicNumbers) → Prop} : (∀ v, p v) ↔ ∀ v, p (card_prod_exists_lem t v) :=
  ⟨fun h _ => h _, fun h v => linear_recurrence_eq_lem_964 v ▸ h _⟩

theorem linear_recurrence_mem_of_abs_lem {t : ℕ} {w : List AlgebraicNumbers} {R : List (List AlgebraicNumbers)} :
    card_prod_exists_lem t w ∈ span AlgebraicNumbers (card_prod_exists_lem t '' {r | r ∈ R}) ↔ ∃ c : List (AlgebraicNumbers × List AlgebraicNumbers), (∀ x ∈ c, x.2 ∈ R) ∧
      ∀ i ∈ List.range t, w.getD i 0 = (c.map fun x => x.1 * x.2.getD i 0).sum := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => ?_⟩
  · obtain ⟨n, a, r, e⟩ := mem_span_set'.1 h
    choose s hs sum_eq_lem_1098 using fun j => (r j).2
    refine ⟨List.ofFn fun j => (a j, s j), List.forall_mem_ofFn_iff.2 hs, fun i hi => ?_⟩
    simpa [← sum_eq_lem_1098, card_prod_exists_lem, List.sum_ofFn] using (congrFun e ⟨i, List.mem_range.1 hi⟩).symm
  · convert list_sum_mem (l := c.map fun x => x.1 • card_prod_exists_lem t x.2) (List.forall_mem_map.2 fun x hx =>
      (span AlgebraicNumbers (card_prod_exists_lem t '' {r | r ∈ R})).smul_mem _ (subset_span ⟨_, h x hx, rfl⟩)) using 1
    funext i
    simpa [card_prod_exists_lem, Pi.list_sum_apply, Function.comp_def] using e i (List.mem_range.2 i.2)

theorem abs_eq_zero_lem_332 {t : ℕ} {R S : List (List AlgebraicNumbers)} :
    (∀ v, (∀ r ∈ R, v ⬝ᵥ card_prod_exists_lem t r = 0) ↔ v ∈ span AlgebraicNumbers (card_prod_exists_lem t '' {r | r ∈ S})) ↔ ∃ P : List (List AlgebraicNumbers),
      (∀ i ∈ List.range t, card_prod_exists_lem t (P.getD i []) ∈ span AlgebraicNumbers (card_prod_exists_lem t '' {r | r ∈ R}) ∧
        card_prod_exists_lem t ((List.range t).map fun j => (if j = i then 1 else 0) - (P.getD j []).getD i 0) ∈
          span AlgebraicNumbers (card_prod_exists_lem t '' {r | r ∈ S})) ∧ ∀ r ∈ R, ∀ s ∈ S, card_prod_exists_lem t r ⬝ᵥ card_prod_exists_lem t s = 0 := by
  have k := matrix_mem_of_submodule_lem_2 (R := card_prod_exists_lem t '' {r | r ∈ R}) (W := span AlgebraicNumbers (card_prod_exists_lem t '' {r | r ∈ S}))
  simp only [linear_recurrence_eq_lem_648, List.mem_range]
  refine ⟨fun h => ?_, fun ⟨P, h, h'⟩ v => ⟨fun o => k.2 ⟨fun i => card_prod_exists_lem t (P.getD i []), fun i =>
    ⟨(h i i.2).1, ?_⟩⟩ v (Set.forall_mem_image.2 o), fun o r hr => (dotProduct_comm _ _).trans
      (linear_recurrence_iff_lem_74.1 o _ (Set.forall_mem_image.2 (h' r hr)))⟩⟩
  · obtain ⟨P, hP⟩ := k.1 fun v o => (h v).1 fun r hr => o _ ⟨r, hr, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (P i), fun i hi => ⟨?_, ?_⟩, fun r hr s hs =>
      (dotProduct_comm _ _).trans ((h _).2 (subset_span ⟨s, hs, rfl⟩) r hr)⟩
    · simpa [hi, linear_recurrence_eq_lem_964] using (hP ⟨i, hi⟩).1
    · simpa [hi, Fin.ext_iff] using (hP ⟨i, hi⟩).2
  · simp only [Fin.ext_iff]
    exact (h i i.2).2

variable [Primcodable AlgebraicNumbers] [ComputableTypeclass]

theorem abs_mem_of_computable_lem_4 : ComputablePred fun x : ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers) =>
    card_prod_exists_lem x.1 x.2.1 ∈ span AlgebraicNumbers (card_prod_exists_lem x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers)) × List (AlgebraicNumbers × List AlgebraicNumbers) => (∀ x ∈ y.2, x.2 ∈ y.1.2.2) ∧
      ∀ i ∈ List.range y.1.1, y.1.2.1.getD i 0 = (y.2.map fun x => x.1 * x.2.getD i 0).sum := by tac_step_14
  have no : ComputablePred fun y : (ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers)) × List AlgebraicNumbers => ¬ ((∀ r ∈ y.1.2.2,
      card_prod_exists_lem y.1.1 y.2 ⬝ᵥ card_prod_exists_lem y.1.1 r = 0) → card_prod_exists_lem y.1.1 y.2 ⬝ᵥ card_prod_exists_lem y.1.1 y.1.2.1 = 0) := by
    simp only [linear_recurrence_eq_lem_386]
    tac_step_14
  refine ComputablePred.computable_iff_re_compl_re'.2
    ⟨(computable_exists_lem_44 yes).of_eq fun x => (linear_recurrence_mem_of_abs_lem (t := x.1) (w := x.2.1) (R := x.2.2)).symm,
      (computable_exists_lem_44 no).of_eq fun x => ?_⟩
  rw [linear_recurrence_iff_lem_74, abs_iff_lem_76, not_forall]
  simp only [Set.forall_mem_image]
  rfl

theorem computable_abs_mem_lem_2 {A : Type} [Primcodable A] {t : A → ℕ} {w : A → List AlgebraicNumbers} {R : A → List (List AlgebraicNumbers)}
    (ht : Computable t) (hw : Computable w) (hR : Computable R) :
    ComputablePred fun a => card_prod_exists_lem (t a) (w a) ∈ span AlgebraicNumbers (card_prod_exists_lem (t a) '' {r | r ∈ R a}) :=
  (computable_eq_lem_722 abs_mem_of_computable_lem_4 (ht.pair (hw.pair hR)) :)

theorem abs_iff_of_computable_lem : ComputablePred fun x : ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers) => ∀ v : Fin x.1 → AlgebraicNumbers,
    (∀ r ∈ x.2.1, v ⬝ᵥ card_prod_exists_lem x.1 r = 0) ↔ v ∈ span AlgebraicNumbers (card_prod_exists_lem x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers)) × List (List AlgebraicNumbers) =>
      (∀ i ∈ List.range y.1.1, card_prod_exists_lem y.1.1 (y.2.getD i []) ∈ span AlgebraicNumbers (card_prod_exists_lem y.1.1 '' {r | r ∈ y.1.2.1}) ∧
        card_prod_exists_lem y.1.1 ((List.range y.1.1).map fun j => (if j = i then 1 else 0) - (y.2.getD j []).getD i 0) ∈
          span AlgebraicNumbers (card_prod_exists_lem y.1.1 '' {r | r ∈ y.1.2.2})) ∧
        ∀ r ∈ y.1.2.1, ∀ s ∈ y.1.2.2, card_prod_exists_lem y.1.1 r ⬝ᵥ card_prod_exists_lem y.1.1 s = 0 := by
    refine computable_eq_lem_1214 (computable_mem_lem_4 ?_ (by fun_prop)) (by simp only [linear_recurrence_eq_lem_386]; tac_step_14)
    refine computable_eq_lem_1214 (computable_abs_mem_lem_2 (by fun_prop) (by fun_prop) (by fun_prop))
      (computable_abs_mem_lem_2 (by fun_prop) ?_ (by fun_prop))
    refine LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (by fun_prop) ?_
    exact computable_eq_lem_650 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (by tac_step_14) (.const 1) (.const 0)) (by fun_prop)
  have no : ComputablePred fun y : (ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers)) × List AlgebraicNumbers => ¬ ((∀ r ∈ y.1.2.1,
      card_prod_exists_lem y.1.1 y.2 ⬝ᵥ card_prod_exists_lem y.1.1 r = 0) ↔ card_prod_exists_lem y.1.1 y.2 ∈ span AlgebraicNumbers (card_prod_exists_lem y.1.1 '' {r | r ∈ y.1.2.2})) :=
    (computable_iff_lem_34 (by simp only [linear_recurrence_eq_lem_386]; tac_step_14) (computable_abs_mem_lem_2 (by fun_prop) .snd (by fun_prop))).not
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨(computable_exists_lem_44 yes).of_eq fun x =>
    (abs_eq_zero_lem_332 (t := x.1) (R := x.2.1) (S := x.2.2)).symm,
    (computable_exists_lem_44 no).of_eq fun x => by rw [abs_iff_lem_76, not_forall]⟩

end CoreArithmeticNs2522
