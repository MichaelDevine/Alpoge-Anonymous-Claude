import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.Galois.GaloisIntermediateFieldNumberField13

namespace AuxNs4304

open Matrix Submodule aux_sym_9224.aux_sym_7783 aux_sym_9224.AuxNs3469

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem aux_iff_lem_1391 {w : ι → F} : w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h => by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

theorem matrix_iff_of_submodule_lem [DecidableEq ι] {W : Submodule F (ι → F)} : (∀ v, (∀ r ∈ R, v ⬝ᵥ r = 0) → v ∈ W) ↔
    ∃ P : Matrix ι ι F, ∀ i, P i ∈ span F R ∧ (fun j => (if j = i then 1 else 0) - P j i) ∈ W := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ v k => ?_⟩
  · let U : Submodule F (ι → F) := ⨅ r ∈ R, LinearMap.ker (dotProductBilin F F r)
    have mem (v) : v ∈ U ↔ ∀ r ∈ R, v ⬝ᵥ r = 0 := by simp [U, dotProduct_comm v]
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    refine ⟨1 - LinearMap.toMatrix' (U.subtype ∘ₗ π), fun i => ⟨aux_iff_lem_1391.2 fun d k => ?_, ?_⟩⟩
    · have := congrArg (·.1 i) (LinearMap.congr_fun hπ ⟨d, (mem d).2 k⟩)
      rw [dotProduct_comm]
      change ((1 - LinearMap.toMatrix' (U.subtype ∘ₗ π)) *ᵥ d) i = 0
      rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      exact sub_eq_zero.2 this.symm
    · convert h _ ((mem _).1 (π (Pi.single i 1)).2) using 2 with j
      simp [Matrix.one_apply]
  · convert W.sum_mem fun i (_ : i ∈ Finset.univ) => W.smul_mem (v i) (h i).2 using 1
    funext j
    have := aux_iff_lem_1391.1 (h j).1 v k
    simp only [dotProduct] at this
    simp [mul_sub, this]

end

open SchemeGaloisNs

theorem list_eq_lem_45 {t : ℕ} (v : Fin t → aux_sym_4014) : aux_decl_546 t (List.ofFn v) = v := funext fun i => by simp [aux_decl_546]

theorem list_eq_lem_27 {t : ℕ} (f : ℕ → aux_sym_4014) : aux_decl_546 t ((List.range t).map f) = fun i : Fin t => f i :=
  funext fun i => by simp [aux_decl_546]

theorem list_sum_eq_lem_8 (t : ℕ) (a b : List aux_sym_4014) :
    aux_decl_546 t a ⬝ᵥ aux_decl_546 t b = ((List.range t).map fun i => a.getD i 0 * b.getD i 0).sum :=
  Fin.sum_univ_eq_sum_range (fun i => a.getD i 0 * b.getD i 0) t

theorem aux_iff_lem_699 {t : ℕ} {p : (Fin t → aux_sym_4014) → Prop} : (∀ v, p v) ↔ ∀ v, p (aux_decl_546 t v) :=
  ⟨fun h _ => h _, fun h v => list_eq_lem_45 v ▸ h _⟩

theorem list_sum_iff_lem {t : ℕ} {w : List aux_sym_4014} {R : List (List aux_sym_4014)} :
    aux_decl_546 t w ∈ span aux_sym_4014 (aux_decl_546 t '' {r | r ∈ R}) ↔ ∃ c : List (aux_sym_4014 × List aux_sym_4014), (∀ x ∈ c, x.2 ∈ R) ∧
      ∀ i ∈ List.range t, w.getD i 0 = (c.map fun x => x.1 * x.2.getD i 0).sum := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => ?_⟩
  · obtain ⟨n, a, r, e⟩ := mem_span_set'.1 h
    choose s hs aux_sym_4847 using fun j => (r j).2
    refine ⟨List.ofFn fun j => (a j, s j), List.forall_mem_ofFn_iff.2 hs, fun i hi => ?_⟩
    simpa [← aux_sym_4847, aux_decl_546, List.sum_ofFn] using (congrFun e ⟨i, List.mem_range.1 hi⟩).symm
  · convert list_sum_mem (l := c.map fun x => x.1 • aux_decl_546 t x.2) (List.forall_mem_map.2 fun x hx =>
      (span aux_sym_4014 (aux_decl_546 t '' {r | r ∈ R})).smul_mem _ (subset_span ⟨_, h x hx, rfl⟩)) using 1
    funext i
    simpa [aux_decl_546, Pi.list_sum_apply, Function.comp_def] using e i (List.mem_range.2 i.2)

theorem list_iff_lem_12 {t : ℕ} {R S : List (List aux_sym_4014)} :
    (∀ v, (∀ r ∈ R, v ⬝ᵥ aux_decl_546 t r = 0) ↔ v ∈ span aux_sym_4014 (aux_decl_546 t '' {r | r ∈ S})) ↔ ∃ P : List (List aux_sym_4014),
      (∀ i ∈ List.range t, aux_decl_546 t (P.getD i []) ∈ span aux_sym_4014 (aux_decl_546 t '' {r | r ∈ R}) ∧
        aux_decl_546 t ((List.range t).map fun j => (if j = i then 1 else 0) - (P.getD j []).getD i 0) ∈
          span aux_sym_4014 (aux_decl_546 t '' {r | r ∈ S})) ∧ ∀ r ∈ R, ∀ s ∈ S, aux_decl_546 t r ⬝ᵥ aux_decl_546 t s = 0 := by
  have k := matrix_iff_of_submodule_lem (R := aux_decl_546 t '' {r | r ∈ R}) (W := span aux_sym_4014 (aux_decl_546 t '' {r | r ∈ S}))
  simp only [list_eq_lem_27, List.mem_range]
  refine ⟨fun h => ?_, fun ⟨P, h, h'⟩ v => ⟨fun o => k.2 ⟨fun i => aux_decl_546 t (P.getD i []), fun i =>
    ⟨(h i i.2).1, ?_⟩⟩ v (Set.forall_mem_image.2 o), fun o r hr => (dotProduct_comm _ _).trans
      (aux_iff_lem_1391.1 o _ (Set.forall_mem_image.2 (h' r hr)))⟩⟩
  · obtain ⟨P, hP⟩ := k.1 fun v o => (h v).1 fun r hr => o _ ⟨r, hr, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (P i), fun i hi => ⟨?_, ?_⟩, fun r hr s hs =>
      (dotProduct_comm _ _).trans ((h _).2 (subset_span ⟨s, hs, rfl⟩) r hr)⟩
    · simpa [hi, list_eq_lem_45] using (hP ⟨i, hi⟩).1
    · simpa [hi, Fin.ext_iff] using (hP ⟨i, hi⟩).2
  · simp only [Fin.ext_iff]
    exact (h i i.2).2

variable [Primcodable aux_sym_4014] [ComputableClass]

theorem list_mem_lem_11 : ComputablePred fun x : ℕ × List aux_sym_4014 × List (List aux_sym_4014) =>
    aux_decl_546 x.1 x.2.1 ∈ span aux_sym_4014 (aux_decl_546 x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List aux_sym_4014 × List (List aux_sym_4014)) × List (aux_sym_4014 × List aux_sym_4014) => (∀ x ∈ y.2, x.2 ∈ y.1.2.2) ∧
      ∀ i ∈ List.range y.1.1, y.1.2.1.getD i 0 = (y.2.map fun x => x.1 * x.2.getD i 0).sum := by h_step_26065
  have no : ComputablePred fun y : (ℕ × List aux_sym_4014 × List (List aux_sym_4014)) × List aux_sym_4014 => ¬ ((∀ r ∈ y.1.2.2,
      aux_decl_546 y.1.1 y.2 ⬝ᵥ aux_decl_546 y.1.1 r = 0) → aux_decl_546 y.1.1 y.2 ⬝ᵥ aux_decl_546 y.1.1 y.1.2.1 = 0) := by
    simp only [list_sum_eq_lem_8]
    h_step_26065
  refine ComputablePred.computable_iff_re_compl_re'.2
    ⟨(aux_exists_lem_440 yes).of_eq fun x => (list_sum_iff_lem (t := x.1) (w := x.2.1) (R := x.2.2)).symm,
      (aux_exists_lem_440 no).of_eq fun x => ?_⟩
  rw [aux_iff_lem_1391, aux_iff_lem_699, not_forall]
  simp only [Set.forall_mem_image]
  rfl

theorem mem_of_computable_list_lem_6 {A : Type} [Primcodable A] {t : A → ℕ} {w : A → List aux_sym_4014} {R : A → List (List aux_sym_4014)}
    (ht : Computable t) (hw : Computable w) (hR : Computable R) :
    ComputablePred fun a => aux_decl_546 (t a) (w a) ∈ span aux_sym_4014 (aux_decl_546 (t a) '' {r | r ∈ R a}) :=
  (aux_lem_18339 list_mem_lem_11 (ht.pair (hw.pair hR)) :)

theorem aux_iff_lem_934 : ComputablePred fun x : ℕ × List (List aux_sym_4014) × List (List aux_sym_4014) => ∀ v : Fin x.1 → aux_sym_4014,
    (∀ r ∈ x.2.1, v ⬝ᵥ aux_decl_546 x.1 r = 0) ↔ v ∈ span aux_sym_4014 (aux_decl_546 x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List (List aux_sym_4014) × List (List aux_sym_4014)) × List (List aux_sym_4014) =>
      (∀ i ∈ List.range y.1.1, aux_decl_546 y.1.1 (y.2.getD i []) ∈ span aux_sym_4014 (aux_decl_546 y.1.1 '' {r | r ∈ y.1.2.1}) ∧
        aux_decl_546 y.1.1 ((List.range y.1.1).map fun j => (if j = i then 1 else 0) - (y.2.getD j []).getD i 0) ∈
          span aux_sym_4014 (aux_decl_546 y.1.1 '' {r | r ∈ y.1.2.2})) ∧
        ∀ r ∈ y.1.2.1, ∀ s ∈ y.1.2.2, aux_decl_546 y.1.1 r ⬝ᵥ aux_decl_546 y.1.1 s = 0 := by
    refine aux_lem_30575 (mem_of_computable_list_lem ?_ (by fun_prop)) (by simp only [list_sum_eq_lem_8]; h_step_26065)
    refine aux_lem_30575 (mem_of_computable_list_lem_6 (by fun_prop) (by fun_prop) (by fun_prop))
      (mem_of_computable_list_lem_6 (by fun_prop) ?_ (by fun_prop))
    refine aux_sym_9224.aux_sym_7783.map (by fun_prop) ?_
    exact computable_lem_420 (aux_sym_9224.aux_sym_7783.aux_lem_591 (by h_step_26065) (.const 1) (.const 0)) (by fun_prop)
  have no : ComputablePred fun y : (ℕ × List (List aux_sym_4014) × List (List aux_sym_4014)) × List aux_sym_4014 => ¬ ((∀ r ∈ y.1.2.1,
      aux_decl_546 y.1.1 y.2 ⬝ᵥ aux_decl_546 y.1.1 r = 0) ↔ aux_decl_546 y.1.1 y.2 ∈ span aux_sym_4014 (aux_decl_546 y.1.1 '' {r | r ∈ y.1.2.2})) :=
    (aux_iff_lem_1852 (by simp only [list_sum_eq_lem_8]; h_step_26065) (mem_of_computable_list_lem_6 (by fun_prop) .snd (by fun_prop))).not
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨(aux_exists_lem_440 yes).of_eq fun x =>
    (list_iff_lem_12 (t := x.1) (R := x.2.1) (S := x.2.2)).symm,
    (aux_exists_lem_440 no).of_eq fun x => by rw [aux_iff_lem_699, not_forall]⟩

end AuxNs4304
