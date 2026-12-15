module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmeticNs1936

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def prodDef_68 (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_lt_lem_44 (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (combinatoricsGraphDef_466 row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, combinatoricsGraphDef_466] <;> ring

def coreArithmeticDef_1280 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma core_arithmetic_eq_lem_11312 (row sd b c : Bool) (cut int : Bool → V) :
    coreArithmeticDef_1280 row cut int (tensorLiouvilleDef_30 (combinatoricsGraphDef_466 row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_eq_lem_2488 [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (coreArithmeticDef_1280 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => coreArithmeticDef_1280 row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (tensorLiouvilleDef_30 (combinatoricsGraphDef_466 row false !t) !row),
    fun sd => u (tensorLiouvilleDef_30 (combinatoricsGraphDef_466 row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [core_arithmetic_eq_lem_11312]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma core_arithmetic_eq_of_sum_lem_2 {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma core_arithmetic_eq_of_sum_lem_8 {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (CombinatoricsGraphAlgNs : O → Prop)
    (h : card {o // CombinatoricsGraphAlgNs o} = card M) : ∃ matrix_linear_exists_lem_470 : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ CombinatoricsGraphAlgNs o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (matrix_linear_exists_lem_470 o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : CombinatoricsGraphAlgNs o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : CombinatoricsGraphAlgNs o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra coeff_ne_zero_of_val_lem
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : CombinatoricsGraphAlgNs o
    · simp [c]
    · simp [c, hf z coeff_ne_zero_of_val_lem o c]

lemma sum_prod_eq_lem_172 {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have matrix_abs_le_lem_10 : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (matrix_abs_le_lem_10 c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => matrix_abs_le_lem_10 c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}

def CoreArithmeticNs1118 (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → ArtinGaloisJoinNs l) → ConvexMeasureNs1494, (∀ sd, CoreArithmeticNs1936 D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (combinatoricsGraphDef_466 row sd p.1) p.2) θ)

lemma CoreArithmeticNs1118.mono {s' : ℕ} (h : CoreArithmeticNs1118 D j s row M ψ) (hs : s ≤ s') : CoreArithmeticNs1118 D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma CoreArithmeticNs1118.core_arithmetic_eq_lem_23790 (h : CoreArithmeticNs1118 D j s row M ψ) :
    CoreArithmeticNs1936 D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (combinatoricsGraphDef_466 row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact CoreArithmeticNs1582.polynomialRingsDef_42 _)
  exact ((CoreArithmeticNs1936.sum_prod_mem_of_mvpoly_poly_lem side).core_arithmetic_prop_lem_8.mono (by simp)).congr fun a => h2 _

lemma CoreArithmeticNs1118.core_arithmetic_prop_lem_26 (h : CoreArithmeticNs1936 D j s fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    CoreArithmeticNs1118 D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    prodDef_68 row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (propIndicator (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => CoreArithmeticNs1582.polynomialRingsDef_42 _).mono (by omega)
    · exact (CoreArithmeticNs1936.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_exists_lem_338]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, prodDef_68, combinatoricsGraphDef_466]

abbrev CoreArithmeticNs4006 := Option (Fin 4 ⊕ Bool × Fin 5)
def coreArithmeticDef_584 {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : CoreArithmeticNs4006 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def sumProdDef (B : Fin 4 → (CoreArithmeticNs4006 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (x : Fin 4 → Fin 4 → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → ArtinGaloisJoinNs l, ∏ v, B v (coreArithmeticDef_584 θ (x v) fun c => u (tensorLiouvilleDef_30 v c))

def coreArithmeticDef_1582 (B : Fin 4 → (CoreArithmeticNs4006 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (row sd : Bool) (x : Bool × Fin 4 → ArtinGaloisJoinNs l)
    (z : Option (Bool × Fin 5) → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 :=
  ∑ i : Fin 5 → ArtinGaloisJoinNs l, ∏ b, B (combinatoricsGraphDef_466 row sd b)
    (coreArithmeticDef_584 (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (CoreArithmeticNs4006 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}

omit [Val] in
lemma sum_prod_eq_lem_126 (row : Bool) (x : Fin 4 → Fin 4 → ArtinGaloisJoinNs l) :
    sumProdDef B x = ∑ z, ∏ sd, coreArithmeticDef_1582 B row sd (fun p => x (combinatoricsGraphDef_466 row sd p.1) p.2) z := by
  simp only [sumProdDef, sum_eq_lem_2488 row, prod_lt_lem_44 row, core_arithmetic_eq_lem_11312]
  exact (core_arithmetic_eq_of_sum_lem_2 _).trans (sum_congr rfl fun z _ => sum_prod_eq_lem_138 fun sd (i : Fin 5 → ArtinGaloisJoinNs l) =>
    ∏ b, B (combinatoricsGraphDef_466 row sd b) (coreArithmeticDef_584 (z none) (x (combinatoricsGraphDef_466 row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma core_arithmetic_eq_lem_6980 (hB : ∀ v, CoreArithmeticNs1936 D j s (B v)) (matrix_linear_exists_lem_470 : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    CoreArithmeticNs1936 D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → ArtinGaloisJoinNs l =>
      coreArithmeticDef_1582 B row sd (fun p => a (.inl p)) fun o => (matrix_linear_exists_lem_470 o).elim 0 fun m => a (.inr m) := by
  have coreArithmeticDef_2316 := fun b => (hB (combinatoricsGraphDef_466 row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => coreArithmeticDef_584 ((matrix_linear_exists_lem_470 none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (matrix_linear_exists_lem_470 (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact CoreArithmeticNs1582.opt _ _
      · exact CoreArithmeticNs1582.polynomialRingsDef_42 _
      · by_cases e : c = row <;> simp only [coreArithmeticDef_584, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [CoreArithmeticNs1582.polynomialRingsDef_42 _, CoreArithmeticNs1582.opt _ _])
  exact ((CoreArithmeticNs1936.sum_prod_mem_of_mvpoly_poly_lem coreArithmeticDef_2316).core_arithmetic_prop_lem_8.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma core_arithmetic_eq_zero_lem_610 {matrix_linear_le_lem_378 : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ matrix_linear_le_lem_378 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : coreArithmeticDef_1582 B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ matrix_linear_le_lem_378 q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [coreArithmeticDef_584] using this

lemma CoreArithmeticNs1118.core_arithmetic_prop_lem_2 (hB : ∀ v, CoreArithmeticNs1936 D j s (B v)) (matrix_linear_le_lem_378 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ matrix_linear_le_lem_378 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, matrix_linear_le_lem_378 p.2} = card M) :
    CoreArithmeticNs1118 D j (5 * 2 ^ l + 2 * s) row M (sumProdDef B) := by
  obtain ⟨matrix_linear_exists_lem_470, hrd⟩ := core_arithmetic_eq_of_sum_lem_8 (V := ArtinGaloisJoinNs l) (K := ConvexMeasureNs1494) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, matrix_linear_le_lem_378 p.2) (by convert hM)
  refine ⟨_, core_arithmetic_eq_lem_6980 hB matrix_linear_exists_lem_470 row, fun x => ?_⟩
  rw [sum_prod_eq_lem_126 row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact core_arithmetic_eq_zero_lem_610 h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
