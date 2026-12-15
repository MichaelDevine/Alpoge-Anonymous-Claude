module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEqPart3
public import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmeticNs1936Part2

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

def prodDef_68 (row : Bool) (a b : Bool → V) : Fin 4 → V :=
  ![a true, cond row b a false, b true, cond row a b false]

lemma prod_lt_lem_44 (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (combinatoricsGraphDef_466 row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, Fintype.prod_bool, combinatoricsGraphDef_466] <;> ring

def coreArithmeticDef_1280 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma core_arithmetic_eq_lem_11312 (row sd b c : Bool) (cut int : Bool → V) :
    coreArithmeticDef_1280 row cut int (tensorLiouvilleDef_30 (combinatoricsGraphDef_466 row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_eq_lem_2488 [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (coreArithmeticDef_1280 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : (Bool → V) × (Bool → V) => coreArithmeticDef_1280 row p.1 p.2) ?_ _ _
    fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2
    ⟨fun u => (fun b => u (cond row (cond b 1 0) (cond b 3 2)),
    fun b => u (cond row (cond b 3 2) (cond b 1 0))), fun p => ?_, fun u => ?_⟩
  · cases row <;> ext b <;> cases b <;> rfl
  · funext i; fin_cases i <;> cases row <;> rfl

lemma core_arithmetic_eq_of_sum_lem_2 {A B : Type} [Fintype V] [Fintype A] [Fintype B]
    (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p o => o.elim p.1 fun q => p.2 q.1 q.2,
    fun z => (z none, fun a b => z (some (a, b))), fun _ => rfl,
    fun z => funext fun o => by cases o <;> rfl⟩ _ _ fun _ => rfl

lemma core_arithmetic_eq_of_sum_lem_8 {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (CombinatoricsGraphAlgNs : O → Prop)
    (h : card {o // CombinatoricsGraphAlgNs o} = card M) : ∃ matrix_linear_exists_lem_470 : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ CombinatoricsGraphAlgNs o → z o = 0) →
        ∑ z, f z = ∑ θ : M → V, f fun o => (matrix_linear_exists_lem_470 o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  let matrix_linear_exists_lem_470 : O → Option M := fun o => if hc : CombinatoricsGraphAlgNs o then some (e ⟨o, hc⟩) else none
  refine ⟨matrix_linear_exists_lem_470, fun f hf => Eq.symm (Fintype.sum_of_injective (fun θ o => (matrix_linear_exists_lem_470 o).elim 0 θ)
    (fun θ θ' hθ => funext fun m => by simpa [matrix_linear_exists_lem_470, (e.symm m).2] using congrFun hθ (e.symm m))
    _ f (fun z hz => ?_) fun _ => rfl)⟩
  by_contra h0
  refine hz ⟨fun m => z (e.symm m), funext fun o => ?_⟩
  by_cases hc : CombinatoricsGraphAlgNs o
  · simp [matrix_linear_exists_lem_470, hc]
  · simp [matrix_linear_exists_lem_470, hc, hf z h0 o hc]

lemma sum_prod_eq_lem_172 {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') :
    ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  by_cases hz : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c₀, v₀, h₀⟩ := hz
    have hc (c v) (hc : c ≠ c₀) : Φ c v = 0 := by_contra fun h' => hc (h c c₀ v v₀ h' h₀)
    rw [Fintype.sum_eq_single c₀ fun c hc' => prod_eq_zero (mem_univ v₀) (hc c v₀ hc')]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c₀ fun c => hc c v
  · push_neg at hz
    simp [hz, zero_pow, Fintype.card_ne_zero]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool}
  {ψ : (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}

def CoreArithmeticNs1118 (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) :
    Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → ArtinGaloisJoinNs l) → ConvexMeasureNs1494, (∀ sd, CoreArithmeticNs1936 D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (combinatoricsGraphDef_466 row sd p.1) p.2) θ)

lemma CoreArithmeticNs1118.mono {s' : ℕ} (h : CoreArithmeticNs1118 D j s row M ψ) (hs : s ≤ s') : CoreArithmeticNs1118 D j s' row M ψ := by
  obtain ⟨B, hB, hψ⟩ := h
  exact ⟨B, fun sd => (hB sd).mono hs, hψ⟩

lemma CoreArithmeticNs1118.core_arithmetic_eq_lem_23790 (h : CoreArithmeticNs1118 D j s row M ψ) :
    CoreArithmeticNs1936 D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l =>
      ψ fun v t => a (v, t) := by
  obtain ⟨B, hB, hψ⟩ := h
  refine ((CoreArithmeticNs1936.core_arithmetic_prop_lem_8 (B := M) (CoreArithmeticNs1936.sum_prod_mem_of_mvpoly_poly_lem (J := Bool) fun sd => (hB sd).comp
    (t := fun y : Fin 4 × Fin 4 ⊕ M → ArtinGaloisJoinNs l =>
      Sum.elim (fun p => y (.inl (combinatoricsGraphDef_466 row sd p.1, p.2))) fun m => y (.inr m))
    fun i => ?_)).mono (by simp)).congr fun a => hψ _
  rcases i with p | m <;> exact CoreArithmeticNs1582.polynomialRingsDef_42 _

lemma CoreArithmeticNs1118.core_arithmetic_prop_lem_26 (h : CoreArithmeticNs1936 D j s fun a : Fin 4 × Fin 4 → ArtinGaloisJoinNs l => ψ fun v t => a (v, t))
    (hM : card M = 8) :
    CoreArithmeticNs1118 D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  refine ⟨fun sd y => cond sd (propIndicator (∀ m, y (.inr m) = y (.inl (q.symm m))))
      (ψ (prodDef_68 row (fun b t => y (.inl (b, t))) fun b t => y (.inr (q (b, t))))),
    fun sd => ?_, fun x => ?_⟩
  · cases sd
    · refine (h.comp (t := fun (y : Bool × Fin 4 ⊕ M → ArtinGaloisJoinNs l) p =>
        prodDef_68 row (fun b t => y (.inl (b, t))) (fun b t => y (.inr (q (b, t)))) p.1 p.2)
        fun i => ?_).mono (by omega)
      rcases i with ⟨v, t⟩
      fin_cases v <;> cases row <;> exact CoreArithmeticNs1582.polynomialRingsDef_42 _
    · exact (CoreArithmeticNs1936.eq _ _).mono (by simp [hM])
  · simp [propIndicator, ← funext_iff]
    exact congrArg ψ (by funext v; fin_cases v <;> cases row <;> rfl)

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
  simp only [sumProdDef, coreArithmeticDef_1582, Fintype.prod_sum]
  simp_rw [sum_eq_lem_2488 row, prod_lt_lem_44 row, core_arithmetic_eq_lem_11312]
  rw [core_arithmetic_eq_of_sum_lem_2]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => ?_
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

lemma core_arithmetic_eq_lem_6980 (hB : ∀ v, CoreArithmeticNs1936 D j s (B v)) (matrix_linear_exists_lem_470 : Option (Bool × Fin 5) → Option M)
    (row sd : Bool) :
    CoreArithmeticNs1936 D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → ArtinGaloisJoinNs l =>
      coreArithmeticDef_1582 B row sd (fun p => a (.inl p)) fun o => (matrix_linear_exists_lem_470 o).elim 0 fun m => a (.inr m) := by
  refine ((CoreArithmeticNs1936.core_arithmetic_prop_lem_8 (B := Fin 5) (CoreArithmeticNs1936.sum_prod_mem_of_mvpoly_poly_lem (J := Bool) fun b => (hB (combinatoricsGraphDef_466 row sd b)).comp
    (t := fun y : (Bool × Fin 4 ⊕ M) ⊕ Fin 5 → ArtinGaloisJoinNs l =>
      coreArithmeticDef_584 ((matrix_linear_exists_lem_470 none).elim 0 fun m => y (.inl (.inr m)))
      (fun t => y (.inl (.inl (b, t)))) fun c => if c = row then fun q => y (.inr q)
        else fun q => (matrix_linear_exists_lem_470 (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m)))
    fun i => ?_)).mono (by simp)).congr fun a => rfl
  rcases i with _ | (t | ⟨_ | _, q⟩) <;> cases row <;>
    first | exact CoreArithmeticNs1582.polynomialRingsDef_42 _ | exact CoreArithmeticNs1582.opt _ _

omit [Val] in
lemma core_arithmetic_eq_zero_lem_610 {matrix_linear_le_lem_378 : Fin 5 → Prop}
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ matrix_linear_le_lem_378 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : coreArithmeticDef_1582 B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ matrix_linear_le_lem_378 q) :
    z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (fun h' => hi (prod_eq_zero (mem_univ (!t)) h')) q hq
  cases row <;> cases t <;> simpa [coreArithmeticDef_584] using this

lemma CoreArithmeticNs1118.core_arithmetic_prop_lem_2 (hB : ∀ v, CoreArithmeticNs1936 D j s (B v)) (matrix_linear_le_lem_378 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ matrix_linear_le_lem_378 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, matrix_linear_le_lem_378 p.2} = card M) :
    CoreArithmeticNs1118 D j (5 * 2 ^ l + 2 * s) row M (sumProdDef B) := by
  obtain ⟨matrix_linear_exists_lem_470, hrd⟩ := core_arithmetic_eq_of_sum_lem_8 (V := ArtinGaloisJoinNs l) (K := ConvexMeasureNs1494) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, matrix_linear_le_lem_378 p.2) (by convert hM)
  refine ⟨_, fun sd => core_arithmetic_eq_lem_6980 hB matrix_linear_exists_lem_470 row sd,
    fun x => (sum_prod_eq_lem_126 row x).trans (hrd _ fun z hz o hc => ?_)⟩
  rcases o with _ | ⟨t, q⟩
  · simp at hc
  · have hf : coreArithmeticDef_1582 B row false (fun p => x (combinatoricsGraphDef_466 row false p.1) p.2) z ≠ 0 := fun h' =>
      hz (by simp [Fintype.prod_bool, h'])
    exact core_arithmetic_eq_zero_lem_610 h0 hf t (by simpa using hc)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
