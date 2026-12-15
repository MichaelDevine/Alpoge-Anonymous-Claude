module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinDedekindLSeries.PolynomialRingsNs52.CombinatoricsGraphMetricNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

abbrev CombinatoricsGraphStruct6 (I : Finset CombinatoricsGraphNs16) : Type := (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))

theorem combinatorics_graph_iff_lem_384 {S : Finset CombinatoricsGraphNs16} {ω ω' : towerBound} : (IsTensorLiouvilleLtPred S) ω ω' ↔ ∀ n ∉ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m
    funext m
    exact h m.1 m.2

theorem combinatorics_graph_iff_lem_488 {S : Finset CombinatoricsGraphNs16} {ω ω' : towerBound} : (coreArithmeticDef_826 S) ω ω' ↔ ∀ n ∈ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : S => ω m) = fun m : S => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : S => ω m) = fun m : S => ω' m
    funext m
    exact h m.1 m.2

theorem combinatorics_graph_prop_lem_300 {g : Equiv.Perm towerBound} {S : Finset CombinatoricsGraphNs16} (h₁ : ∀ ω, ∀ n ∉ S, g ω n = ω n)
    (h₂ : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → ∀ n ∈ S, g ω n = g ω' n) : Renaming g S :=
  ⟨fun ω => combinatorics_graph_iff_lem_384.2 (h₁ ω), fun ω ω' h => combinatorics_graph_iff_lem_488.2 (h₂ ω ω' (combinatorics_graph_iff_lem_488.1 h))⟩

def core_arithmetic_exists_of_log_surj_lem (I : Finset CombinatoricsGraphNs16) (ω : towerBound) (x : CombinatoricsGraphStruct6 I) : towerBound := fun n => if h : n ∈ I then x ⟨n, h⟩ else ω n

theorem combinatorics_graph_lt_lem_502 (I : Finset CombinatoricsGraphNs16) (ω : towerBound) : core_arithmetic_exists_of_log_surj_lem I ω (IsPrimeLePred116 I ω) = ω := by
  funext n
  unfold core_arithmetic_exists_of_log_surj_lem IsPrimeLePred116
  split_ifs <;> rfl

theorem combinatorics_graph_eq_lem_5580 (I : Finset CombinatoricsGraphNs16) (ω : towerBound) (x : CombinatoricsGraphStruct6 I) : IsPrimeLePred116 I (core_arithmetic_exists_of_log_surj_lem I ω x) = x := by
  funext n
  simp [core_arithmetic_exists_of_log_surj_lem, IsPrimeLePred116, n.2]

theorem combinatorics_graph_mem_lem_198 {I : Finset CombinatoricsGraphNs16} (ω : towerBound) (x : CombinatoricsGraphStruct6 I) {n : CombinatoricsGraphNs16} (h : n ∉ I) : core_arithmetic_exists_of_log_surj_lem I ω x n = ω n := by
  simp [core_arithmetic_exists_of_log_surj_lem, h]

theorem combinatorics_graph_eq_lem_1800 {I : Finset CombinatoricsGraphNs16} (ω : towerBound) (x : CombinatoricsGraphStruct6 I) {n : CombinatoricsGraphNs16} (h : n ∈ I) : core_arithmetic_exists_of_log_surj_lem I ω x n = x ⟨n, h⟩ := by
  simp [core_arithmetic_exists_of_log_surj_lem, h]

theorem combinatorics_graph_lt_lem_558 (I : Finset CombinatoricsGraphNs16) (ω : towerBound) (x y : CombinatoricsGraphStruct6 I) : core_arithmetic_exists_of_log_surj_lem I (core_arithmetic_exists_of_log_surj_lem I ω x) y = core_arithmetic_exists_of_log_surj_lem I ω y := by
  funext n
  unfold core_arithmetic_exists_of_log_surj_lem
  split_ifs <;> rfl

def mvpolyPolyDef_18 (I : Finset CombinatoricsGraphNs16) (Φ : towerBound → Equiv.Perm (CombinatoricsGraphStruct6 I))
    (hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω') : Equiv.Perm towerBound where
  toFun ω := core_arithmetic_exists_of_log_surj_lem I ω (Φ ω (IsPrimeLePred116 I ω))
  invFun ω := core_arithmetic_exists_of_log_surj_lem I ω ((Φ ω).symm (IsPrimeLePred116 I ω))
  left_inv ω := by
    have h : Φ (core_arithmetic_exists_of_log_surj_lem I ω (Φ ω (IsPrimeLePred116 I ω))) = Φ ω := hΦ _ _ fun n hn => combinatorics_graph_mem_lem_198 _ _ hn
    simp only [h, combinatorics_graph_eq_lem_5580, Equiv.symm_apply_apply, combinatorics_graph_lt_lem_558, combinatorics_graph_lt_lem_502]
  right_inv ω := by
    have h : Φ (core_arithmetic_exists_of_log_surj_lem I ω ((Φ ω).symm (IsPrimeLePred116 I ω))) = Φ ω := hΦ _ _ fun n hn => combinatorics_graph_mem_lem_198 _ _ hn
    simp only [h, combinatorics_graph_eq_lem_5580, Equiv.apply_symm_apply, combinatorics_graph_lt_lem_558, combinatorics_graph_lt_lem_502]

section Twist

variable {I : Finset CombinatoricsGraphNs16} {Φ : towerBound → Equiv.Perm (CombinatoricsGraphStruct6 I)} {hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω'}

theorem combinatorics_graph_eq_lem_1506 (ω : towerBound) : mvpolyPolyDef_18 I Φ hΦ ω = core_arithmetic_exists_of_log_surj_lem I ω (Φ ω (IsPrimeLePred116 I ω)) := rfl

theorem combinatorics_graph_mem_lem_154 (ω : towerBound) : (mvpolyPolyDef_18 I Φ hΦ).symm ω = core_arithmetic_exists_of_log_surj_lem I ω ((Φ ω).symm (IsPrimeLePred116 I ω)) := rfl

theorem combinatorics_graph_prop_lem_890 {S : Finset CombinatoricsGraphNs16} (hIS : I ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → Φ ω = Φ ω') :
    Renaming (mvpolyPolyDef_18 I Φ hΦ) S := by
  refine combinatorics_graph_prop_lem_300 (fun ω n hn => combinatorics_graph_mem_lem_198 _ _ fun h => hn (hIS h)) fun ω ω' h n hn => ?_
  rw [combinatorics_graph_eq_lem_1506, combinatorics_graph_eq_lem_1506, hS ω ω' h]
  have hx : IsPrimeLePred116 I ω = IsPrimeLePred116 I ω' := funext fun m => h m.1 (hIS m.2)
  rw [hx]
  by_cases hn' : n ∈ I
  · rw [combinatorics_graph_eq_lem_1800 _ _ hn', combinatorics_graph_eq_lem_1800 _ _ hn']
  · rw [combinatorics_graph_mem_lem_198 _ _ hn', combinatorics_graph_mem_lem_198 _ _ hn', h n hn]

end Twist

def mvpolyPolyDef_574 (D : Finset CombinatoricsGraphNs16) (σ : towerBound → (n : CombinatoricsGraphNs16) → Equiv.Perm (Fin (ConvexMeasureTypeclass.size n)))
    (hD : ∀ ω n, n ∉ D → σ ω n = 1) (hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω') : Equiv.Perm towerBound where
  toFun ω n := σ ω n (ω n)
  invFun ω n := (σ ω n).symm (ω n)
  left_inv ω := by
    have h : σ (fun n => σ ω n (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have h : σ (fun n => (σ ω n).symm (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.apply_symm_apply]

section CoreArithmeticNs1612

variable {D : Finset CombinatoricsGraphNs16} {σ : towerBound → (n : CombinatoricsGraphNs16) → Equiv.Perm (Fin (ConvexMeasureTypeclass.size n))}
  {hD : ∀ ω n, n ∉ D → σ ω n = 1} {hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω'}

theorem combinatorics_graph_eq_lem_5454 (ω : towerBound) (n : CombinatoricsGraphNs16) : mvpolyPolyDef_574 D σ hD hσ ω n = σ ω n (ω n) := rfl

theorem combinatorics_graph_eq_lem_2062 (ω : towerBound) (n : CombinatoricsGraphNs16) : (mvpolyPolyDef_574 D σ hD hσ).symm ω n = (σ ω n).symm (ω n) := rfl

theorem combinatorics_graph_eq_lem_2462 (ω : towerBound) {n : CombinatoricsGraphNs16} (hn : n ∉ D) : mvpolyPolyDef_574 D σ hD hσ ω n = ω n := by
  rw [combinatorics_graph_eq_lem_5454, hD ω n hn]
  rfl

theorem combinatorics_graph_mem_lem_70 (ω : towerBound) {n : CombinatoricsGraphNs16} (hn : n ∉ D) : (mvpolyPolyDef_574 D σ hD hσ).symm ω n = ω n := by
  rw [combinatorics_graph_eq_lem_2062, hD ω n hn]
  rfl

theorem combinatorics_graph_prop_lem_638 {S : Finset CombinatoricsGraphNs16} (h_mem_hyp_3828 : D ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → σ ω = σ ω') :
    Renaming (mvpolyPolyDef_574 D σ hD hσ) S := by
  refine combinatorics_graph_prop_lem_300 (fun ω n hn => combinatorics_graph_eq_lem_2462 ω fun h => hn (h_mem_hyp_3828 h)) fun ω ω' h n hn => ?_
  rw [combinatorics_graph_eq_lem_5454, combinatorics_graph_eq_lem_5454, hS ω ω' h, h n hn]

end CoreArithmeticNs1612

end ArtinDedekindLSeries.PolynomialRingsNs52.CombinatoricsGraphMetricNs
