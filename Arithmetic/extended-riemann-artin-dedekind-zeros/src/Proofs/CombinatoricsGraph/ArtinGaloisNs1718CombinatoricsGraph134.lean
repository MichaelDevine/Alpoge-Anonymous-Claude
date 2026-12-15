module

public import Proofs.ArtinGalois.ArtinGaloisNs748CoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1718

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

open Classical in
def combinatoricsGraphDef_134 (D : Finset CombinatoricsGraphNs16) (c k m : ℕ) : ℕ :=
  if (k, m) ∈ D then Nat.pair c m
  else if (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D then (Nat.unpair m).2 else m

theorem combinatorics_graph_prop_lem_1220 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k m : ℕ) :
    (k, Nat.pair c m) ∉ D := fun hm =>
  absurd (hc _ hm) (not_lt.2 (Nat.left_le_pair c m))

theorem combinatorics_graph_eq_lem_3170 {D : Finset CombinatoricsGraphNs16} {c k m : ℕ} (h : (k, m) ∈ D) : combinatoricsGraphDef_134 D c k m = Nat.pair c m := by
  simp [combinatoricsGraphDef_134, h]

theorem combinatorics_graph_eq_lem_3848 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {k m : ℕ} (h : (k, m) ∈ D) :
    combinatoricsGraphDef_134 D c k (Nat.pair c m) = m := by
  simp [combinatoricsGraphDef_134, combinatorics_graph_prop_lem_1220 hc k m, h]

theorem combinatorics_graph_eq_lem_4972 {D : Finset CombinatoricsGraphNs16} {c k m : ℕ} (h1 : (k, m) ∉ D)
    (h2 : ¬((Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D)) : combinatoricsGraphDef_134 D c k m = m := by
  unfold combinatoricsGraphDef_134
  rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2)]

theorem combinatorics_graph_prop_lem_376 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) :
    Function.Involutive (combinatoricsGraphDef_134 D c k) := by
  intro m
  by_cases hm : (k, m) ∈ D
  · rw [combinatorics_graph_eq_lem_3170 hm, combinatorics_graph_eq_lem_3848 hc hm]
  · by_cases h2 : (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D
    · have hm' : m = Nat.pair c (Nat.unpair m).2 := by rw [← h2.1, Nat.pair_unpair]
      rw [hm', combinatorics_graph_eq_lem_3848 hc h2.2, combinatorics_graph_eq_lem_3170 h2.2]
    · rw [combinatorics_graph_eq_lem_4972 hm h2, combinatorics_graph_eq_lem_4972 hm h2]

def IsCombinatoricsGraphLtPred {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm _ (combinatorics_graph_prop_lem_376 hc k)

theorem combinatorics_graph_eq_lem_2098 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : CombinatoricsGraphNs16) :
    convexMeasureDef_94 (IsCombinatoricsGraphLtPred hc) (convexMeasureDef_94 (IsCombinatoricsGraphLtPred hc) n) = n := by
  simp only [convexMeasureDef_94, IsCombinatoricsGraphLtPred, Function.Involutive.coe_toPerm]
  rw [combinatorics_graph_prop_lem_376 hc n.1 n.2]
  rfl

theorem combinatorics_graph_eq_lem_1446 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : CombinatoricsGraphNs16} (hn : n ∈ D) :
    convexMeasureDef_94 (IsCombinatoricsGraphLtPred hc) n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c n := by
  simp only [convexMeasureDef_94, IsCombinatoricsGraphLtPred, Function.Involutive.coe_toPerm, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10]
  rw [combinatorics_graph_eq_lem_3170 (show (n.1, n.2) ∈ D from hn)]

theorem combinatorics_graph_eq_lem_5352 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    D.image (convexMeasureDef_94 (IsCombinatoricsGraphLtPred hc)) = D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c) :=
  Finset.image_congr fun _ hn => combinatorics_graph_eq_lem_1446 hc hn

theorem combinatorics_graph_eq_lem_3156 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : CombinatoricsGraphNs16} (hn : n ∉ D)
    (hn' : n ∉ D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) : convexMeasureDef_94 (IsCombinatoricsGraphLtPred hc) n = n := by
  simp only [convexMeasureDef_94, IsCombinatoricsGraphLtPred, Function.Involutive.coe_toPerm]
  rw [combinatorics_graph_eq_lem_4972 (show (n.1, n.2) ∉ D from hn)]
  · rfl
  rintro ⟨h1, h2⟩
  apply hn'
  refine Finset.mem_image.2 ⟨(n.1, (Nat.unpair n.2).2), h2, ?_⟩
  simp only [CombinatoricsGraphNs16.IsCoreArithmeticEqPred10]
  rw [← h1, Nat.pair_unpair]
  rfl

theorem combinatorics_graph_eq_lem_4662 {D : Finset CombinatoricsGraphNs16} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : CombinatoricsGraphNs16) :
    ConvexMeasureTypeclass.size (convexMeasureDef_94 (IsCombinatoricsGraphLtPred hc) n) = ConvexMeasureTypeclass.size n := rfl

theorem combinatorics_graph_prop_lem_196 (D : Finset CombinatoricsGraphNs16) {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    ∃ σ : SchemesCurvesNs400 CombinatoricsGraphNs16, CombinatoricsGraphNs702 σ D (D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) := by
  let e : Equiv.Perm CombinatoricsGraphNs16 := Function.Involutive.toPerm _ (combinatorics_graph_eq_lem_2098 hc)
  obtain ⟨g, h_step_hyp_2866, hg, -⟩ := convex_measure_eq_lem_6346 e (fun n => combinatorics_graph_eq_lem_4662 hc n)
    (D ∪ D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) (fun n hn => by
      simp only [Finset.mem_union, not_or] at hn
      exact combinatorics_graph_eq_lem_3156 hc hn.1 hn.2)
  have h_norm_hyp_92 : g = convexMeasureDef_264 (IsCombinatoricsGraphLtPred hc) := by
    ext ω n
    have key := hg ω (e n)
    have hee : e (e n) = n := combinatorics_graph_eq_lem_2098 hc n
    rw [hee] at key
    rw [key]
    simp only [convexMeasureDef_264, Equiv.coe_fn_mk, IsCombinatoricsGraphLtPred]
    rfl
  refine ⟨⟨g, ⟨_, h_step_hyp_2866⟩⟩, IsCombinatoricsGraphLtPred hc, h_norm_hyp_92, combinatorics_graph_eq_lem_2098 hc, combinatorics_graph_eq_lem_5352 hc, ?_⟩
  intro n hn hn'
  exact combinatorics_graph_eq_lem_3156 hc hn hn'

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1718
