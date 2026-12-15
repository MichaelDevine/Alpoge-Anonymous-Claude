module

public import Proofs.CoreArithmetic.CoreArithmeticNs2004SumLe1230
import Proofs.CoreArithmetic.CoreArithmeticNs2004CoreArithmeticNs1538

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem combinatorics_graph_exists_lem_202 {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧ ∀ K, ConvexMeasureNs650 K → S ⊆ K → c ∈ K := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ne.to_subtype
  let f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have hbdd : ∀ y, BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := fun y => ⟨(r + dist x y) ^ 2, by
    rintro _ ⟨s, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ x y).trans (by linarith [h s s.2])) 2⟩
  have hle : ∀ y c, f y ≤ c ↔ ∀ s ∈ S, dist s y ^ 2 ≤ c := fun y c =>
    (ciSup_le_iff (hbdd y)).trans Subtype.forall
  have IsSumExistsPred28 : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y => (hle y _).1 le_rfl
  have hconv : CoreArithmeticNs1538 f := fun y z t ht => (hle _ _).2 fun s hs => (convex_measure_le_lem_3406 y z s ht).trans (by
    linarith [mul_le_mul_of_nonneg_left (IsSumExistsPred28 y s hs) (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left (IsSumExistsPred28 z s hs) ht.1])
  have hl : ∀ c, IsClosed {y | f y ≤ c} := fun c => by
    simp only [hle, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  obtain ⟨s₀, hs₀⟩ := ne
  obtain ⟨c, -, hc⟩ := hconv.core_arithmetic_exists_of_closed_abs_lem ConvexMeasureNs650.convex_measure_eq_lem hl fun y => (sq_nonneg _).trans (IsSumExistsPred28 y s₀ hs₀)
  have huniq : ∀ y, f y ≤ f c → y = c := fun y hy =>
    (abs_le_lem_1198 (by linarith [hc y trivial])).symm
  refine ⟨c, fun s hs => ?_, fun e he => huniq _ ((hle _ _).2 fun s hs => ?_), fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := (hle _ _).2 fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    refine (pow_le_pow_iff_left₀ dist_nonneg (dist_nonneg.trans (h s hs)) two_ne_zero).1 ?_
    linarith [IsSumExistsPred28 c s hs, hc x trivial, sq_nonneg (dist c x)]
  · rw [← he] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [e.dist_eq]
    exact IsSumExistsPred28 c s' hs'
  · have hp : proj K c = c := huniq _ ((hle _ _).2 fun s hs => by
      have := (abelian_heights_mem_of_submodule_lem hK c).2 s (hSK hs)
      rw [dist_comm c s, dist_comm (proj K c) s] at this
      linarith [IsSumExistsPred28 c s hs, sq_nonneg (dist c (proj K c))])
    rw [← hp]
    exact abelian_heights_mem_of_submodule_lem_2 hK c

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem convex_measure_exists_lem_308 {K : Set X} (hK : ConvexMeasureNs650 K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hr, hfix, hmem⟩ := combinatorics_graph_exists_lem_202 (S := MulAction.orbit G x) (MulAction.nonempty_orbit x) (x := x)
    (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hmem K hK (by rintro _ ⟨g, rfl⟩; exact hx g), fun g => ?_, ?_⟩
  · exact hfix (IsometryEquiv.constSMul g) (MulAction.smul_orbit g x)
  · rw [dist_comm]
    exact hr x (MulAction.mem_orbit_self x)

theorem convex_measure_exists_lem_512 (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp⟩ := convex_measure_exists_lem_308 ConvexMeasureNs650.convex_measure_eq_lem x r (fun _ => trivial) h
  exact ⟨p, hp⟩

theorem abs_le_lem_1574 (h : (MulAction.fixedPoints G X).Nonempty) : ConvexMeasureNs650 (MulAction.fixedPoints G X) := by
  refine ⟨?_, fun x hx y hy t ht g => abs_eq_lem_1400 (isometry_smul X g) isometry_id x (hx g) y (hy g) t ht, h⟩
  have : MulAction.fixedPoints G X = ⋂ g : G, {x | g • x = x} := by
    ext x
    simp [MulAction.mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem card_eq_lem_222 [Nonempty X] [Fintype G] (y : X) :
    convexMeasureDef_750 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), (0:ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]
  set b := convexMeasureDef_750 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) with hb
  have hfix : b ∈ MulAction.fixedPoints G X := fun g => by
    have hm := core_arithmetic_eq_lem_22438 Finset.univ _ (fun k : G => k • y) h0 h1 (isometry_smul X g)
    have he := core_arithmetic_eq_lem_22018 Finset.univ _ (fun k : G => k • y) h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact hm.trans he
  have hF : ConvexMeasureNs650 (MulAction.fixedPoints G X) := abs_le_lem_1574 ⟨b, hfix⟩
  have hsum : ∀ z ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist z (g • y) ^ 2 = dist y z ^ 2 := fun z hz => by
    have hd : ∀ g : G, dist z (g • y) = dist y z := fun g => by
      conv_lhs => rw [← hz g]
      rw [dist_smul, dist_comm]
    simp only [hd]
    rw [← Finset.sum_mul, h1, one_mul]
  refine convex_measure_eq_lem_334 hF hfix ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_)
  rw [← hsum b hfix, ← hsum _ (abelian_heights_mem_of_submodule_lem_2 hF y)]
  exact sum_le_lem_128 Finset.univ _ (fun g : G => g • y) h0 h1 _

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
