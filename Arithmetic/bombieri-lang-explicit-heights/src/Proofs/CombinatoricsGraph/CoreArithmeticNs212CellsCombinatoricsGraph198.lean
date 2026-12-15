module

public import Proofs.CoreArithmetic.CoreArithmeticNs212AbsLe1822
public import Proofs.CoreArithmetic.CoreArithmeticNs212CoreArithmeticMem

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D PolynomialRingsNs2078 X Λ W : Type} [Fintype D] [Fintype PolynomialRingsNs2078] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev combinatoricsGraphDef_198 (D PolynomialRingsNs2078 : Type) := D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078

section cells
variable (cl : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → Bool → Fin z → Λ) (g : ArtinGaloisNs636 D PolynomialRingsNs2078)
def combinatoricsGraphDef_634 : Fin 4 → Fin z → Λ := ![cl (absDef_32 g) false, cl (abelian_heights_eq_lem_14 g) false, cl (absDef_32 g) true, cl (abelian_heights_eq_lem_14 g) true]
def combinatoricsGraphDef_290 (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ := combinatoricsGraphDef_634 cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - complexAnalyticDef_134 s * 4)))
def combinatoricsGraphDef_440 (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![combinatoricsGraphDef_466 (!b) false false, combinatoricsGraphDef_466 (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev LinearRecurrenceNs142 (D PolynomialRingsNs2078 Λ : Type) (z : ℕ) := Λ ⊕ (ArtinGaloisNs636 D PolynomialRingsNs2078 × Fin 4) × Bool × Fin z
def combinatoricsGraphDef_12 (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : LinearRecurrenceNs142 D PolynomialRingsNs2078 Λ z :=
  let v := combinatoricsGraphDef_440 b p t
  let u := cond t (.inl (combinatoricsGraphDef_290 cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (combinatoricsGraphDef_634 cl g v j), .inl (combinatoricsGraphDef_634 cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → Bool → Fin z → Λ) (n : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → X → ℕ)
def injDef_136 (g : ArtinGaloisNs636 D PolynomialRingsNs2078) (v : Fin 4) (o : X) : X × MatrixLinearNs380 D PolynomialRingsNs2078 := (mvpolyPolySumDef π g v o, convexMeasureDef_662 g v)
lemma inj_eq_lem_338 (g : ArtinGaloisNs636 D PolynomialRingsNs2078) (v) : (injDef_136 π g v).Injective := fun _ _ h => (mvpolyPolySumDef π g v).injective (congrArg Prod.fst h)
def combinatoricsGraphDef_286 (o : X) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : ℕ × ℕ := (n (absDef_32 g) o, n (abelian_heights_eq_lem_14 g) o)
def IsCombinatoricsGraphLtPred14 (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → Λ → W) : Prop :=
  (∀ (k : combinatoricsGraphDef_78 D PolynomialRingsNs2078) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (absDef_32 g) o - complexAnalyticDef_134 (combinatoricsGraphDef_286 n o g) * 4 →
      a (injDef_136 π g 0 o) (combinatoricsGraphDef_634 cl g 0 j) = a (injDef_136 π g 2 o) (combinatoricsGraphDef_634 cl g 2 j)) ∧
    ∀ j : Fin z, j < n (abelian_heights_eq_lem_14 g) o - complexAnalyticDef_134 (combinatoricsGraphDef_286 n o g) * 4 →
      a (injDef_136 π g 1 o) (combinatoricsGraphDef_634 cl g 1 j) = a (injDef_136 π g 3 o) (combinatoricsGraphDef_634 cl g 3 j)
def IsCombinatoricsGraphIffPred16 (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → Λ → W) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  coreArithmeticDef_2030 (combinatoricsGraphDef_290 cl g (combinatoricsGraphDef_286 n o g)) j fun v => a (injDef_136 π g v o)

variable {π cl n}
lemma combinatorics_graph_iff_lem_342 {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega), fun p hp => H _ ((Nat.mod_le ..).trans_lt (by omega))⟩,
    fun H j hj => if e : j < a - m then H.1 j e else ?_⟩
  simpa [Nat.sub_add_cancel (not_lt.1 e)] using H.2 (j - (a - m)) (by omega)
lemma combinatorics_graph_prop_lem_914 {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) :=
  ⟨fun H j hj r => H _ (by have := r.2; omega), fun H p hp => by
    simpa [Nat.mod_add_div] using H ⟨p / 4, by omega⟩ (by dsimp only; omega) ⟨p % 4, by omega⟩⟩
lemma combinatorics_graph_iff_lem_394 (o : X) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : complexAnalyticDef_134 (combinatoricsGraphDef_286 n o g) * 4 ≤ n (absDef_32 g) o ∧ complexAnalyticDef_134 (combinatoricsGraphDef_286 n o g) * 4 ≤ n (abelian_heights_eq_lem_14 g) o :=
  le_min_iff.1 (core_arithmetic_le_lem_1148 (combinatoricsGraphDef_286 n o g))

lemma combinatorics_graph_lt_lem_728 (hn : ∀ k o, n k o ≤ z) (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (combinatorics_graph_eq_lem_5482 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (combinatorics_graph_eq_lem_5482 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    IsCombinatoricsGraphLtPred14 π cl n a ∧ ∀ u : (ArtinGaloisNs636 D PolynomialRingsNs2078 × X) × Fin z, u.2 < complexAnalyticDef_134 (combinatoricsGraphDef_286 n u.1.2 u.1.1) →
      IsCombinatoricsGraphIffPred16 π cl n a u.1.1 u.1.2 u.2 0 = IsCombinatoricsGraphIffPred16 π cl n a u.1.1 u.1.2 u.2 2 ∧
      IsCombinatoricsGraphIffPred16 π cl n a u.1.1 u.1.2 u.2 1 = IsCombinatoricsGraphIffPred16 π cl n a u.1.1 u.1.2 u.2 3 := by
  rw [bij_prop_lem_52.surjective.forall, Sum.forall, Sum.forall, IsCombinatoricsGraphLtPred14, and_assoc]
  refine and_congr Iff.rfl ?_
  simp only [Prod.forall (α := ArtinGaloisNs636 D PolynomialRingsNs2078 × X), Prod.forall (β := X), ← forall_and]
  refine forall_congr' fun g => forall_congr' fun o => ?_
  rw [forall_and, forall_and, forall_and]
  have k := combinatorics_graph_iff_lem_394 (n := n) o g
  have k' : complexAnalyticDef_134 (combinatoricsGraphDef_286 n o g) ≤ z := by have := hn (absDef_32 g) o; omega
  refine (and_congr (combinatorics_graph_iff_lem_342 k.1 (hn ..) _) (combinatorics_graph_iff_lem_342 k.2 (hn ..) _)).trans (and_and_and_comm.trans ?_)
  rw [combinatorics_graph_prop_lem_914 k', combinatorics_graph_prop_lem_914 k']
  simp only [funext_iff, imp_and, forall_and]
  rfl

abbrev MatrixLinearNs730 (D PolynomialRingsNs2078 Λ : Type) (z : ℕ) := (MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) × LinearRecurrenceNs142 D PolynomialRingsNs2078 Λ z
variable (cl) in
def combinatoricsGraphDef_352 (m : combinatoricsGraphDef_78 D PolynomialRingsNs2078 → ℕ) (b b' : Bool) (k : combinatoricsGraphDef_78 D PolynomialRingsNs2078) (p : Fin 5) : AbelianHeightsNs314 z (MatrixLinearNs730 D PolynomialRingsNs2078 Λ z) :=
  (if p = 0 then m (IsAbsLtPred24 b b' k) else 0, (false, true), fun t j =>
    (cond t (matrix_linear_eq_lem_2540 b' k.1.2.2, k.1.2.2) (matrix_linear_eq_lem_2540 b k.1.2.1, k.1.2.1), .inl (cl (IsAbsLtPred24 b b' k) t j)))
variable (cl) in
def combinatoricsGraphDef_678 (μ : ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (b : Bool) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) (p : Fin 5) : AbelianHeightsNs314 z (MatrixLinearNs730 D PolynomialRingsNs2078 Λ z) :=
  (IsSumLtPred b (μ (core_arithmetic_mem_lem_2 b p g)) p, sd b p, fun t j =>
    ((convexMeasureDef_662 (core_arithmetic_mem_lem_2 b p g) (combinatoricsGraphDef_440 b p t), matrix_linear_eq_lem_2540 b (convexMeasureDef_662 (core_arithmetic_mem_lem_2 b p g) (combinatoricsGraphDef_440 b p t))), combinatoricsGraphDef_12 cl (core_arithmetic_mem_lem_2 b p g) b (μ (core_arithmetic_mem_lem_2 b p g)).1 p t j))
variable (π cl n) in
def IsMvpolyPolyCardExistsPred10 (μ : X → ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (op : X → Bool) (q : combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078) (p : Fin 5) (o : X) : AbelianHeightsNs314 z (MatrixLinearNs730 D PolynomialRingsNs2078 Λ z) :=
  q.elim (fun k => combinatoricsGraphDef_352 cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => combinatoricsGraphDef_678 cl (μ o) (op o) g p
variable (π) in
def combinatoricsGraphDef_16 (b : Bool) (x : X × MatrixLinearNs380 D PolynomialRingsNs2078) : X × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078 := (submoduleMvpolyPolyDef π (matrix_linear_eq_lem_2540 b x.2) x.1, x.2, matrix_linear_eq_lem_2540 b x.2)
variable (π cl n) in
def IsCombinatoricsGraphLtPred18 (μ : X → ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654) (op : X → Bool) (a : X × MatrixLinearNs380 D PolynomialRingsNs2078 → LinearRecurrenceNs142 D PolynomialRingsNs2078 Λ z → W) : Prop :=
  IsCombinatoricsGraphLtPred14 π cl n (fun x l => a x (.inl l)) ∧ ∀ g o, IsSumLtPred14 (!op o) (complexAnalyticDef_134 (μ o g).1) ((μ o g).2 !op o) (combinatoricsGraphDef_290 cl g (μ o g).1)
    fun v l => a (injDef_136 π g v o) (l.map id ((g, v), ·))

variable {μ : X → ArtinGaloisNs636 D PolynomialRingsNs2078 → PolynomialRingsNs654} {op : X → Bool}
lemma combinatorics_graph_iff_lem_108 (hμ : ∀ o g, (μ o g).1 = combinatoricsGraphDef_286 n o g) (a : X → MatrixLinearNs730 D PolynomialRingsNs2078 Λ z → W) :
    (∀ q o p (j : Fin z), j < (IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).1 →
      a (core_arithmetic_eq_lem_9548 π q (IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).2.1.1 o) ((IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).2.2 false j) =
        a (core_arithmetic_eq_lem_9548 π q (IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).2.1.2 o) ((IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).2.2 true j)) ↔
    IsCombinatoricsGraphLtPred18 π cl n μ op fun x l => a (combinatoricsGraphDef_16 π (op x.1) x).1 ((combinatoricsGraphDef_16 π (op x.1) x).2, l) := by
  rw [IsCombinatoricsGraphLtPred18, IsCombinatoricsGraphLtPred14, and_assoc]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · rw [forall_comm, iff_comm, forall_comm]
    refine forall_congr' fun o => ?_
    rw [(combinatorics_graph_eq_lem_3480 (op o) fun k => op (π k o)).surjective.forall]
    refine forall_congr' fun k => ?_
    simp [Fin.forall_fin_succ, IsAbsLtPred24, core_arithmetic_eq_lem_9548, IsMvpolyPolyCardExistsPred10, combinatoricsGraphDef_352, combinatoricsGraphDef_16]
  · rw [← forall_and, forall_comm, iff_comm]
    refine (forall_congr' fun g => forall_and.symm).trans (forall_comm.trans (forall_congr' fun o => ?_))
    rw [iff_comm, forall_comm, forall_congr' fun p => (core_arithmetic_lt_lem_746 (op o) p).surjective.forall, forall_comm]
    refine forall_congr' fun g => ?_
    simp only [IsMvpolyPolyCardExistsPred10, combinatoricsGraphDef_678, Sum.elim_inr, core_arithmetic_lt_lem_746 _ _ g, hμ, IsSumLtPred14]
    cases h : op o <;>
      simp [h, hμ, Fin.forall_fin_succ, core_arithmetic_mem_lem_2, sd, combinatoricsGraphDef_440, convexMeasureDef_662, mvpolyPolySumDef, core_arithmetic_eq_lem_9548, submoduleMvpolyPolyDef, absDef_32, abelian_heights_eq_lem_14, combinatoricsGraphDef_12, combinatoricsGraphDef_466, IsSumLtPred, combinatoricsGraphDef_16, injDef_136, combinatoricsGraphDef_286] <;>
      simp [matrix_linear_eq_lem_2540] <;> tauto

lemma sum_prop_lem_12 {M : Type} [AddCommMonoid M] (f : combinatoricsGraphDef_198 D PolynomialRingsNs2078 → M) :
    ∑ k, f k = ∑ k : combinatoricsGraphDef_78 D PolynomialRingsNs2078, f k + (∑ g, f (absDef_32 g) + ∑ g, f (abelian_heights_eq_lem_14 g)) := by
  rw [← bij_prop_lem_52.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

lemma combinatorics_graph_le_lem_406 {K : ℕ} (hμ : ∀ o g, (μ o g).1 = combinatoricsGraphDef_286 n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * complexAnalyticDef_134 (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · have := hn (IsAbsLtPred24 (op o) (op (π k.1.1 o)) k) o
    simp only [IsMvpolyPolyCardExistsPred10, combinatoricsGraphDef_352, Sum.elim_inl]; split_ifs <;> omega
  · simp only [IsMvpolyPolyCardExistsPred10, combinatoricsGraphDef_678, Sum.elim_inr]
    generalize core_arithmetic_mem_lem_2 _ _ _ = g
    have a := combinatorics_graph_iff_lem_394 (n := n) o g; have b := hr o g !op o; have := hn (absDef_32 g) o; have := hn (abelian_heights_eq_lem_14 g) o
    fin_cases p <;> simp [IsSumLtPred, hμ, combinatoricsGraphDef_286] at a b ⊢ <;> omega

lemma sum_le_lem_1372 (hμ : ∀ o g, (μ o g).1 = combinatoricsGraphDef_286 n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * complexAnalyticDef_134 (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [Fintype.sum_sum_type, sum_prop_lem_12, mul_add]
  refine add_le_add ?_ ?_
  · rw [← (combinatorics_graph_eq_lem_3480 (op o) fun k => op (π k o)).bijective.sum_comp fun k : combinatoricsGraphDef_78 D PolynomialRingsNs2078 => n k o]
    simp [IsMvpolyPolyCardExistsPred10, combinatoricsGraphDef_352]; omega
  · simp only [IsMvpolyPolyCardExistsPred10, combinatoricsGraphDef_678, Sum.elim_inr]
    rw [sum_comm, sum_congr rfl fun p _ => (core_arithmetic_lt_lem_746 (op o) p).bijective.sum_comp fun g =>
      IsSumLtPred (op o) (μ o g) p, sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have a := combinatorics_graph_iff_lem_394 (n := n) o g; have b := hr o g !op o
    simp [IsSumLtPred, hμ, combinatoricsGraphDef_286, Fin.sum_univ_five] at a b ⊢; omega

abbrev sumDef_10 (q : combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma sum_eq_lem_308 (o : X) : ∑ q, (∑ p, ((IsMvpolyPolyCardExistsPred10 π cl n μ op q p o).convexMeasureDef_8 : ℝ)) ^ 2 / sumDef_10 q =
    (∑ k : combinatoricsGraphDef_78 D PolynomialRingsNs2078, (n k o : ℝ) ^ 2) / 640 + sumDef_256 (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [← (combinatorics_graph_eq_lem_3480 (op o) fun k => op (π k o)).bijective.sum_comp, sum_div]
    simp [AbelianHeightsNs314.convexMeasureDef_8, IsMvpolyPolyCardExistsPred10, combinatoricsGraphDef_352]
  · rw [sumDef_256, sum_div]; rfl

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
