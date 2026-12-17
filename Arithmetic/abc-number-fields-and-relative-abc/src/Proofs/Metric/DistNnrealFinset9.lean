import Proofs.General.AuxLemmas296
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegralFilterEq
import Proofs.Measure.MeasureMatrixEventuallyMem

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs2293
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

section AuxNs6603
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n)

theorem aux_lem_24616 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.AuxNs6603 m q) (h' : S.AuxNs6603 m' q') :
    S.AuxNs6603 (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith

theorem mem_of_card_lem_4 {m : ℝ} {q : Nat.Primes → Prop} (h : S.AuxNs6603 m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact aux_sym_8036 P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end AuxNs6603

theorem aux_lem_33293 : auxDef_13970 := by
  intro _ _ h_step_39657 A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := h_step_39657 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : AuxNs2909 (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.auxDef_6224 P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.aux_sym_9699 P hP).add E a b hU]
  exact t

theorem aux_lem_4276 : auxDef_12806 := by
  intro _ _ aux_sym_8274 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := mem_of_card_lem_4 S (aux_lem_24616 S h hF) hlt
  have hd : dist (A.auxDef_6224 P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : AuxNs2909 (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := aux_sym_8274 S P E a a hP hU
  have hm : (S.ζ P E a).aux_sym_181 = 0 := (S.aux_sym_9699 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |aux_sym_2804 x - aux_sym_2804 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← aux_sym_279.aux_eq_lem_7953 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
      rw [show y.aux_sym_2728 = y.aux_sym_366 (-y.aux_sym_181) from rfl, aux_sym_279.aux_eq_lem_16622, ← aux_sym_279.aux_eq_lem_3563 P y]
      rfl
    have hz : (S.ζ P E a).aux_sym_2728 = S.ζ P E a := by
      rw [show (S.ζ P E a).aux_sym_2728 = (S.ζ P E a).aux_sym_366 (-(S.ζ P E a).aux_sym_181) from rfl, hm, neg_zero]
      simp
    rw [← aux_sym_279.aux_eq_lem_7953 P y.aux_sym_2728, hc, ← hn, ← hz]
    exact (key _ _).trans ((aux_sym_6440.dist_le_lem_184 (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := aux_sym_6440.dist_le_lem_339 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.auxDef_6224 P y)
        (S.ζ P E a)
    rw [aux_sym_279.aux_eq_lem_3563, hm, sub_zero] at t
    exact t.trans hd

theorem aux_lem_27428 : auxDef_6315 := by
  intro _ _ h_step_19766 aux_sym_8274 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    mem_of_card_lem_4 S (aux_lem_24616 S (aux_lem_24616 S (aux_lem_24616 S h h') hF) (h_step_19766 S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.auxDef_6224 P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.auxDef_6224 P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : AuxNs2909 (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, aux_sym_2022⟩ := aux_sym_8274 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := aux_sym_8274 S P E b a hP hU
  have aux_sym_10973 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ dist y y' := by
    simpa using (aux_sym_279.aux_lem_20003 (A := A) P).dist_le_mul y y'
  have h_step_36159 := aux_sym_279.aux_le_lem_2150 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← aux_sym_2022]
    have aux_sym_7635 := aux_le_lem_3977 (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.ζ P E b)
    have aux_sym_4725 := aux_le_lem_3977 (S.ζ P E b) (A.auxDef_6224 P y) (S.ζ P E a)
    rw [aux_sym_876 (S.ζ P E b) (A.auxDef_6224 P y), aux_sym_876 (S.ζ P E b) (S.ζ P E a), hnb] at aux_sym_4725
    rw [aux_sym_279.aux_eq_lem_7953] at aux_sym_7635
    have hg : 0 ≤ aux_sym_1573 S b 0 := Real.sqrt_nonneg _
    have m1 : aux_sym_2804 y * dist (A.auxDef_6224 P y') (S.ζ P E b) ≤ e' * aux_sym_2804 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (aux_sym_6881 _)
    have aux_sym_1112 : aux_sym_1573 S b 0 * dist (A.auxDef_6224 P y) (S.ζ P E a) ≤ e * aux_sym_1573 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have aux_sym_7167 := abs_le.1 aux_sym_7635
    have aux_sym_4350 := abs_le.1 aux_sym_4725
    rw [abs_le]
    constructor <;> linarith [aux_sym_7167.1, aux_sym_7167.2, aux_sym_4350.1, aux_sym_4350.2]

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs2293
