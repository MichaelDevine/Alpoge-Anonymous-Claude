module
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero5
public import Proofs.Galois.GaloisNumberFieldDistLe47
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Galois.GaloisNumberFieldDist20
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Galois.GaloisNumberFieldNnreal19
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureZmodPrimeEq66
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Measure.MeasurePrimeFilterLe15
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem dist_finset_lem (hI : distDef_18 w.toAuxStruct6) {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (Θ : aux_sym_360 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (aux_sym_360 L))
    (aux_sym_7616 : (aux_sym_1797 → Γ) → w.W.M.F) (h_step_51467 : Eqv aux_sym_7616) (h_step_34274 : ∀ X, AuxNs2909 X → AuxNs3846 (aux_sym_7616 X))
    {R D ε' ζ δ : ℝ}
    (hy₀ : ∀ X, AuxNs2909 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (aux_sym_7616 X) ≤ ε' ∧ aux_sym_2804 (aux_sym_10645 y₀) ≤ δ)
    (hζ : ∀ X, AuxNs2909 X → aux_sym_2804 (aux_sym_7616 X) ≤ ζ)
    (t : aux_sym_360 L → (aux_sym_1797 → Γ × h_step_1941) → w.W.M.F) (ht : ∀ p, AuxStruct273 (t p))
    (htp : ∀ p E, AuxNs2909 E → AuxNs6591 w.toAuxStruct6 (t p E))
    (r : (p : aux_sym_360 L) → (aux_sym_1797 → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, AuxNs2909 G → AuxNs3846 (r p G)) (γ ϱ : aux_sym_360 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ p), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      γ p ≤ (w.aux_sym_195 p).b (aux_sym_7616 X) ((w.aux_sym_195 p).aux_sym_344 (t p (aux_sym_352 X Rx) ⊞₂ r p G)))
    (h_step_2350 : ∀ p ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ p), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      aux_sym_2804 (t p (aux_sym_352 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ aux_sym_2804 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (aux_sym_2741 : Fin N → aux_sym_1797 → Γ) (h_step_16142 : Fin N → aux_sym_1797 → h_step_1941)
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω))
    (I : Fin N → Finset aux_sym_247) (hIn : ∀ i, DependsOn (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (I i : Set aux_sym_247))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.AuxNs3)
    (h_step_47822 : ∀ p ∈ Ps, ν.n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)))) :
    ∃ (y : Fin N → w.W.M.F) (x : aux_sym_360 L → w.W.M.F), (∀ p ∈ Ps, 0 ≤ ϱ p) ∧
      (∀ i, w.IsRat (y i) R D) ∧ (∀ i, aux_sym_2804 (aux_sym_10645 (y i)) ≤ δ) ∧
      dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε' + N * δ ∧
      aux_sym_2804 (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ζ ∧ (∀ p, AuxNs3846 (x p)) ∧
      (∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.aux_sym_195 p).b (y i) ((w.aux_sym_195 p).aux_sym_344 (x p))) ∧
      (∀ p ∈ Ps, aux_sym_2804 (x p) ≤ 3 * N * ϱ p) ∧
      (∀ p ∈ Ps, dist ((w.aux_sym_195 p).aux_sym_344 (x p)) (ν.n p) ≤ ϱ p) := by
  haveI : w.W.IsDense := w.toAuxStruct6.aux_lem_6289
  obtain ⟨h_step_54534, h_step_21675⟩ := (aux_iff_lem_1763 (E := fun i => aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))).mp hU
  obtain ⟨y, hyR, h_step_33282, hyp, hyb, hyo⟩ := dist_finset_eq_zero_lem w aux_sym_7616 h_step_51467 h_step_34274 hy₀ hN aux_sym_2741 h_step_16142 hU I hIn hId
  classical
  choose G J h_step_27322 h_step_38913 h_step_23615 using fun p => aux_lem_31689 (Θ p) (Finset.univ.biUnion I)
  have h_step_48072 : ∀ p, DependsOn (G p) (J p : Set aux_sym_247) := fun p => aux_sym_1069.aux_sym_10659 (h_step_23615 p)
  have h_step_45446 : DependsOn (fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) ((Finset.univ.biUnion I : Finset aux_sym_247) : Set aux_sym_247) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have h_step_28050 : ∀ p, Indep (G p) fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω) := fun p =>
    of_finset_lem_76 (h_step_48072 p) h_step_45446 (h_step_27322 p).symm
  have aux_sym_7114 : ∀ p i, AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (G p)) := fun p i =>
    aux_sym_3104.mpr ⟨h_step_54534 i, h_step_38913 p, ((h_step_28050 p).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have h_step_41078 : ∀ p ∈ Ps, 0 ≤ ϱ p := by
    intro p hp
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (aux_sym_6881 _) (h_step_2350 p hp (aux_sym_2741 i0) (h_step_16142 i0) (G p) (aux_sym_7114 p i0)).2
  have hZT : ∀ α, auxDef_10189 (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) (fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) := fun α ω ω' h => congrFun h α
  have h_step_41943 : ∀ p, Indep (fun ω α => aux_sym_352 (aux_sym_2741 α) (h_step_16142 α) ω) (G p) := fun p => (h_step_28050 p).symm
  let K : Fin N → Set w.W.M.F := fun α => {u | aux_sym_34 (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) u ∧ AuxNs3846 u}
  have hK : ∀ α, AuxNs5943 (K α) := fun α =>
    ⟨⟨AuxNs423.aux_sym_10174 _, aux_sym_4366.aux_sym_610⟩, fun c u hu => ⟨AuxNs1721.of_nnreal_lem_478 hu.1 c,
      w.toAuxStruct6.aux_lem_1820.2.2 c u hu.2⟩, fun u hu v aux_sym_6589 => ⟨AuxNs1721.aux_sym_459 hu.1 aux_sym_6589.1,
      w.toAuxStruct6.aux_lem_1820.2.1 u v hu.2 aux_sym_6589.2⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, AuxNs3846 u ∧ aux_sym_34 (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) u := fun α u hu => ⟨hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.W.M.F) ∈ K α := fun α => (hK α).zero
  have aux_sym_9582 : ∀ p α, t p (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) ∈ K α := fun p α =>
    ⟨(ht p).eqv.aux_sym_35 (h_step_54534 α), (ht p).aux_sym_3123 _ (h_step_54534 α)⟩
  have h_step_44602 : ∀ α, aux_sym_7616 (aux_sym_2741 α) ∈ K α := fun α =>
    ⟨(h_step_51467.aux_sym_35 (aux_sym_3104.mp (h_step_54534 α)).1).mono (fun ω ω' h => congrArg Prod.fst h),
      h_step_34274 _ (aux_sym_3104.mp (h_step_54534 α)).1⟩
  have h_step_12530 : aux_sym_4518 (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.W.M.F)) = 0 := AuxNs2796.eq_zero_of_finset_lem_6 fun _ _ => rfl
  have h_step_43169 : ∀ p, aux_sym_34 (G p) (r p (G p)) := fun p => (hr p).aux_sym_35 (h_step_38913 p)
  have h_step_19245 : ∀ p, AuxNs3846 (r p (G p)) := fun p => hr0 p (G p) (h_step_38913 p)
  have h_step_46827 : ∀ p, aux_sym_34 (G p) (0 : w.W.M.F) := fun p => (aux_lem_5172 _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have aux_sym_4691 : 0 ≤ ζ := le_trans (aux_sym_6881 _) (hζ _ (aux_sym_3104.mp (h_step_54534 i0)).1)
  have hb : aux_sym_2804 (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ζ := by
    have h := (dist_finset_eq_lem_9 h_step_21675 (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 h_step_21675.1)) hK hKN (x := fun i => aux_sym_7616 (aux_sym_2741 i))
      (x' := fun _ => 0) h_step_44602 h0K (y := 0) (y' := 0) (AuxNs423.aux_sym_10174 _) (AuxNs423.aux_sym_10174 _)).2.1
    simp only [h_step_12530, aux_sym_4274, dist_self] at h
    have hs : ∑ i, dist (aux_sym_7616 (aux_sym_2741 i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (aux_sym_6881 _) (hζ _ (aux_sym_3104.mp (h_step_54534 i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : aux_sym_2804 (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun p => (aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) ⊞₂ r p (G p), h_step_41078, hyR, hyp, hyb,
    hb, ?_, ?_, ?_, ?_⟩
  · intro p
    exact w.toAuxStruct6.aux_lem_1820.2.1 _ _ (dist_finset_eq_lem_9 h_step_21675 (h_step_41943 p) hK hKN (x := fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)))
      (x' := fun _ => 0) (aux_sym_9582 p) h0K (h_step_43169 p) (h_step_46827 p)).1 (h_step_19245 p)
  · intro p hp i
    have h_step_20179 : (y i).aux_sym_181 = 0 := (hyR i).mean
    have h_step_10143 : (aux_sym_7616 (aux_sym_2741 i)).aux_sym_181 = 0 := (h_step_34274 _ (aux_sym_3104.mp (h_step_54534 i)).1).aux_sym_181
    have h_step_44898 : (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r p (G p)).aux_sym_181 = 0 :=
      (w.toAuxStruct6.aux_lem_1820.2.1 _ _ (aux_sym_9582 p i).2 (h_step_19245 p)).aux_sym_181
    have hlip := dist_le_lem_61 (w.aux_sym_195 p) h_step_20179 h_step_10143 (((w.aux_sym_195 p).dist_nnreal_eq_zero_lem
      (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r p (G p)) 0).2.1)
    rw [(w.aux_sym_195 p).dist_eq_lem_21, aux_eq_lem_12444 h_step_44898] at hlip
    have hn := (h_step_2350 p hp (aux_sym_2741 i) (h_step_16142 i) (G p) (aux_sym_7114 p i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_33282 i)
    have hm : dist (y i) (aux_sym_7616 (aux_sym_2741 i)) * aux_sym_2804 (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r p (G p)) ≤ ε' * ϱ p :=
      mul_le_mul (h_step_33282 i) hn (aux_sym_6881 _) hε
    have hg := hγ p hp (aux_sym_2741 i) (h_step_16142 i) (G p) (aux_sym_7114 p i)
    have h1 : γ p - ε' * ϱ p ≤ (w.aux_sym_195 p).b (y i) ((w.aux_sym_195 p).aux_sym_344 (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r p (G p))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, aux_sym_34 (aux_sym_9859 (I j)) (t p (aux_sym_352 (aux_sym_2741 j) (h_step_16142 j))) := fun j =>
      (aux_sym_9582 p j).1.mono (AuxNs811.aux_lem_31701 (hIn j))
    have hρ : aux_sym_34 (aux_sym_9859 (J p)) (r p (G p)) := (h_step_43169 p).mono (AuxNs811.aux_lem_31701 (h_step_48072 p))
    have hJI : ∀ j, Disjoint (J p) (I j) := fun j =>
      ((h_step_27322 p).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact list_le_of_finset_lem hI p h_step_20179 (fun j => t p (aux_sym_352 (aux_sym_2741 j) (h_step_16142 j))) I (fun j => htp p _ (h_step_54534 j)) huf
      (fun j => (aux_sym_9582 p j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (aux_sym_9582 p j).2 (aux_sym_9582 p j).1) (J p) (r p (G p))
      hρ (h_step_19245 p) Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro p hp
    have hsum := (dist_finset_eq_lem_9 h_step_21675 (h_step_41943 p) hK hKN (x := fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) (x' := fun _ => 0)
      (aux_sym_9582 p) h0K (h_step_43169 p) (h_step_46827 p)).2.1
    simp only [h_step_12530, aux_sym_4274] at hsum
    have aux_sym_3753 : ∀ i, dist (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) 0 ^ 2 ≤ ϱ p ^ 2 := by
      intro i
      have hi : Indep (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (G p) := (h_step_28050 p).symm.mono (hZT i) (fun ω ω' h => h)
      have h_step_25897 : AuxNs3846 (0 : w.W.M.F) := aux_sym_4366.aux_sym_610
      have h2 := (dist_eq_lem_155 (x := t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) (x' := 0)
        (y := r p (G p)) (y' := 0) hi (hKN i _ (aux_sym_9582 p i)).1 h_step_25897 (by rw [aux_sym_4274]; exact (hKN i _ (aux_sym_9582 p i)).1)
        (aux_sym_9582 p i).1 (aux_lem_5172 _).1.zero (h_step_43169 p) (h_step_46827 p)).1
      simp only [aux_sym_4274] at h2
      have hn := (h_step_2350 p hp (aux_sym_2741 i) (h_step_16142 i) (G p) (aux_sym_7114 p i)).1
      have hn2 : dist (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
        pow_le_pow_left₀ (aux_sym_6881 _) hn 2
      nlinarith [sq_nonneg (dist (r p (G p)) 0)]
    have aux_sym_4352 : dist (r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
      pow_le_pow_left₀ (aux_sym_6881 _) (h_step_2350 p hp (aux_sym_2741 i0) (h_step_16142 i0) (G p) (aux_sym_7114 p i0)).2 2
    have hs : ∑ i, dist (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) 0 ^ 2 ≤ N * ϱ p ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => aux_sym_3753 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : aux_sym_2804 ((aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) ⊞₂ r p (G p)) ^ 2 ≤
        (3 * N * ϱ p) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) ⊞₂ r p (G p)) 0 ^ 2 =
          ∑ i, dist (t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) 0 ^ 2 + dist (r p (G p)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ p ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ p) ^ 2 = 9 * (N ^ 2 * ϱ p ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := h_step_41078 p hp; positivity) |>.2
  · intro p hp
    have h_step_37502 := (dist_finset_eq_lem_9 h_step_21675 (h_step_41943 p) hK hKN (x := fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) (x' := fun _ => 0)
      (aux_sym_9582 p) h0K (h_step_43169 p) (h_step_46827 p)).1
    have h_step_41530 : aux_sym_34 (fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) (aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) :=
      (aux_lem_5172 _).1.aux_sym_4518 fun i _ => (aux_sym_9582 p i).1.mono (hZT i)
    have hc := (dist_eq_lem_62 (h_step_41943 p) h_step_37502 h_step_41530 (h_step_43169 p) (h_step_46827 p)).1
    rw [aux_sym_4274] at hc
    rw [h_step_47822 p hp]
    refine le_trans ((w.aux_sym_195 p).dist_nnreal_eq_zero_lem _ _).1 ?_
    rw [aux_eq_lem_12444 (w.toAuxStruct6.aux_lem_1820.2.1 _ _ h_step_37502 (h_step_19245 p)).aux_sym_181, aux_eq_lem_12444 h_step_37502.aux_sym_181, hc]
    exact (h_step_2350 p hp (aux_sym_2741 i0) (h_step_16142 i0) (G p) (aux_sym_7114 p i0)).2

end aux_sym_9833.Field.AuxNs305
