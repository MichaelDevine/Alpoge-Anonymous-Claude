module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldDist12
public import Proofs.Metric.DistNnreal4
public import Proofs.Topology.EventuallyContinuousDistLe
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Measure.MeasureIntegrableNumberFieldEq
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasureGaloisNumberFieldLe246
public import Proofs.Galois.GaloisNumberFieldNnrealExists
public import Proofs.Galois.GaloisNumberFieldDistLe11
public import Proofs.Measure.MeasureGaloisNumberField239
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem aux_eq_zero_lem_202 {u u' y : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (hk : aux_sym_6440.AuxNs5301 u u' y) (hy : y.aux_sym_181 = 0) : aux_sym_9833.aux_sym_3781 S.aux_sym_195 u y = 0 := by
  have hu0 := AuxNs305.AuxNs6591.aux_sym_8397 hu
  have h_step_19278 := AuxNs305.AuxNs6591.aux_sym_8397 hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  have hl := S.line x x' hx hx' h_step_19063 (S.aux_sym_344 y) (S.aux_sym_195.dist_nnreal_eq_zero_lem y y).2.1
  have aux_sym_8407 := (S.aux_sym_195.dist_eq_zero_lem_4 (h.W.F x) y).1
  have aux_sym_6691 := (S.aux_sym_195.dist_eq_zero_lem_4 (h.W.F x') y).1
  rw [aux_sym_9833.aux_eq_lem_12444 hu0, aux_sym_9833.aux_eq_lem_12444 hy] at aux_sym_8407
  rw [aux_sym_9833.aux_eq_lem_12444 h_step_19278, aux_sym_9833.aux_eq_lem_12444 hy] at aux_sym_6691
  have aux_sym_6142 := (h_step_19063.aux_sym_6701 y).1 hk
  rw [aux_sym_876 y, aux_sym_876 y] at aux_sym_6142
  unfold aux_sym_9833.aux_sym_3781
  linarith

theorem aux_lem_13213 {u u' : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u') :
    aux_sym_6440.aux_sym_9799 (S.aux_sym_27 u) (S.aux_sym_27 u') := by
  exact MeasureGaloisNs78.aux_lem_13213 S hu hu' h_step_19063

theorem aux_eq_lem_16120 {u u' y : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (hk : aux_sym_6440.AuxNs5301 u u' y) :
    aux_sym_6440.AuxNs5301 (S.aux_sym_27 u) (S.aux_sym_27 u') (S.aux_sym_27 y) ∧ aux_sym_6129 (S.aux_sym_27 y) (S.aux_sym_27 u) = aux_sym_6129 y u ∧
      S.aux_sym_27 (y ⊞₂ u) = S.aux_sym_27 y ⊞₂ S.aux_sym_27 u := by
  exact MeasureGaloisNs78.aux_eq_lem_16120 S hu hu' h_step_19063 hk

theorem of_nnreal_lem_53 (aux_sym_8534 : aux_sym_788) (t : ℝ≥0) : aux_sym_6440.aux_sym_9799 (S.aux_sym_27 (t • aux_sym_8534.top h.W)) (S.aux_sym_27 (t • aux_sym_8534.aux_sym_191 h.W)) := by
  have hg : AuxNs4763 aux_sym_8534.g.1 := aux_sym_8534.g.2
  have hT : AuxNs305.AuxNs6591 h (aux_sym_8534.top h.W) := by
    rw [aux_sym_788.aux_sym_155 (W := h.W)]
    have hp := aux_lem_15041 (aux_sym_1069.of_finset_lem_390 aux_sym_8534.I)
    exact ⟨(aux_sym_1917.F (Setoid.ker (aux_sym_9859 aux_sym_8534.I))).move aux_sym_8534.g.1, hp.move hg, (h.W.aux_eq_lem_11722 aux_sym_8534.g hp).symm⟩
  exact MeasureGaloisNs78.aux_lem_13213 S (AuxNs305.AuxNs6591.smul hT t) (AuxNs305.AuxNs6591.smul (AuxNs305.aux_lem_8548 aux_sym_8534) t)
    ((aux_sym_788.aux_sym_2786 (W := h.W) aux_sym_8534).smul t)

theorem of_nnreal_finset_lem_2 {κ : Type} (s : Finset κ) (g : aux_sym_4202 aux_sym_247) (I : κ → Finset aux_sym_247)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (t : κ → ℝ≥0) :
    aux_sym_6440.aux_sym_9799 (S.aux_sym_27 (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).top h.W))
      (S.aux_sym_27 (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have h_step_38071 : ∀ J : Finset aux_sym_247, (aux_sym_1917.F (aux_sym_3124 J)).AuxNs392 := fun J => by
    have := aux_lem_15041 (aux_sym_1069.of_finset_lem_390 J)
    rwa [eq_of_finset_lem_348] at this
  have hT : ∀ i ∈ s.toList, (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.F (aux_sym_3124 (I i)))).AuxNs392 ∧
      (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.F (aux_sym_3124 (I i)))).AuxNs6217 (I i) := fun i _ =>
    aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.of_nnreal_finset_lem_8 (t i) (h_step_38071 (I i)) (aux_sym_1917.aux_lem_28911 le_rfl)
  have hN : ∀ i ∈ s.toList, (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.aux_sym_8411 ⊤ (I i))).AuxNs392 ∧
      (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.aux_sym_8411 ⊤ (I i))).AuxNs6217 (I i) := fun i _ =>
    aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.of_nnreal_finset_lem_8 (t i) (of_finset_lem_193 (I i)) (aux_sym_1917.aux_lem_19386 le_top)
  have h_step_34083 := aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.i_union_eq_of_finset_list_lem h.W I s.toList _ hnd hdis hT
  have aux_sym_1581 := aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.i_union_eq_of_finset_list_lem h.W I s.toList _ hnd hdis hN
  have eT : (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).top h.W) =
      g • h.W.F (aux_sym_1917.listDef_84 (s.toList.map fun i => aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.F (aux_sym_3124 (I i))))) := by
    unfold aux_sym_4518
    rw [show (fun i => t i • (aux_sym_788.mk g (I i)).top h.W) =
        fun i => g • h.W.F (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.F (aux_sym_3124 (I i)))) from
        funext fun i => aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.eq_of_nnreal_finset_lem h.W (t i) g (I i), aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.eq_of_list_lem_39, h_step_34083.2.2]
  have aux_sym_2971 : (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W) =
      g • h.W.F (aux_sym_1917.listDef_84 (s.toList.map fun i => aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.aux_sym_8411 ⊤ (I i)))) := by
    unfold aux_sym_4518
    rw [show (fun i => t i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W) =
        fun i => g • h.W.F (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.nnrealDef_70 (t i) (aux_sym_1917.aux_sym_8411 ⊤ (I i))) from
        funext fun i => aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.eq_of_nnreal_finset_lem_2 h.W (t i) g (I i), aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.eq_of_list_lem_39, aux_sym_1581.2.2]
  have hg : AuxNs4763 g.1 := g.2
  have aux_sym_5665 : AuxNs305.AuxNs6591 h (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).top h.W) := by
    rw [eT]
    exact ⟨_, h_step_34083.1.move hg, (h.W.aux_eq_lem_11722 g h_step_34083.1).symm⟩
  have aux_sym_1137 : AuxNs305.AuxNs6591 h (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W) := by
    rw [aux_sym_2971]
    exact ⟨_, aux_sym_1581.1.move hg, (h.W.aux_eq_lem_11722 g aux_sym_1581.1).symm⟩
  have hO : aux_sym_6440.aux_sym_9799 (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).top h.W)
      (aux_sym_4518 s fun i => t i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W) := by
    rw [eT, aux_sym_2971]
    unfold aux_sym_6440.aux_sym_9799
    simp only [AuxStruct53.aux_eq_lem_22]
    rw [← AuxStruct53.aux_eq_lem_10995, aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.eq_zero_of_finset_list_lem h.W I s.toList _ _ hnd hdis hT hN
      (fun i _ => aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698.MeasureGaloisNs31.eq_zero_of_nnreal_finset_lem_3 h.W (t i) (I i)), AuxStruct53.aux_sym_4690]
  exact MeasureGaloisNs78.aux_lem_13213 S aux_sym_5665 aux_sym_1137 hO

theorem aux_eq_zero_lem_1051 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 (aux_sym_352 Z Z')) :
    S.aux_sym_7528 (aux_sym_352 Z Z') = S.aux_sym_7528 Z ⊞₂ S.aux_sym_7528 Z' ∧ aux_sym_6129 (S.aux_sym_7528 Z) (S.aux_sym_7528 Z') = 0 := by
  obtain ⟨hU, hU', hI⟩ := aux_sym_3104.mp aux_sym_5944
  have hL : Loc Z := hU.1
  have hL' : Loc Z' := hU'.1
  obtain ⟨h_step_34296, h_step_43524⟩ := aux_sym_9780 (W := h.W) hI
  obtain ⟨u', hu', h_step_19063, -, h_step_47642⟩ := GaloisNumberFieldNs20.aux_lem_25785 (h := h) aux_sym_5944 1
  rw [one_smul] at h_step_19063 h_step_47642
  have hy : aux_sym_6440.AuxNs5301 (aux_sym_9505 h.W Z) u' (aux_sym_9505 h.W Z') :=
    h_step_47642 _ (AuxNs305.AuxNs6591.aux_sym_3123 (AuxNs305.aux_lem_23461 hL')) (aux_sym_9660 hL')
  obtain ⟨-, hip, aux_sym_903⟩ := MeasureGaloisNs78.aux_eq_lem_16120 S (AuxNs305.aux_lem_23461 hL) hu' h_step_19063 hy
  refine ⟨?_, ?_⟩
  · show S.aux_sym_27 (aux_sym_9505 h.W (aux_sym_352 Z Z')) = S.aux_sym_27 (aux_sym_9505 h.W Z) ⊞₂ S.aux_sym_27 (aux_sym_9505 h.W Z')
    rw [h_step_34296, aux_sym_7494, aux_sym_903, aux_sym_7494]
  · show aux_sym_6129 (S.aux_sym_27 (aux_sym_9505 h.W Z)) (S.aux_sym_27 (aux_sym_9505 h.W Z')) = 0
    rw [aux_sym_876, hip, aux_sym_876, h_step_43524]

theorem aux_eq_lem_11682 {Γ Δ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 Z) (hZ' : auxDef_10189 Z' Z) :
    aux_sym_6129 (S.aux_sym_7528 Z) (S.aux_sym_7528 Z') = H Z' := by
  have hL : Loc Z := aux_sym_5944.1
  have hL' : Loc Z' := hL.aux_decl_1006 hZ'
  have h_step_43223 : AuxNs234 (fun g : Γ => (g, ())) := by
    intro q
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
    have : Nat.card {a : Γ // (a, ()) = q} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨q.1, Prod.ext rfl rfl⟩, fun x => Subtype.ext (congrArg Prod.fst x.2)⟩
    rw [this, one_mul]
  have hP : AuxNs2909 (aux_sym_352 Z fun _ => ()) := AuxNs2909.comp aux_sym_5944 h_step_43223
  obtain ⟨u', hu', h_step_19063, h_step_42868, -⟩ := GaloisNumberFieldNs20.aux_lem_25785 (h := h) hP 1
  rw [one_smul] at h_step_19063 h_step_42868
  have hy : aux_sym_6440.AuxNs5301 (aux_sym_9505 h.W Z) u' (aux_sym_9505 h.W Z') := h_step_42868 _ ((aux_sym_9660 hL').mono hZ')
  obtain ⟨-, hip, -⟩ := MeasureGaloisNs78.aux_eq_lem_16120 S (AuxNs305.aux_lem_23461 hL) hu' h_step_19063 hy
  show aux_sym_6129 (S.aux_sym_27 (aux_sym_9505 h.W Z)) (S.aux_sym_27 (aux_sym_9505 h.W Z')) = H Z'
  rw [aux_sym_876, hip, aux_sym_876, aux_eq_lem_981 hL hZ']

theorem aux_le_lem_1219 {u u' : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (y : h.W.M.F) : aux_sym_6129 (S.aux_sym_27 u) (S.aux_sym_27 y) ≤ -aux_sym_6129 u' y := by
  exact MeasureGaloisNs78.aux_le_lem_1219 S hu hu' h_step_19063 y

theorem aux_lem_12011 {u u' x y : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (hkx : aux_sym_6440.AuxNs5301 u u' x) (h_step_1474 : aux_sym_6440.AuxNs5301 u u' y) (hx : x.aux_sym_181 = 0) (hy : y.aux_sym_181 = 0) :
    S.b y (S.aux_sym_344 (x ⊞₂ u)) = S.b y (S.aux_sym_344 x) + aux_sym_6129 y u := by
  have hu0 := AuxNs305.AuxNs6591.aux_sym_8397 hu
  have h_step_19278 := AuxNs305.AuxNs6591.aux_sym_8397 hu'
  have swap : ∀ {z : h.W.M.F}, aux_sym_6440.AuxNs5301 u u' z → aux_sym_6440.AuxNs5301 u' u z := fun hz a => by
    have := hz a
    unfold aux_sym_6440.AuxNs6352 at this ⊢
    linarith
  have hd : aux_sym_9833.aux_sym_3781 S.aux_sym_195 u x = 0 := aux_eq_zero_lem_202 S hu hu' h_step_19063 hkx hx
  have h1 := aux_sym_9833.aux_le_lem_6957 S.aux_sym_195 hy hx hu0
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h1
  have hk : aux_sym_6440.AuxNs5301 u u' (x ⊞₂ u) := h_step_19063.aux_lem_29127 hkx h_step_19063.aux_sym_5519
  have hm : (x ⊞₂ u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hx, hu0, add_zero]
  have hd' : aux_sym_9833.aux_sym_3781 S.aux_sym_195 u' (x ⊞₂ u) = 0 := aux_eq_zero_lem_202 S hu' hu h_step_19063.symm (swap hk) hm
  have h2 := aux_sym_9833.aux_le_lem_6957 S.aux_sym_195 hy hm h_step_19278
  rw [hd', mul_zero, Real.sqrt_zero, mul_zero, sub_zero, h_step_19063.aux_eq_lem_8972 hkx] at h2
  have h_step_8148 := (h_step_19063.aux_sym_6701 y).1 h_step_1474
  linarith

theorem aux_le_lem_6738 {u u' y : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (h_step_1474 : aux_sym_6440.AuxNs5301 u u' y) (hy : y.aux_sym_181 = 0) (n : S.X) (hn : S.aux_sym_10069 n = 0) :
    S.b y n + S.b u n ≤ S.b (y ⊞₂ u) n := by
  have hu0 := AuxNs305.AuxNs6591.aux_sym_8397 hu
  have hsy : ∀ r : ℝ≥0, (r • y).aux_sym_181 = 0 := fun r => by rw [aux_sym_6440.aux_sym_1080, hy, mul_zero]
  have aux_sym_10045 : ∀ r : ℝ≥0, (r • u).aux_sym_181 = 0 := fun r => by rw [aux_sym_6440.aux_sym_1080, hu0, mul_zero]
  have h_step_8148 := (h_step_19063.aux_sym_6701 y).1 h_step_1474
  have h_step_20869 : ∀ r : ℝ≥0, aux_sym_6440.AuxNs5301 u u' (r • y) := fun r =>
    (h_step_19063.aux_sym_6701 _).2 (by rw [aux_sym_1725, aux_sym_1725, ← mul_add, h_step_8148, mul_zero])
  have d1 : ∀ r : ℝ≥0, aux_sym_9833.aux_sym_3781 S.aux_sym_195 u (r • y) = 0 := fun r =>
    aux_eq_zero_lem_202 S hu hu' h_step_19063 (h_step_20869 r) (hsy r)
  have aux_sym_6205 : ∀ (a : ℝ≥0) (w z : h.W.M.F), aux_sym_9833.aux_sym_3781 S.aux_sym_195 (a • w) z = a * aux_sym_9833.aux_sym_3781 S.aux_sym_195 w z := by
    intro a w z
    unfold aux_sym_9833.aux_sym_3781
    have e := S.aux_sym_195.aux_sym_1544 a 0 w (S.aux_sym_195.aux_sym_344 z)
    rw [aux_sym_6440.aux_eq_lem_6083] at e
    rw [e, aux_sym_1725]
    ring
  have d2 : ∀ r : ℝ≥0, aux_sym_9833.aux_sym_3781 S.aux_sym_195 y (r • u) = 0 := by
    intro r
    refine le_antisymm ?_ (aux_sym_9833.aux_le_lem_10636 S.aux_sym_195 hy (aux_sym_10045 r))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hq : 0 < ε / (aux_sym_2804 y ^ 2 + 1) := by positivity
    set r' : ℝ≥0 := ⟨ε / (aux_sym_2804 y ^ 2 + 1), hq.le⟩ with h_step_5027
    have hr' : 0 < r' := hq
    have he : aux_sym_9833.aux_sym_3781 S.aux_sym_195 (r • u) (r' • y) ≤ 0 := by rw [aux_sym_6205, d1, mul_zero]
    have h_step_12413 := le_of_nnreal_lem_114 S.aux_sym_195 (aux_sym_10045 r) hy hr' he
    have h_step_19573 : (r' : ℝ) = ε / (aux_sym_2804 y ^ 2 + 1) := rfl
    have hb : (r' : ℝ) * aux_sym_2804 y ^ 2 / 2 ≤ ε := by
      rw [h_step_19573, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (aux_sym_2804 y)]
    rw [zero_mul, zero_add] at h_step_12413
    linarith
  show S.aux_sym_195.b y n + S.aux_sym_195.b u n ≤ S.aux_sym_195.b (y ⊞₂ u) n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD := sq_nonneg (dist n AuxNs423.o)
  have hq : 0 < dist n AuxNs423.o ^ 2 / (2 * ε) + 1 := by positivity
  set t : ℝ≥0 := ⟨dist n AuxNs423.o ^ 2 / (2 * ε) + 1, hq.le⟩ with h_step_40009
  have ht : 0 < t := hq
  have htv : (t : ℝ) = dist n AuxNs423.o ^ 2 / (2 * ε) + 1 := rfl
  have hs := aux_decl_645 S.aux_sym_195 hy hu0 n hn ht
  simp only [aux_sym_6205, d1, d2, mul_zero, add_zero, zero_div, Real.sqrt_zero, sub_zero] at hs
  have hb : dist n AuxNs423.o ^ 2 / (2 * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity), htv]
    have : dist n AuxNs423.o ^ 2 / (2 * ε) * (2 * ε) = dist n AuxNs423.o ^ 2 := by field_simp
    nlinarith
  exact le_trans (sub_le_iff_le_add.mp hs) (add_le_add le_rfl hb)

theorem le_of_dist_lem_19 {u u' u'' α β β' : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u')
    (hu'' : AuxNs305.AuxNs6591 h u'') (h_step_768 : aux_sym_6440.aux_sym_9799 u u') (h_step_53278 : aux_sym_6440.aux_sym_9799 u u'') (hα : aux_sym_6440.AuxNs5301 u u' α)
    (hβ' : aux_sym_6440.AuxNs5301 u u' β') (hβ : aux_sym_6440.AuxNs5301 u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β) ≤ aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β') + aux_sym_2804 α * o := by
  exact GaloisNumberFieldNs131.le_of_dist_lem_19 S hu hu' hu'' h_step_768 h_step_53278 hα hβ' hβ hd

theorem aux_lem_25785 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 (aux_sym_352 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, AuxNs305.AuxNs6591 h u' ∧ aux_sym_6440.aux_sym_9799 (t • aux_sym_9505 h.W Z) u' ∧
      (∀ y : h.W.M.F, aux_sym_34 Z y → aux_sym_6440.AuxNs5301 (t • aux_sym_9505 h.W Z) u' y) ∧
      ∀ y : h.W.M.F, AuxNs3846 y → aux_sym_34 Z' y → aux_sym_6440.AuxNs5301 (t • aux_sym_9505 h.W Z) u' y := by
  exact GaloisNumberFieldNs20.aux_lem_25785 aux_sym_5944 t

end aux_sym_10207.AuxNs2966
