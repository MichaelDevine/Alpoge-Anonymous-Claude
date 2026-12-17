module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Topology.FilterContinuousDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberFieldEq65
public import Proofs.ZMod.ZmodFinsetSum
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Measure.MeasureGaloisNumberFieldEq62
public import Proofs.Measure.MeasureGaloisNumberFieldLe229
public import Proofs.Measure.MeasureGaloisNumberFieldIff3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475
namespace MeasureGaloisNs191

theorem lt_of_zmod_lem_14 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) (a : ZMod k) (b : ZMod M) :
    a.val + k * b.val < N := by
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt b
  rw [← hN]
  calc a.val + k * b.val < k + k * b.val := by omega
    _ = k * (b.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left _ h2

theorem eq_of_zmod_lem_155 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) {x x' : ZMod k} {y y' : ZMod M}
    (h : (((x.val + k * y.val : ℕ)) : ZMod N) = (((x'.val + k * y'.val : ℕ)) : ZMod N)) : x = x' ∧ y = y' := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (lt_of_zmod_lem_14 hN x y), ZMod.val_cast_of_lt (lt_of_zmod_lem_14 hN x' y')] at e
  have hx := ZMod.val_lt x
  have hx' := ZMod.val_lt x'
  have hB : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hxv : x.val = x'.val := by
    have e2 := congrArg (· % k) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e2
    exact e2
  have hyv : y.val = y'.val := by
    have e2 := congrArg (· / k) e
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at e2
    exact e2
  exact ⟨ZMod.val_injective _ hxv, ZMod.val_injective _ hyv⟩

theorem of_matrix_det_lem_15 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {h_step_55642 : ι → ℕ} [∀ i, NeZero (h_step_55642 i)] (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r))
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hD : ∀ i, E.P ^ r ∣ h_step_55642 i) (hG : G.det = 1)
    (h : AuxNs2909 (fun ω => ((fun i => D i ω), (fun i => H i ω)))) : E.auxDef_4480 (aux_sym_1173 E G r D H) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  let ρ : (∀ i, aux_sym_8728 E.w.D (h_step_55642 i)) →+ (ι → aux_sym_8728 E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom (hD i) (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_add _ _ }
  let aux_sym_1905 : (ι → aux_sym_8728 E.w.D (E.P ^ r)) →+ (ι → aux_sym_8728 E.w.D (E.P ^ r)) :=
    { toFun := fun v i j => ∑ l, G i l • v l j
      map_zero' := by funext i j; simp
      map_add' := by intro a b; funext i j; simp [smul_add, Finset.sum_add_distrib] }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  have h_step_40784 : Function.Surjective aux_sym_1905 := by
    intro w
    refine ⟨fun l j => ∑ k, G.adjugate l k • w k j, ?_⟩
    funext i j
    have aux_sym_3753 : ∀ k, (∑ l, G i l * G.adjugate l k) = (1 : Matrix ι ι ℤ) i k := fun k => by
      rw [← Matrix.mul_apply, Matrix.mul_adjugate, hG, one_smul]
    show ∑ l, G i l • ∑ k, G.adjugate l k • w k j = w i j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, aux_sym_3753, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let f := (aux_sym_1905.comp ρ).prodMap (AddMonoidHom.id (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨u, hu⟩ := h_step_40784 y
    obtain ⟨d, hd⟩ := hρ u
    exact ⟨(d, v), by simp [f, hd, hu]⟩
  have h1 := aux_sym_4249.aux_sym_1256.AuxNs2909.comp h (aux_sym_4249.aux_sym_1256.aux_lem_30302 f hf)
  let φ : (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) → (ι → aux_sym_8728 E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have h_step_5317 : Function.Injective φ := by
    intro p p' hp
    have hh := fun i j => eq_of_zmod_lem_155 (MeasureGaloisNs145.aux_eq_lem_8676 E hr) (congrFun (congrFun hp i) j)
    exact Prod.ext (funext fun i => funext fun j => (hh i j).1) (funext fun i => funext fun j => (hh i j).2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_step_5317, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, MeasureGaloisNs145.aux_eq_lem_8676 E hr]
  have h2 := aux_sym_4249.aux_sym_1256.AuxNs2909.comp h1 (aux_sym_4249.aux_sym_1256.aux_lem_18682 (Equiv.ofBijective φ hφ))
  show AuxNs2909 (fun o i => aux_sym_1173 E G r D H i o)
  convert h2 using 1
  funext ω i j
  have hres : E.matrixSumDef_18 G r D i ω j = ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (D l ω j) := by
    simp only [AuxNs3964.matrixSumDef_18, Finset.sum_apply, Pi.smul_apply, MeasureGaloisNs145.aux_lem_823, ZMod.castHom_apply,
      ZMod.cast_eq_val, Int.cast_natCast]
  simp only [aux_sym_1173, hres]
  rfl

theorem eq_of_matrix_lem_205 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {h_step_55642 : ι → ℕ}
    [∀ i, NeZero (h_step_55642 i)] (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ h_step_55642 i) (i : ι) : E.aux_sym_81 r (aux_sym_1173 E G r D H i) = E.matrixSumDef_18 G r D i := by
  have h := eq_of_matrix_lem_927 E G r D D H hr hD hD i
  have e : matrixZmodSumDef_2 E G (aux_sym_1173 E G r D H) (fun l => aux_sym_840 (D l) (D l)) = aux_sym_1173 E G r D H := by
    funext i' ω j
    simp [matrixZmodSumDef_2, aux_sym_840]
  rwa [e] at h

theorem le_of_matrix_card_lem_6 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (κ : ℕ) (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' h_step_55642 : ι → ℕ} (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i))
    (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (hcard : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hW : ∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16)
    (hD : ∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (D i) ω ≠ E.aux_sym_81 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) (i : ι) :
    aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r D i ω) ≤ E.sc.τ / 8 := by
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  have hτ : 0 ≤ E.sc.τ := by
    have := (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9130 _).trans (hW i)
    linarith
  have hsub : aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r D i ω) ≤
      aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r X i ω) +
        aux_sym_297 (fun ω => ∃ j ∈ (Finset.univ : Finset ι), E.aux_sym_81 r (D j) ω ≠ E.aux_sym_81 r (X j) ω) := by
    refine aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945 fun ω hB hC hA => hA ?_
    have hB' : E.aux_sym_81 r (W i) ω = E.matrixSumDef_18 G r X i ω := not_not.mp hB
    rw [hB']
    unfold AuxNs3964.matrixSumDef_18
    refine Finset.sum_congr rfl fun j _ => ?_
    by_contra aux_sym_8036
    exact hC ⟨j, Finset.mem_univ j, fun h => aux_sym_8036 (by rw [h])⟩
  have hsum := aux_sym_9833.sum_le_lem_174 (Finset.univ : Finset ι)
    (fun j ω => E.aux_sym_81 r (D j) ω ≠ E.aux_sym_81 r (X j) ω)
  have hbound : ∑ j ∈ (Finset.univ : Finset ι), aux_sym_297 (fun ω => E.aux_sym_81 r (D j) ω ≠ E.aux_sym_81 r (X j) ω) ≤
      (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hD j
    simpa using this
  have hκ : (0 : ℝ) < E.Z ^ κ := pow_pos h_step_1054 _
  have hc : (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hW i]

theorem dist_le_lem_88 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x x' y y' : X) :
    aux_sym_6129 x y ≤ aux_sym_6129 x' y' + dist x x' * aux_sym_2804 y + aux_sym_2804 x' * dist y y' := by
  have h1 := aux_sym_4249.aux_sym_10020.AuxNs3948.dist_le_lem_38 x x' y 0
  have h2 := aux_sym_4249.aux_sym_10020.AuxNs3948.dist_le_lem_38 y y' x' 0
  simp only [aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_zero_lem_235] at h1 h2
  rw [aux_sym_4249.aux_sym_10020.AuxNs3948.aux_sym_876 y x', aux_sym_4249.aux_sym_10020.AuxNs3948.aux_sym_876 y' x'] at h2
  have e1 : dist y 0 = aux_sym_2804 y := rfl
  have e2 : dist x' 0 = aux_sym_2804 x' := rfl
  rw [e1] at h1
  rw [e2, mul_comm] at h2
  linarith

theorem aux_lem_16696 (E : AuxNs3964 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (h : E.auxDef_4480 X) (i : ν) : AuxNs2909 (X i) :=
  aux_sym_4249.aux_sym_1256.AuxNs2909.comp h (f := fun x : (∀ j, aux_sym_8728 E.w.D (q j)) => x i)
    (aux_sym_4249.aux_sym_1256.aux_lem_30302 (Pi.evalAddMonoidHom (fun j => aux_sym_8728 E.w.D (q j)) i) (Function.surjective_eval i))

theorem matrix_det_le_lem_3 : ∃ c₀ : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (G : Matrix ι ι ℤ) (s : aux_sym_4209 L) (c : ι → aux_sym_4209 L)
    (h_step_55642 : ι → ℕ) [∀ i, NeZero (h_step_55642 i)] (D D' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i))
    (H H' : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (∀ i, E.AuxNs2627 m s (h_step_55642 i)) → (∀ i, E.AuxNs2627 m (c i) E.top) →
    G.det = 1 → r ≤ ⌈E.Z ^ 5⌉₊ → (∀ i, E.P ^ r ∣ h_step_55642 i) →
    AuxNs2909 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
    AuxNs2909 (fun ω => ((fun i => D' i ω), (fun i => H' i ω))) →
    aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D H))) =
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 D')) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D' H'))) := by
  refine ⟨0, fun E _ ι _ _ m r G s c h_step_55642 _ D D' H H' hFs hFc aux_sym_6395 hr aux_sym_2075 hU hU' => ?_⟩
  obtain ⟨g, hg⟩ := aux_sym_4249.aux_sym_1256.AuxNs2909.conj hU hU'
  have hD' : D' = fun i => aux_decl_574 g (D i) := by
    funext i ω
    exact (congrArg (fun p => p.1 i) (congrFun hg ω)).symm
  have h_step_47210 : H' = fun i => aux_decl_574 g (H i) := by
    funext i ω
    exact (congrArg (fun p => p.2 i) (congrFun hg ω)).symm
  subst hD' h_step_47210
  have h_step_12722 : E.auxDef_4480 D := aux_sym_4249.aux_sym_1256.AuxNs2909.aux_decl_90 hU
  have h_step_25441 : E.auxDef_4480 (aux_sym_1173 E G r D H) := of_matrix_det_lem_15 E G r D H hr aux_sym_2075 aux_sym_6395 hU
  have aux_sym_939 : ∀ {a : aux_sym_4209 L} {q : ℕ}, E.AuxNs2627 m a q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := fun h =>
    ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have hs : ∀ i, E.ℛ.aux_sym_3555 s (h_step_55642 i) (aux_decl_574 g (D i)) = g • E.ℛ.aux_sym_3555 s (h_step_55642 i) (D i) := fun i =>
    ((E.ℛ.eqv (aux_sym_939 (hFs i)) (hFs i).2.2.2.2) g (D i) (aux_lem_16696 E D h_step_12722 i)).symm
  have hc : ∀ i, E.ℛ.aux_sym_3555 (c i) E.top (aux_decl_574 g (aux_sym_1173 E G r D H i)) = g • E.ℛ.aux_sym_3555 (c i) E.top (aux_sym_1173 E G r D H i) :=
    fun i => ((E.ℛ.eqv (aux_sym_939 (hFc i)) (hFc i).2.2.2.2) g (aux_sym_1173 E G r D H i)
      (aux_lem_16696 E (aux_sym_1173 E G r D H) h_step_25441 i)).symm
  have hl : aux_sym_1173 E G r (fun i => aux_decl_574 g (D i)) (fun i => aux_decl_574 g (H i)) = fun i => aux_decl_574 g (aux_sym_1173 E G r D H i) := rfl
  have e1 : E.finsetDef_88 (fun _ => s) h_step_55642 (fun i => aux_decl_574 g (D i)) = g • E.finsetDef_88 (fun _ => s) h_step_55642 D := by
    unfold AuxNs3964.finsetDef_88
    rw [aux_sym_4249.aux_sym_1256.eq_of_finset_lem_52]
    exact congrArg _ (funext hs)
  have e2 : E.finsetDef_88 c (fun _ => E.top) (fun i => aux_decl_574 g (aux_sym_1173 E G r D H i)) =
      g • E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D H) := by
    unfold AuxNs3964.finsetDef_88
    rw [aux_sym_4249.aux_sym_1256.eq_of_finset_lem_52]
    exact congrArg _ (funext hc)
  rw [hl, e1, e2, aux_sym_10207.AuxNs2966.aux_lem_5077 E.S, aux_sym_10207.AuxNs2966.aux_lem_5077 E.S, aux_sym_4249.aux_sym_1256.aux_sym_5245]

theorem card_le_lem_270 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      E.auxDef_4480 X → aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, h⟩ := card_le_lem_311 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hF hX => ?_⟩
  rw [(E.S.res.aux_eq_lem_3563 _).2]
  exact h E hE m a q X hcard hF (aux_lem_16696 E X hX)

theorem aux_lem_24384 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q h_step_55642 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (h_step_55642 i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D₀ : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (H₀ : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      (∀ i, E.P ^ r ∣ h_step_55642 i) → E.auxDef_4480 X → AuxNs2909 (fun ω => ((fun i => D₀ i ω), (fun i => H₀ i ω))) →
      ∃ (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
        AuxNs2909 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        ∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (D i) ω ≠ E.aux_sym_81 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  intro κ
  obtain ⟨c₁, hF⟩ := aux_lem_31689 (L := L) κ
  obtain ⟨c₂, hS⟩ := aux_sym_244 (L := L)
  refine ⟨max c₁ c₂, fun E hE ι _ _ r q h_step_55642 _ _ X D₀ H₀ hcard hr hq aux_sym_2075 hX _ => ?_⟩
  obtain ⟨aux_sym_1849, -, -, h_step_28537, h_step_43093, -⟩ := hF E (hE.mono (le_max_left _ _)) r q q X X hcard hr hq hX hX
  have aux_sym_4289 := hS E (hE.mono (le_max_right _ _)) 0 r (by rw [Nat.cast_zero]; linarith [E.aux_sym_5516]) hr
  have aux_sym_5488 : E.P ^ r ∣ auxDef_13921 E 2 := aux_sym_4289.2.2.2.1
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hB : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hM : ∀ i, NeZero (h_step_55642 i / E.P ^ r) := fun i =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (aux_sym_2075 i)) hB).ne'⟩
  have hN : ∀ i, E.P ^ r * (h_step_55642 i / E.P ^ r) = h_step_55642 i := fun i => Nat.mul_div_cancel' (aux_sym_2075 i)
  obtain ⟨W, hW, h_step_23585⟩ := aux_sym_10207.AuxNs205.aux_exists_lem_103 (fun i => aux_sym_1849 i)
    (fun i => (aux_lem_16696 E aux_sym_1849 h_step_28537 i).1)
    ((∀ i, aux_sym_8728 E.w.D (h_step_55642 i / E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)))
  have hP : AuxNs2909 (aux_sym_352 (fun o i => aux_sym_1849 i o) W) := aux_sym_4249.aux_sym_1256.aux_sym_3104.mpr ⟨h_step_28537, hW, h_step_23585⟩
  let ρ : (ι → aux_sym_8728 E.w.D (auxDef_13921 E 2)) →+ (ι → aux_sym_8728 E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r))).map_add _ _ }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  let f := ρ.prodMap (AddMonoidHom.id ((∀ i, aux_sym_8728 E.w.D (h_step_55642 i / E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨d, hd⟩ := hρ y
    exact ⟨(d, v), by simp [f, hd]⟩
  have h1 := aux_sym_4249.aux_sym_1256.AuxNs2909.comp hP (aux_sym_4249.aux_sym_1256.aux_lem_30302 f hf)
  let φ : (ι → aux_sym_8728 E.w.D (E.P ^ r)) × ((∀ i, aux_sym_8728 E.w.D (h_step_55642 i / E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))) →
      (∀ i, aux_sym_8728 E.w.D (h_step_55642 i)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) :=
    fun p => (fun i j => (((p.1 i j).val + E.P ^ r * (p.2.1 i j).val : ℕ) : ZMod (h_step_55642 i)), p.2.2)
  have h_step_5317 : Function.Injective φ := by
    rintro ⟨a, v, h⟩ ⟨a', v', h'⟩ hp
    have hh := fun i j => eq_of_zmod_lem_155 (hN i) (congrFun (congrFun (congrArg Prod.fst hp) i) j)
    have h2' : h = h' := congrArg Prod.snd hp
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => funext fun j => (hh i j).1, funext fun i => funext fun j => (hh i j).2, h2'⟩
  have key : (∏ i, h_step_55642 i ^ Fintype.card E.w.D) =
      ((E.P ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι * ∏ i, (h_step_55642 i / E.P ^ r) ^ Fintype.card E.w.D := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hN i]
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_step_5317, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [key]
    ring
  have h2 := aux_sym_4249.aux_sym_1256.AuxNs2909.comp h1 (aux_sym_4249.aux_sym_1256.aux_lem_18682 (Equiv.ofBijective φ hφ))
  refine ⟨fun i ω => (φ (f ((fun i => aux_sym_1849 i ω), W ω))).1 i, fun i ω => (W ω).2 i, h2, fun i => ?_⟩
  have hres : ∀ ω, E.aux_sym_81 r (fun ω => (φ (f ((fun i => aux_sym_1849 i ω), W ω))).1 i) ω = E.aux_sym_81 r (aux_sym_1849 i) ω := by
    intro ω
    funext j
    rw [MeasureGaloisNs145.aux_lem_823, MeasureGaloisNs145.aux_lem_823]
    have hlt := lt_of_zmod_lem_14 (hN i) (ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r)) (aux_sym_1849 i ω j)) ((W ω).1 i j)
    show ((((((ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r)) (aux_sym_1849 i ω j)).val + E.P ^ r * ((W ω).1 i j).val : ℕ) :
      ZMod (h_step_55642 i)).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  calc aux_sym_297 (fun ω => E.aux_sym_81 r (fun ω => (φ (f ((fun i => aux_sym_1849 i ω), W ω))).1 i) ω ≠ E.aux_sym_81 r (X i) ω)
      = aux_sym_297 (fun ω => E.aux_sym_81 r (aux_sym_1849 i) ω ≠ E.aux_sym_81 r (X i) ω) := by
        congr 1
        funext ω
        rw [hres ω]
    _ ≤ _ := h_step_43093 i

theorem aux_lem_20539 (E : AuxNs3964 L) {m r q : ℕ} (h : E.AuxNs421 m r q) : E.AuxNs421 m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q h_step_2954) h3
    · exact h3.le
  refine ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

end MeasureGaloisNs191
end AuxNs4475

end aux_sym_10207.AuxNs3964

end
