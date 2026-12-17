module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberField8
public import Proofs.Galois.GaloisNumberFieldNnreal15
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1799.AuxNs5629
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

theorem nnreal_of_list_lem {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ν : Type} (D : ν → Prop)
    [DecidablePred D] (y : ν → X) (l : List ν) :
    (l.map fun i => (if D i then (1 : ℝ≥0) else 0) • y i).foldr (· ⊞₂ ·) 0 =
      ((l.filter fun i => decide (D i)).map y).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : D i
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_pos (by simpa using hi), List.map_cons,
        List.foldr_cons, if_pos hi, one_smul, ih]
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_neg (by simpa using hi), if_neg hi,
        aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_3680, ih]

theorem eq_of_list_lem_40 {ν : Type} [DecidableEq ν] {l m : List ν} (hl : l.Nodup) (hm : m <:+ l) :
    (l.filter fun i => decide (i ∈ m)) = m := by
  obtain ⟨pre, rfl⟩ := hm
  have hd := List.disjoint_of_nodup_append hl
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun a ha => by simpa using fun h' => hd ha h'),
    List.filter_eq_self.2 (fun a ha => by simpa using ha), List.nil_append]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_card_eq_zero_lem_6 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      E.auxDef_4480 X → ∀ (i : ν) (l : List ν), (i :: l) <:+ (Finset.univ : Finset ν).toList →
      (E.ℛ.aux_sym_3555 (a i) (q i) (X i), E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ∈ auxDef_2511 E.ℛ E.g ∧
      E.AuxNs458 ((l.map fun j => E.ℛ.aux_sym_3555 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) ∧
      AuxNs2807 E.w.toExt {E.ℛ.aux_sym_3555 (a i) (q i) (X i)} {(l.map fun j => E.ℛ.aux_sym_3555 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0} ∧
      aux_sym_6129 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ((l.map fun j => E.ℛ.aux_sym_3555 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) = 0 := by
  intro κ
  obtain ⟨c, hc⟩ := log_nnreal_le_lem_2 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard h_step_34073 aux_sym_5952 i l h_step_26989 => ?_⟩
  set y : ν → E.w.W.M.F := fun j => E.ℛ.aux_sym_3555 (a j) (q j) (X j) with hy
  have hU : ∀ j, AuxNs2909 (X j) := (aux_iff_lem_1763 (E := X)).1 aux_sym_5952 |>.1
  have h_step_6903 : ∀ j, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a j) := fun j =>
    ⟨(h_step_34073 j).1, (h_step_34073 j).2.1, E.g, E.aux_sym_7415, E.fld_2971, (h_step_34073 j).2.2.2.1⟩
  have hfix : ∀ j, aux_sym_34 (X j) (y j) := fun j => E.ℛ.fix (X j) (h_step_6903 j) (h_step_34073 j).2.2.2.2 (hU j)
  have h_step_35044 : (i :: l).Nodup := (Finset.nodup_toList _).sublist h_step_26989.sublist
  have aux_sym_5033 : i ∉ l := (List.nodup_cons.1 h_step_35044).1
  have hl : l <:+ (Finset.univ : Finset ν).toList := (List.suffix_cons i l).trans h_step_26989
  have h_step_23863 : (l.map y).foldr (· ⊞₂ ·) 0 = aux_sym_4518 Finset.univ fun j => (if j ∈ l then (1 : ℝ≥0) else 0) • y j := by
    unfold aux_sym_4518
    refine Eq.symm ((nnreal_of_list_lem (fun j => j ∈ l) y _).trans ?_)
    beta_reduce
    rw [eq_of_list_lem_40 (Finset.nodup_toList _) hl]
  have h_step_4308 : ∀ f : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ f = 0 := fun f => by
    simp [aux_sym_4518]
  have ht := hc E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim)
    (fun j => if j ∈ l then 1 else 0) (fun _ => 0) hcard
    (by simpa using pow_nonneg (by linarith [E.aux_sym_5516] : (0 : ℝ) ≤ E.Z) κ) h_step_34073 hU (fun j => j.elim)
    (fun j => j.elim) (fun j => by split_ifs <;> simp) (fun j => j.elim)
  rw [h_step_4308, aux_sym_4274, ← h_step_23863] at ht
  let T' : aux_sym_1797 → ∀ z : {z // z ≠ i}, aux_sym_8728 E.w.D (q z.1) := fun ω z => X z.1 ω
  have h_step_14264 : AuxNs2909 (aux_sym_352 (X i) T') :=
    aux_sym_1069.aux_lem_17925 aux_sym_5952 (Equiv.piSplitAt i (fun z => aux_sym_8728 E.w.D (q z)))
  have h_step_51593 : ∀ l' : List ν, (∀ j ∈ l', j ≠ i) → aux_sym_34 T' ((l'.map y).foldr (· ⊞₂ ·) 0) := by
    intro l' hl'
    induction l' with
    | nil => exact (aux_lem_5172 T').1.zero
    | cons j l' ih =>
      have hj : j ≠ i := hl' j (by simp)
      exact (aux_lem_5172 T').1.box _ (aux_sym_34.mono (hfix j) (fun ω ω' h => congrFun h ⟨j, hj⟩)) _
        (ih fun k hk => hl' k (by simp [hk]))
  have hap : AuxNs2807 E.w.toExt {y i} {(l.map y).foldr (· ⊞₂ ·) 0} :=
    AuxNs2966.aux_lem_21799 h_step_14264 (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hfix i)
      (fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        exact h_step_51593 l fun j hj hji => aux_sym_5033 (hji ▸ hj))
  refine ⟨⟨m, q i, inferInstance, a i, a i, X i, (h_step_34073 i).1, (h_step_34073 i).2.1, (h_step_34073 i).2.2.2.1, (h_step_34073 i).2.2.2.1,
    (h_step_34073 i).2.2.2.2, hU i, rfl⟩, ht, hap, ?_⟩
  obtain ⟨g, I, I', hd, hA, hB⟩ := hap
  have h1 := AuxNs2966.GaloisNumberFieldNs12.aux_eq_zero_lem_1579 (h := E.w.toExt) hd (g • y i)
    ⟨(E.ℛ.aux_sym_3123 (X i) (h_step_6903 i) (h_step_34073 i).2.2.2.2 (hU i)).g g, hA _ (Set.mem_singleton _)⟩
    (g • (l.map y).foldr (· ⊞₂ ·) 0) (hB _ (Set.mem_singleton _))
  rwa [aux_sym_5245] at h1

end aux_sym_10207.AuxNs1799.AuxNs5629

namespace aux_sym_10207.AuxNs1799
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_finset_le_lem_15 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      E.auxDef_4480 X →
      dist (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := AuxNs5629.finset_card_eq_zero_lem_6 (L := L) κ
  refine ⟨max c₁ (2 * (κ + k + 1)), fun E hE ν _ _ m a q _ X hcard h_step_34073 aux_sym_5952 => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, h_step_24948⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.aux_sym_3555 (a j) (q j) (X j) with hy
  set e : ℝ := 2 * (E.Z ^ (κ + k + 1))⁻¹ with he
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ e := by positivity
  have aux_sym_5024 : 2 * (E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹) ≤ e ^ 2 := by
    have hc0 : max c₁ (2 * (κ + k + 1)) ≠ 0 := by
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hγ : E.γ ≤ E.sc.T⁻¹ := h_step_24948.trans (inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 hc0))
    have h_step_37116 : E.Z ^ ((κ + k + 1) * 2) ≤ E.sc.T := by
      refine le_trans (pow_le_pow_right₀ aux_sym_1266 ?_) hZT
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have h_step_23329 : E.sc.T * (E.sc.T ^ 2)⁻¹ = E.sc.T⁻¹ := by
      rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ aux_sym_4786.ne', one_mul]
    have hTi : E.sc.T⁻¹ ≤ (E.Z ^ ((κ + k + 1) * 2))⁻¹ := inv_anti₀ (by positivity) h_step_37116
    rw [h_step_23329, he, mul_pow, inv_pow, ← pow_mul]
    linarith
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      dist (E.S.aux_sym_27 ((l.map y).foldr (· ⊞₂ ·) 0)) ((l.map fun j => E.S.aux_sym_27 (y j)).foldr (· ⊞₂ ·) 0) ≤
        l.length * e := by
    intro l hl
    induction l with
    | nil =>
      have h0 := AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S 0
      simp only [List.map_nil, List.foldr_nil, List.length_nil, CharP.cast_eq_zero, zero_mul]
      unfold aux_sym_2804 at h0
      rw [h0, dist_self]
    | cons i l ih =>
      obtain ⟨h_step_16059, h_step_55425, hap, hip⟩ := hc₁ E h_step_20940 m a q X hcard h_step_34073 aux_sym_5952 i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      set S := (l.map y).foldr (· ⊞₂ ·) 0 with hS
      set R := (l.map fun j => E.S.aux_sym_27 (y j)).foldr (· ⊞₂ ·) 0 with hR
      have h_step_6597 : aux_sym_6129 (E.S.aux_sym_27 (y i)) (E.S.aux_sym_27 S) ≤ E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹ :=
        E.indep.aux_sym_8686 (y i) (y i) h_step_16059 S h_step_55425.1 hap ((E.sc.T ^ 2)⁻¹) (by positivity) h_step_55425.2
      have hsq := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S (y i) S
      rw [hip, sub_zero] at hsq
      have aux_sym_1538 : dist (E.S.aux_sym_27 (y i ⊞₂ S)) (E.S.aux_sym_27 (y i) ⊞₂ E.S.aux_sym_27 S) ≤ e :=
        (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1 (by linarith)
      have aux_sym_5488 := dist_lem_19 (E.S.aux_sym_27 (y i)) (E.S.aux_sym_27 S) (E.S.aux_sym_27 (y i)) R
      rw [dist_self, zero_add] at aux_sym_5488
      show dist (E.S.aux_sym_27 (y i ⊞₂ S)) (E.S.aux_sym_27 (y i) ⊞₂ R) ≤ ((i :: l).length : ℝ) * e
      calc dist (E.S.aux_sym_27 (y i ⊞₂ S)) (E.S.aux_sym_27 (y i) ⊞₂ R)
          ≤ dist (E.S.aux_sym_27 (y i ⊞₂ S)) (E.S.aux_sym_27 (y i) ⊞₂ E.S.aux_sym_27 S) +
            dist (E.S.aux_sym_27 (y i) ⊞₂ E.S.aux_sym_27 S) (E.S.aux_sym_27 (y i) ⊞₂ R) := dist_triangle _ _ _
        _ ≤ e + l.length * e := by linarith
        _ = ((i :: l).length : ℝ) * e := by rw [List.length_cons]; push_cast; ring
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [hlen] at hfin
  refine hfin.trans ?_
  have h_step_45489 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := by positivity
  have h2 : 2 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_step_1054]; linarith [E.aux_sym_5516]
  calc (Fintype.card ν : ℝ) * e ≤ E.Z ^ κ * e := mul_le_mul_of_nonneg_right hcard he0
    _ = (E.Z ^ k)⁻¹ * (2 * E.Z⁻¹) := by
        rw [he, show κ + k + 1 = κ + k + 1 from rfl, pow_succ, pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := by nlinarith

theorem dist_card_eq_zero_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      E.auxDef_4480 X → ∀ n : E.S.X, E.S.aux_sym_10069 n = 0 → dist n AuxNs423.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.finsetDef_88 a q X) n := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := AuxNs5629.finset_card_eq_zero_lem_6 (L := L) κ
  refine ⟨max c₁ (κ + k + 1), fun E hE ν _ _ m a q _ X hcard h_step_34073 aux_sym_5952 n hn hno => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, h_step_24948⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.aux_sym_3555 (a j) (q j) (X j) with hy
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      (l.map fun j => E.S.b (y j) n).sum - l.length * ((E.A : ℝ) * E.γ) ≤
        E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n := by
    intro l hl
    induction l with
    | nil =>
      have h0 := E.S.aux_sym_195.aux_sym_1544 0 0 (0 : E.w.W.M.F) n
      rw [aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_6440.aux_eq_lem_6083, NNReal.coe_zero, zero_mul] at h0
      simp only [List.map_nil, List.sum_nil, List.length_nil, CharP.cast_eq_zero, zero_mul, sub_zero,
        List.foldr_nil]
      exact h0.ge
    | cons i l ih =>
      obtain ⟨h_step_16059, h_step_55425, hap, -⟩ := hc₁ E h_step_20940 m a q X hcard h_step_34073 aux_sym_5952 i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      have hsup : E.S.b (y i) n + E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n - (E.A : ℝ) * E.γ ≤
          E.S.b (y i ⊞₂ (l.map y).foldr (· ⊞₂ ·) 0) n :=
        E.indep.sup (y i) (y i) h_step_16059 _ h_step_55425.1 hap n hn hno
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  have hsum : ((Finset.univ : Finset ν).toList.map fun j => E.S.b (y j) n).sum = ∑ i, E.S.b (y i) n :=
    Finset.sum_map_toList _ _
  rw [hlen, hsum] at hfin
  have hγ : E.γ ≤ (E.Z ^ (κ + k))⁻¹ := by
    refine h_step_24948.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (κ + k) ≤ E.Z ^ max c₁ (κ + k + 1) :=
          pow_le_pow_right₀ aux_sym_1266 (by have := le_max_right c₁ (κ + k + 1); omega)
      _ ≤ E.sc.T := hZT
      _ ≤ E.sc.T ^ max c₁ (κ + k + 1) :=
          le_self_pow₀ aux_sym_9572 (by have := le_max_right c₁ (κ + k + 1); omega)
  have hcg : (Fintype.card ν : ℝ) * E.γ ≤ (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * E.γ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
          mul_le_mul hcard hγ E.fld_329.le (by positivity)
      _ = (E.Z ^ k)⁻¹ := by rw [pow_add]; field_simp
  have h_step_37854 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_step_1806 : (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.A * (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) = E.A * ((Fintype.card ν : ℝ) * E.γ) := by ring
      _ ≤ E.A * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hcg h_step_37854
  refine le_trans ?_ hfin
  linarith

end aux_sym_10207.AuxNs1799

end
