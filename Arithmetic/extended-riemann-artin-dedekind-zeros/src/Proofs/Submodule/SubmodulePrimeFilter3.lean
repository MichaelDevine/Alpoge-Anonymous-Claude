module

public import Proofs.Measure.MeasurePolySubmodule3
import Proofs.Submodule.SubmoduleLinearMapZmodIff2

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.AuxNs4096.SubmodulePrimeNs
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem aux_lem_25150 {k : ℕ →₀ ℤ} {a : ℕ} {u : aux_sym_7019 p m} (hu : ∀ l, k l ≠ k a → u l = 0) :
    AuxNs1569 (aux_sym_6009 a u) k k :=
  AuxNs4096.aux_lem_25150 (aux_iff_lem_519.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h]
      exact hu l hl)

omit [Fact p.Prime] in
theorem aux_lem_27813 (v : aux_sym_7019 p m) : AuxNs3625 (aux_sym_251 v) := .inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem aux_eq_lem_11027 (g : aux_sym_2902 p m) (v : aux_sym_7019 p m) : aux_sym_192 g (aux_sym_251 v) = aux_sym_251 (g.1 v) := AuxNs4096.aux_eq_lem_11027 g v

omit [Fact p.Prime] in
theorem aux_lem_21669 {a : ℕ} {v : aux_sym_7019 p m} (aux_sym_6589 : v a = 0) : AuxNs5223 (Finsupp.single a 1) (aux_sym_251 v) :=
  aux_lem_14350 (c := 0) <| (Submodule.span_singleton_le_iff_mem _ _).2 <| aux_iff_lem_519.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact aux_sym_6589
    · simp [Finsupp.single_apply, h.symm] at hl

theorem aux_lem_33331 {L : Type*} [aux_sym_7861 L] {q : ℕ} {x y : ℕ → ι → aux_sym_6440 L} (P : ι → Prop)
    (h : AuxNs2139 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : AuxNs2139 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : AuxNs2139 q x y :=
  AuxNs2139.aux_lem_31278 P fun j => by
    by_cases hj : j
    · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, cast i.2.symm hj⟩
    · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hp => hj (cast i.2 hp)⟩

theorem aux_lem_32400 {L : Type*} [aux_sym_7861 L] {q : ℕ} {x x' : ℕ → ι → aux_sym_6440 L}
    {T S U : ℕ → ι → AuxNs723 L} {E : AuxNs723 L}
    (A : AuxNs2139 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : AuxNs2139 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i)
    (hU : ∀ D i, Commute E (U D i)) :
    AuxNs2139 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i :=
  (AuxNs2139.aux_lem_439 fun D i => by simp only [mul_smul, hS]).trans <|
    (A.symm.smul fun D i => (T D i)⁻¹ * E).trans <|
    (AuxNs2139.aux_lem_439 fun D i => by rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]).trans <|
    (B.smul fun D i => (T D i)⁻¹).trans <|
    AuxNs2139.aux_lem_439 fun D i => by rw [mul_smul, inv_smul_smul]

theorem aux_lem_12427 {a : ℕ} {v : ι → aux_sym_7019 p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    AuxNs3780 (X.aux_sym_1545 a) p fun _ i => X.ζ (aux_sym_251 (v i)) := by
  have := fin.to_subtype
  refine AuxNs3780.aux_lem_31278 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) fun j => ?_
  obtain ⟨_, i₀, rfl⟩ := j
  have e : ∀ i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}, v i.1 = v i₀ :=
    fun i => congrArg Subtype.val i.2
  simp only [e]
  exact (X.finsupp_lem_46 (h i₀)).aux_sym_425 _

theorem aux_eq_lem_1892 {N : AuxNs5727 Ω} {y : Ω.F} (h : N.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    auxDef_4375 (N.tor p D t) • y = y :=
  aux_eq_lem_16080 fun c => AuxNs5727.aux_lem_17870 (h c) _

theorem aux_lem_5383 {g : aux_sym_2902 p m} {k : ℕ →₀ ℤ} (h : AuxNs1569 g k k) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    Commute (X.a g) (auxDef_4375 ((X.aux_decl_439 k).tor p D t)) := by
  show _ * _ = _ * _
  rw [X.aux_eq_lem_7418, X.aux_eq_lem_11588 h]

theorem aux_sym_302 {a : ℕ} (ha : a ≠ 0) (t : ι → (aux_sym_7932 p)ˣ) {s : ℕ → ι → (aux_sym_340 Ω)ˣ} {v : ι → aux_sym_7019 p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.aux_sym_1545 0).AuxNs4985 (s D i).1) (aux_sym_6198 : ∀ D i, (X.aux_sym_1545 a).AuxNs4985 (s D i).1)
    (aux_sym_4639 : ∀ D i, Commute (X.a (aux_sym_6009 0 (aux_sym_253 a))) (auxDef_4375 (s D i))) :
    AuxNs2139 p (fun D i => (auxDef_4375 ((X.aux_sym_1545 0).tor p D (t i))⁻¹ * X.a (aux_sym_6009 0 (aux_sym_253 a)) *
            auxDef_4375 ((X.aux_sym_1545 0).tor p D (t i))) • auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i)))
      fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (t i) * s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 a + v i))) := by
  have aux_sym_9607 : ∀ f : aux_sym_7019 p m → aux_sym_7019 p m, (Set.range fun i => f (v i)).Finite := fun f =>
    (fin.image f).subset (Set.range_subset_iff.2 fun i => ⟨v i, ⟨i, rfl⟩, rfl⟩)
  have e0 : ∀ i, (aux_sym_253 0 + v i : aux_sym_7019 p m) 0 = 1 := fun i => by simp [v0]
  have aux_sym_10896 : ∀ i, (aux_sym_253 0 + v i : aux_sym_7019 p m) a = 0 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have h_step_13168 : ∀ i, (aux_sym_253 0 + (aux_sym_253 a + v i) : aux_sym_7019 p m) 0 = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, v0]
  have ea' : ∀ i, (aux_sym_253 0 + (aux_sym_253 a + v i) : aux_sym_7019 p m) a = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have aux_sym_5702 : ∀ D i, (X.aux_sym_1545 a).AuxNs5301 (auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i))) := fun D i =>
    (aux_sym_6198 D i).aux_sym_10934 (X.aux_lem_28082 (aux_lem_27813 _) (aux_lem_21669 (aux_sym_10896 i)))
  have x0 : AuxNs3780 (X.aux_sym_1545 0) p fun D i => auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i)) :=
    (aux_lem_12427 X (aux_sym_9607 (aux_sym_253 0 + ·)) e0).aux_sym_303 s0
  have aux_sym_3129 : AuxNs3780 (X.aux_sym_1545 0) p fun D i => auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 a + v i))) :=
    (aux_lem_12427 X (aux_sym_9607 fun w => aux_sym_253 0 + (aux_sym_253 a + w)) h_step_13168).aux_sym_303 s0
  have aux_sym_7712 : AuxNs3780 (X.aux_sym_1545 a) p fun D i => auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 a + v i))) :=
    (aux_lem_12427 X (aux_sym_9607 fun w => aux_sym_253 0 + (aux_sym_253 a + w)) ea').aux_sym_303 aux_sym_6198
  have A := AuxNs2134.aux_lem_31312 (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) x0
    (AuxNs3780.aux_lem_19617 aux_sym_5702) t
  have B := AuxNs2134.aux_lem_31312 (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) aux_sym_3129 aux_sym_7712 t
  simp only [map_mul] at A B
  have hE : ∀ D i, X.a (aux_sym_6009 0 (aux_sym_253 a)) • auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i)) =
      auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 a + v i))) := fun D i => by
    rw [← mul_smul, (aux_sym_4639 D i).eq, mul_smul, X.aux_eq_lem_3935 _ (aux_lem_27813 _), aux_eq_lem_11027, aux_eq_lem_14912, e0 i,
      one_smul, Finsupp.erase_single_ne ha.symm, add_assoc, add_comm (v i)]
  have hU : ∀ D i, Commute (X.a (aux_sym_6009 0 (aux_sym_253 a)))
      (auxDef_4375 ((X.aux_decl_439 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D (t i))) :=
    fun D i => aux_lem_5383 X (aux_lem_25150 fun l hl => by
      rcases eq_or_ne l a with rfl | h
      · exact (hl (by simp [Finsupp.single_apply, ha, ha.symm])).elim
      · simp [Finsupp.single_apply, h.symm]) D (t i)
  refine (AuxNs2139.aux_lem_439 fun D i => by rw [map_inv]).trans <|
    (aux_lem_32400 (T := fun D i => auxDef_4375 ((X.aux_sym_1545 0).tor p D (t i)))
      (S := fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (t i))) A B
      (fun D i => aux_eq_lem_1892 (aux_sym_5702 D i) D (t i)) hE hU).trans <|
    AuxNs2139.aux_lem_439 fun D i => by rw [map_mul, mul_smul]

section Right
open Classical in
def aux_sym_6437 (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) (D : ℕ) (i : ι) : (aux_sym_340 Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.aux_sym_1545 l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def aux_sym_317 (m : ℕ) (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) (i : ι) : aux_sym_7019 p m :=
  (𝔞.map fun l => if l.2 i = 0 then 0 else aux_sym_253 l.1).sum
def rhs (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) (D : ℕ) (i : ι) : Ω.F :=
  auxDef_4375 (aux_sym_6437 X 𝔞 D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + aux_sym_317 m 𝔞 i))

variable {𝔞 h_step_20713 : List (ℕ × (ι → aux_sym_7932 p))} {l : ℕ × (ι → aux_sym_7932 p)} {i : ι}
theorem aux_eq_lem_1011 (h : l.2 i = 0) (D : ℕ) : aux_sym_6437 X (l :: 𝔞) D i = aux_sym_6437 X 𝔞 D i := by
  simp [aux_sym_6437, h]
theorem aux_eq_lem_15735 (h : l.2 i ≠ 0) (D : ℕ) :
    aux_sym_6437 X (l :: 𝔞) D i = (X.aux_sym_1545 l.1).tor p D (Units.mk0 _ h) * aux_sym_6437 X 𝔞 D i := by
  simp [aux_sym_6437, h]
theorem aux_eq_lem_1112 (h : l.2 i = 0) : aux_sym_317 m (l :: 𝔞) i = aux_sym_317 m 𝔞 i := by
  simp [aux_sym_317, h]
theorem aux_eq_lem_1123 (h : l.2 i ≠ 0) : aux_sym_317 m (l :: 𝔞) i = aux_sym_253 l.1 + aux_sym_317 m 𝔞 i := by
  simp [aux_sym_317, h]

theorem of_list_lem_16 (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) : (Set.range (aux_sym_317 m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun i => by simp [aux_sym_317])
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (aux_sym_253 l.1 + ·))).subset (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : l.2 i = 0
    · exact .inl ⟨i, (aux_eq_lem_1112 h).symm⟩
    · exact .inr ⟨_, ⟨i, rfl⟩, (aux_eq_lem_1123 h).symm⟩

theorem aux_lem_20703 {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : aux_sym_317 m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => simp [aux_sym_317]
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rw [aux_eq_lem_1112 hl, ih]
    · rw [aux_eq_lem_1123 hl, Finsupp.add_apply, ih, add_zero]
      simp [Finsupp.single_apply, h l (by simp)]

theorem aux_lem_2612 {P : (aux_sym_340 Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u'))
    {D : ℕ} (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.aux_sym_1545 l.1).tor p D t)) (i : ι) : P (aux_sym_6437 X 𝔞 D i) := by
  unfold aux_sym_6437
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem aux_lem_26124 (a D : ℕ) (i : ι) : (X.aux_sym_1545 a).AuxNs4985 (aux_sym_6437 X 𝔞 D i).1 :=
  aux_lem_2612 X (P := fun u => (X.aux_sym_1545 a).AuxNs4985 u.1) (fun _ => Commute.one_right _)
    (fun _ _ h h' => h.mul h') (fun l _ t => X.aux_lem_18250 _ _ _) i

theorem aux_lem_2424 {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (aux_sym_6009 0 (aux_sym_253 a))) (auxDef_4375 (aux_sym_6437 X 𝔞 D i)) :=
  aux_lem_2612 X (P := fun u => Commute (X.a (aux_sym_6009 0 (aux_sym_253 a))) (auxDef_4375 u))
    (by rw [map_one]; exact Commute.one_right _)
    (fun _ _ h h' => by rw [map_mul]; exact h.mul_right h')
    (fun l hl t => aux_lem_5383 X (k := Finsupp.single l.1 1) (aux_lem_25150 fun l' hl' => by
      rcases eq_or_ne l' a with rfl | h
      · exact (hl' (by simp [Finsupp.single_apply, h0 l hl, ha l hl])).elim
      · simp [Finsupp.single_apply, h.symm]) D t) i

theorem aux_lem_16180 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : AuxNs3780 (X.aux_sym_1545 0) p (rhs X 𝔞) :=
  (aux_lem_12427 X (v := fun i => aux_sym_253 0 + aux_sym_317 m 𝔞 i)
    (((of_list_lem_16 𝔞).image (aux_sym_253 0 + ·)).subset
      (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [aux_lem_20703 h0]).aux_sym_303 fun D i => aux_lem_26124 X 0 D i

theorem aux_eq_lem_3640 (h : 𝔞.Perm h_step_20713) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_step_20713 D i := by
  have aux_sym_6589 : aux_sym_317 m 𝔞 i = aux_sym_317 m h_step_20713 i := by
    unfold aux_sym_317
    exact (h.map _).sum_eq
  have ht : aux_sym_6437 X 𝔞 D i = aux_sym_6437 X h_step_20713 D i := by
    unfold aux_sym_6437
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs <;> first | exact .one_left _ | exact .one_right _ |
      exact Commute.units_val_iff.1 (X.aux_lem_18250 _ _ _ _)
  unfold rhs
  rw [aux_sym_6589, ht]

theorem aux_lem_2997 (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    AuxNs2139 p (fun D i => X.aux_sym_9676 0 (aux_sym_253 l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h_step_51736 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine aux_lem_33331 (fun i => l.2 i = 0) (AuxNs2139.aux_lem_439 fun D i => ?_) ?_
  · rw [i.2, X.aux_sym_10530, one_smul, rhs, rhs, aux_eq_lem_1011 X i.2, aux_eq_lem_1112 i.2]
  · have S := aux_sym_302 X (h0 l (by simp)) (fun i : {i // ¬ l.2 i = 0} => Units.mk0 _ i.2)
      (s := fun D i => aux_sym_6437 X 𝔞 D i.1) (v := fun i => aux_sym_317 m 𝔞 i.1)
      ((of_list_lem_16 𝔞).subset (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (fun i => aux_lem_20703 h_step_51736 i.1) (fun i => aux_lem_20703 ha i.1) (fun D i => aux_lem_26124 X 0 D i.1)
      (fun D i => aux_lem_26124 X l.1 D i.1) (fun D i => aux_lem_2424 X h_step_51736 ha D i.1)
    refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans (S.trans (AuxNs2139.aux_lem_439 fun D i => ?_))
    · rw [AuxNs2134.aux_sym_9676, dite_eq_right i.2]
      rfl
    · rw [rhs, aux_eq_lem_15735 X i.2, aux_eq_lem_1123 i.2]
end Right

end aux_sym_4249.AuxNs4096.SubmodulePrimeNs
