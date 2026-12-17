module

public import Proofs.Measure.MeasurePolySubmodule

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.AuxNs4096.SubmodulePrimeNs
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem aux_iff_lem_519 {k : ℕ →₀ ℤ} {c : ℤ} {v : aux_sym_7019 p m} : v ∈ finsuppDef_46 p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem aux_mem_lem_1996 {k : ℕ →₀ ℤ} {a : ℕ} {u : aux_sym_7019 p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : aux_sym_7019 p m}
    (aux_sym_6589 : v ∈ finsuppDef_46 p m k c) : auxDef_6287 a u v ∈ finsuppDef_46 p m k c := by
  rw [aux_iff_lem_519] at aux_sym_6589 ⊢
  intro l hl
  rw [aux_eq_lem_16114, Finsupp.add_apply, Finsupp.smul_apply, aux_sym_6589 l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [aux_sym_6589 a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem aux_lem_25150 {k : ℕ →₀ ℤ} {a : ℕ} {u : aux_sym_7019 p m} (hu : ∀ l, k l ≠ k a → u l = 0) : AuxNs1569 (aux_sym_6009 a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v aux_sym_6589 => aux_mem_lem_1996 hu aux_sym_6589) fun v aux_sym_6589 => ?_
  refine ⟨auxDef_6287 a (-u) v, aux_mem_lem_1996 (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) aux_sym_6589, ?_⟩
  have := aux_eq_lem_7957 a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem aux_lem_27813 (v : aux_sym_7019 p m) : AuxNs3625 (aux_sym_251 v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem aux_eq_lem_11027 (g : aux_sym_2902 p m) (v : aux_sym_7019 p m) : aux_sym_192 g (aux_sym_251 v) = aux_sym_251 (g.1 v) := by
  rw [aux_sym_192, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem aux_lem_21669 {a : ℕ} {v : aux_sym_7019 p m} (aux_sym_6589 : v a = 0) : AuxNs5223 (Finsupp.single a 1) (aux_sym_251 v) := by
  have h : aux_sym_251 v ≤ finsuppDef_46 p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, aux_iff_lem_519]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem aux_lem_33331 {L : Type*} [aux_sym_7861 L] {q : ℕ} {x y : ℕ → ι → aux_sym_6440 L} (P : ι → Prop)
    (h : AuxNs2139 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : AuxNs2139 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : AuxNs2139 q x y := by
  refine AuxNs2139.aux_lem_31278 P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem aux_lem_32400 {L : Type*} [aux_sym_7861 L] {q : ℕ} {x x' : ℕ → ι → aux_sym_6440 L} {T S U : ℕ → ι → AuxNs723 L} {E : AuxNs723 L}
    (A : AuxNs2139 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : AuxNs2139 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    AuxNs2139 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((AuxNs2139.aux_lem_439 fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (AuxNs2139.aux_lem_439 fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem aux_lem_12427 {a : ℕ} {v : ι → aux_sym_7019 p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    AuxNs3780 (X.aux_sym_1545 a) p fun _ i => X.ζ (aux_sym_251 (v i)) := by
  have := fin.to_subtype
  refine AuxNs3780.aux_lem_31278 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (aux_sym_251 (v i))) =
      fun _ _ => X.ζ (aux_sym_251 (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.finsupp_lem_46 (h i₀)).aux_sym_425 _

theorem aux_eq_lem_1892 {N : AuxNs5727 Ω} {y : Ω.F} (h : N.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) : auxDef_4375 (N.tor p D t) • y = y :=
  aux_eq_lem_16080 fun a => AuxNs5727.aux_lem_17870 (h a) _

theorem aux_lem_5383 {g : aux_sym_2902 p m} {k : ℕ →₀ ℤ} (h : AuxNs1569 g k k) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    Commute (X.a g) (auxDef_4375 ((X.aux_decl_439 k).tor p D t)) := by
  rw [commute_iff_eq, X.aux_eq_lem_7418, X.aux_eq_lem_11588 h]

theorem aux_sym_302 {a : ℕ} (ha : a ≠ 0) (t : ι → (aux_sym_7932 p)ˣ) {s : ℕ → ι → (aux_sym_340 Ω)ˣ} {v : ι → aux_sym_7019 p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.aux_sym_1545 0).AuxNs4985 (s D i).1) (aux_sym_6198 : ∀ D i, (X.aux_sym_1545 a).AuxNs4985 (s D i).1)
    (aux_sym_4639 : ∀ D i, Commute (X.a (aux_sym_6009 0 (aux_sym_253 a))) (auxDef_4375 (s D i))) :
    AuxNs2139 p (fun D i => (auxDef_4375 ((X.aux_sym_1545 0).tor p D (t i))⁻¹ * X.a (aux_sym_6009 0 (aux_sym_253 a)) * auxDef_4375 ((X.aux_sym_1545 0).tor p D (t i))) •
            auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i)))
      fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (t i) * s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 a + v i))) := by
  have aux_sym_849 : AuxNs3780 (X.aux_sym_1545 0) p fun D i => auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i)) :=
    (aux_lem_12427 X (v := fun i => aux_sym_253 0 + v i)
      ((fin.image (aux_sym_253 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).aux_sym_303 s0
  have aux_sym_5717 : ∀ D i, (X.aux_sym_1545 a).AuxNs5301 (auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i))) := fun D i =>
    (aux_sym_6198 D i).aux_sym_10934 (X.aux_lem_28082 (aux_lem_27813 _) (aux_lem_21669 (by simp [va, ha])))
  have aux_sym_9607 : (Set.range fun i => aux_sym_253 0 + (aux_sym_253 a + v i)).Finite :=
    (fin.image fun w => aux_sym_253 0 + (aux_sym_253 a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have aux_sym_4746 := (aux_lem_12427 X (a := 0) aux_sym_9607 fun i => by simp [v0, ha]).aux_sym_303 s0
  have aux_sym_10526 := (aux_lem_12427 X (a := a) aux_sym_9607 fun i => by simp [va, ha]).aux_sym_303 aux_sym_6198
  have hE : ∀ D i, X.a (aux_sym_6009 0 (aux_sym_253 a)) • auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + v i)) =
      auxDef_4375 (s D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 a + v i))) := fun D i => by
    rw [← mul_smul, (aux_sym_4639 D i).eq, mul_smul, X.aux_eq_lem_3935 _ (aux_lem_27813 _), aux_eq_lem_11027, aux_eq_lem_14912]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (aux_sym_6009 0 (aux_sym_253 a)))
      (auxDef_4375 ((X.aux_decl_439 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine aux_lem_5383 X (aux_lem_25150 fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := AuxNs2134.aux_lem_31312 aux_sym_849 (AuxNs3780.aux_lem_19617 aux_sym_5717) t
  have B := AuxNs2134.aux_lem_31312 aux_sym_4746 aux_sym_10526 t
  simp only [map_mul, map_inv] at A B ⊢
  exact (aux_lem_32400 A B (fun D i => aux_eq_lem_1892 (aux_sym_5717 D i) D (t i)) hE fun D i => hT D (t i)).trans
    (AuxNs2139.aux_lem_439 fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def aux_sym_6437 (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) (D : ℕ) (i : ι) : (aux_sym_340 Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.aux_sym_1545 l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def aux_sym_317 (m : ℕ) (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) (i : ι) : aux_sym_7019 p m := (𝔞.map fun l => if l.2 i = 0 then 0 else aux_sym_253 l.1).sum
def rhs (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) (D : ℕ) (i : ι) : Ω.F := auxDef_4375 (aux_sym_6437 X 𝔞 D i) • X.ζ (aux_sym_251 (aux_sym_253 0 + aux_sym_317 m 𝔞 i))

variable {𝔞 h_step_20713 : List (ℕ × (ι → aux_sym_7932 p))} {l : ℕ × (ι → aux_sym_7932 p)} {i : ι}
theorem aux_eq_lem_1011 (h : l.2 i = 0) (D : ℕ) : aux_sym_6437 X (l :: 𝔞) D i = aux_sym_6437 X 𝔞 D i := by simp [aux_sym_6437, h]
theorem aux_eq_lem_15735 (h : l.2 i ≠ 0) (D : ℕ) :
    aux_sym_6437 X (l :: 𝔞) D i = (X.aux_sym_1545 l.1).tor p D (Units.mk0 _ h) * aux_sym_6437 X 𝔞 D i := by simp [aux_sym_6437, h]
theorem aux_eq_lem_1112 (h : l.2 i = 0) : aux_sym_317 m (l :: 𝔞) i = aux_sym_317 m 𝔞 i := by simp [aux_sym_317, h]
theorem aux_eq_lem_1123 (h : l.2 i ≠ 0) : aux_sym_317 m (l :: 𝔞) i = aux_sym_253 l.1 + aux_sym_317 m 𝔞 i := by simp [aux_sym_317, h]

theorem of_list_lem_16 (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) : (Set.range (aux_sym_317 m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (aux_sym_253 l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (aux_eq_lem_1112 h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (aux_eq_lem_1123 h).symm⟩

theorem aux_lem_20703 {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : aux_sym_317 m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [aux_eq_lem_1112 hl]
    · rw [aux_eq_lem_1123 hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem aux_lem_2612 {P : (aux_sym_340 Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.aux_sym_1545 l.1).tor p D t)) (i : ι) : P (aux_sym_6437 X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem aux_lem_26124 (a D : ℕ) (i : ι) : (X.aux_sym_1545 a).AuxNs4985 (aux_sym_6437 X 𝔞 D i).1 :=
  aux_lem_2612 X (P := fun u => (X.aux_sym_1545 a).AuxNs4985 u.1) (fun _ => Commute.one_right _) (fun _ _ => AuxNs5727.AuxNs4985.mul)
    (fun _ _ _ => X.aux_lem_18250 _ _ _) i

theorem aux_lem_2424 {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (aux_sym_6009 0 (aux_sym_253 a))) (auxDef_4375 (aux_sym_6437 X 𝔞 D i)) := by
  refine aux_lem_2612 X (P := fun u => Commute (X.a (aux_sym_6009 0 (aux_sym_253 a))) (auxDef_4375 u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine aux_lem_5383 X (aux_lem_25150 fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem aux_lem_16180 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : AuxNs3780 (X.aux_sym_1545 0) p (rhs X 𝔞) :=
  (aux_lem_12427 X (v := fun i => aux_sym_253 0 + aux_sym_317 m 𝔞 i)
    (((of_list_lem_16 𝔞).image (aux_sym_253 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [aux_lem_20703 h0]).aux_sym_303 fun D i => aux_lem_26124 X 0 D i

theorem aux_eq_lem_3640 (h : 𝔞.Perm h_step_20713) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_step_20713 D i := by
  have aux_sym_6589 : aux_sym_317 m 𝔞 i = aux_sym_317 m h_step_20713 i := (h.map _).sum_eq
  have ht : aux_sym_6437 X 𝔞 D i = aux_sym_6437 X h_step_20713 D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.aux_lem_18250 _ _ _ _)
  rw [rhs, rhs, aux_sym_6589, ht]

theorem aux_lem_2997 (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    AuxNs2139 p (fun D i => X.aux_sym_9676 0 (aux_sym_253 l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h_step_51736 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine aux_lem_33331 (fun i => l.2 i = 0) (AuxNs2139.aux_lem_439 fun D i => ?_) ?_
  · rw [rhs, rhs, aux_eq_lem_1011 X i.2, aux_eq_lem_1112 i.2, i.2, X.aux_sym_10530, one_smul]
  · have S := aux_sym_302 X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => aux_sym_6437 X 𝔞 D i) (v := fun i => aux_sym_317 m 𝔞 i)
      ((of_list_lem_16 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => aux_lem_20703 h_step_51736 _)
      (fun i => aux_lem_20703 ha _) (fun D i => aux_lem_26124 X _ D _) (fun D i => aux_lem_26124 X _ D _)
      fun D i => aux_lem_2424 X h_step_51736 ha D _
    refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans (S.trans (AuxNs2139.aux_lem_439 fun D i => ?_))
    · rw [AuxNs2134.aux_sym_9676, dite_eq_right i.2, rhs]
    · rw [rhs, aux_eq_lem_15735 X i.2, aux_eq_lem_1123 i.2]
end Right

end aux_sym_4249.AuxNs4096.SubmodulePrimeNs
