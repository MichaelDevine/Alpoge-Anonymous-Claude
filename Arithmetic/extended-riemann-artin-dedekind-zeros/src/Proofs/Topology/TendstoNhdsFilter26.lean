module
public import Proofs.Measure.MeasureMatrixTendsto15
import Proofs.Measure.MeasureMatrixTendstoMem3
import Proofs.Measure.MeasureMatrixTendstoLe8
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5
import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249

variable (T : aux_sym_223)

def AuxNs311 (Λ : T.Sub Unit) : Prop := Λ ∈ T.L Unit ∧ ∃ φ, T.aux_sym_388 Λ φ

namespace aux_sym_223

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem aux_mem_lem_114 : T.o ∈ T.C Unit := by
  have h := T.fld_1412 Unit (T.aux_sym_2712 Unit)
  rwa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] at h

theorem aux_le_lem_2039 (h : AuxNs311 T Λ) : ∃ ψ, 0 ≤ ψ ∧ T.aux_sym_388 Λ ψ := by
  obtain ⟨φ, h1, h2⟩ := h.2
  refine ⟨max φ 0, le_max_right _ _, ?_, ?_⟩
  · exact (aux_sym_4249.aux_sym_223.aux_sym_9837 (le_max_left φ 0) aux_mem_lem_114).trans h1
  · exact h2.trans (aux_sym_4249.aux_sym_223.aux_sym_9837 (neg_le_neg (le_max_left φ 0)) aux_mem_lem_114)

theorem aux_le_lem_5199 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.aux_sym_388 Λ ψ) (a : ℝ) :
    T.aux_sym_9569 (a + ψ) (T.o.pow ι) ≤ T.aux_sym_9569 a (Λ.pow ι) := by
  have h_step_37777 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  have h_step_42227 : Λ.pow ι ∈ T.C ι := T.fld_1412 ι (AuxStruct262.aux_lem_26 hΛ)
  rw [aux_sym_4249.aux_sym_223.aux_lem_19528 a ψ h_step_37777]
  refine (aux_sym_4249.aux_sym_223.aux_sym_4375 a (T.aux_sym_7336 ψ _ h_step_37777) h_step_42227).mpr ?_
  rw [aux_sym_4249.aux_sym_223.aux_lem_31648 ψ aux_mem_lem_114]
  exact aux_sym_4249.AuxStruct26.Sub.aux_lem_22845 hb.1

theorem aux_le_lem_5156 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.aux_sym_388 Λ ψ) (a : ℝ) :
    T.aux_sym_9569 a (Λ.pow ι) ≤ T.aux_sym_9569 (a - ψ) (T.o.pow ι) := by
  have h_step_37777 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  have h_step_42227 : Λ.pow ι ∈ T.C ι := T.fld_1412 ι (AuxStruct262.aux_lem_26 hΛ)
  rw [sub_eq_add_neg, aux_sym_4249.aux_sym_223.aux_lem_19528 a (-ψ) h_step_37777]
  refine (aux_sym_4249.aux_sym_223.aux_sym_4375 a h_step_42227 (T.aux_sym_7336 (-ψ) _ h_step_37777)).mpr ?_
  rw [aux_sym_4249.aux_sym_223.aux_lem_31648 (-ψ) aux_mem_lem_114]
  exact aux_sym_4249.AuxStruct26.Sub.aux_lem_22845 hb.2

theorem aux_mem_lem_358 (h : AuxNs311 T Λ) (ι : Type) [Fintype ι] : Λ.pow ι ∈ T.L ι :=
  AuxStruct262.aux_lem_26 h.1

theorem aux_ne_lem_7 (h : AuxNs311 T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    T.rel A (Λ.pow ι) ≠ ∞ ∧ T.rel (Λ.pow ι) A ≠ ∞ :=
  ⟨AuxStruct262.aux_ne_lem_71 ⟨A, hA⟩ ⟨_, aux_mem_lem_358 h ι⟩, AuxStruct262.aux_ne_lem_71 ⟨_, aux_mem_lem_358 h ι⟩ ⟨A, hA⟩⟩

theorem aux_eq_lem_15998 (s : ℝ) {A : T.Sub ι} (hA : A ∈ T.L ι) : (T.shift s ι ⟨A, hA⟩).1 = T.aux_sym_9569 (-s) A := by
  rw [T.fld_178 (-s) ⟨A, hA⟩, neg_neg]

theorem ennreal_card_le_lem (h : AuxNs311 T Λ) (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    Λ.pow ι ≤ (T.shift s ι ⟨_, aux_mem_lem_358 h ι⟩).1 ∧
      T.rel (T.shift s ι ⟨_, aux_mem_lem_358 h ι⟩).1 (Λ.pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have hP := aux_mem_lem_358 h ι
  have h_step_29835 : Λ.pow ι ∈ T.C ι := T.fld_1412 ι hP
  have hle : Λ.pow ι ≤ (T.shift s ι ⟨_, hP⟩).1 := by
    rw [aux_eq_lem_15998 s hP]
    have e : T.aux_sym_9569 s (T.aux_sym_9569 (-s) (Λ.pow ι)) = Λ.pow ι := by
      rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 s (-s) h_step_29835, add_neg_cancel, aux_sym_4249.aux_sym_223.aux_eq_lem_845 h_step_29835]
    calc Λ.pow ι = T.aux_sym_9569 s (T.aux_sym_9569 (-s) (Λ.pow ι)) := e.symm
      _ ≤ T.aux_sym_9569 (-s) (Λ.pow ι) := T.aux_sym_2354 s hs _ (T.aux_sym_7336 (-s) _ h_step_29835)
  refine ⟨hle, ?_⟩
  have h1 := AuxStruct262.aux_eq_lem_9990 (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h2 := AuxStruct262.aux_eq_lem_10937 (N := T.toAuxStruct262) (ι := ι) s ⟨_, hP⟩
  have h3 : T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1 = 0 := T.aux_sym_7315 hle
  have aux_sym_8036 := AuxStruct262.aux_ne_lem_71 (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h4 : (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal = s * Fintype.card ι := by
    have h_step_48525 : T.toAuxStruct262.aux_sym_10069 (T.shift s ι ⟨_, hP⟩).1 - T.toAuxStruct262.aux_sym_10069 (Λ.pow ι) =
        (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1).toReal :=
      h1
    rw [h2, h3, ENNReal.toReal_zero] at h_step_48525
    linarith
  rw [← h4, ENNReal.ofReal_toReal aux_sym_8036]

theorem aux_eq_lem_15270 (h : AuxNs311 T Λ) (t φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    T.aux_sym_9569 t S ⊔ T.aux_sym_9569 φ (Λ.pow ι) = T.aux_sym_9569 t (S ⊔ T.aux_sym_9569 (φ - t) (Λ.pow ι)) := by
  have h_step_29835 : Λ.pow ι ∈ T.C ι := T.fld_1412 ι (aux_mem_lem_358 h ι)
  rw [aux_sym_4249.aux_sym_223.aux_eq_lem_4766 t hS (T.aux_sym_7336 _ _ h_step_29835), ← aux_sym_4249.aux_sym_223.aux_lem_19528 t (φ - t) h_step_29835,
    show t + (φ - t) = φ by ring]

theorem aux_mem_lem_1560 (h : AuxNs311 T Λ) (φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    S ⊔ T.aux_sym_9569 φ (Λ.pow ι) ∈ T.L ι := by
  obtain ⟨ψ, -, hb⟩ := aux_le_lem_2039 h
  have hW := T.fld_2495 (φ + ψ) S hS
  have h_step_34380 : T.aux_sym_9569 φ (Λ.pow ι) ∈ T.L ι := aux_sym_4249.aux_sym_223.aux_mem_lem_1060 φ (aux_mem_lem_358 h ι)
  have heq : S ⊔ T.aux_sym_9569 φ (Λ.pow ι) = (S ⊔ T.aux_sym_9569 (φ + ψ) (T.o.pow ι)) ⊔ T.aux_sym_9569 φ (Λ.pow ι) := by
    rw [sup_assoc, sup_eq_right.mpr (aux_le_lem_5199 h.1 hb φ)]
  rw [heq]
  exact Sublattice.sup_mem hW h_step_34380

theorem aux_le_lem_5057 (S S' : T.Sub ι) {A A' : T.Sub ι} (hA : A ≤ A') :
    T.rel (S ⊔ S' ⊔ A') (S' ⊔ A') ≤ T.rel (S ⊔ S' ⊔ A) (S' ⊔ A) := by
  have h := AuxStruct318.aux_le_lem_7067 _ (S ⊔ S' ⊔ A) (S' ⊔ A) A'
  rwa [sup_assoc (S ⊔ S') A A', sup_assoc S' A A', sup_eq_right.mpr hA] at h

theorem i_sup_eq_lem_37 (h : AuxNs311 T Λ) {S : T.Sub ι} (hS : S ∈ T.C ι) {S' : T.Sub ι}
    (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℕ, T.rel (S ⊔ S' ⊔ T.aux_sym_9569 φ (Λ.pow ι)) (S' ⊔ T.aux_sym_9569 φ (Λ.pow ι)) := by
  obtain ⟨ψ, -, hb⟩ := aux_le_lem_2039 h
  have h_step_37777 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  rw [T.aux_sym_3789 S hS S' hS']
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun n => ?_)
  · refine le_iSup_of_le (m + ⌈ψ⌉₊) (aux_le_lem_5057 S S' ?_)
    refine (aux_le_lem_5156 h.1 hb _).trans (aux_sym_4249.aux_sym_223.aux_sym_9837 ?_ h_step_37777)
    have := Nat.le_ceil ψ
    push_cast
    linarith
  · refine le_iSup_of_le ⌈(n : ℝ) + ψ⌉₊ (aux_le_lem_5057 S S' ?_)
    exact (aux_sym_4249.aux_sym_223.aux_sym_9837 (Nat.le_ceil _) h_step_37777).trans (aux_le_lem_5199 h.1 hb _)

theorem aux_eq_lem_2260 (h : AuxNs311 T Λ) (S : ℕ → T.Sub ι) (hL : ∀ n, S n ∈ T.L ι)
    (hS : ∀ n, S n = S (n + 1) ⊔ T.aux_sym_9569 n (Λ.pow ι)) :
    ∃ A ∈ T.C ι, ∀ n : ℕ, A ⊔ T.aux_sym_9569 n (Λ.pow ι) = S n := by
  obtain ⟨ψ, -, hb⟩ := aux_le_lem_2039 h
  have h_step_37777 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  have h_step_29835 : Λ.pow ι ∈ T.C ι := T.fld_1412 ι (aux_mem_lem_358 h ι)
  set k := ⌈ψ⌉₊ with hk
  have h_step_20450 : ψ ≤ k := Nat.le_ceil ψ
  have key : ∀ m : ℕ, T.aux_sym_9569 ((m + k : ℕ) : ℝ) (Λ.pow ι) ≤ T.aux_sym_9569 (m : ℝ) (T.o.pow ι) := fun m =>
    (aux_le_lem_5156 h.1 hb _).trans (aux_sym_4249.aux_sym_223.aux_sym_9837 (by push_cast; linarith) h_step_37777)
  have low : ∀ n : ℕ, T.aux_sym_9569 ((n + k : ℕ) : ℝ) (T.o.pow ι) ≤ T.aux_sym_9569 (n : ℝ) (Λ.pow ι) := fun n =>
    (aux_sym_4249.aux_sym_223.aux_sym_9837 (by push_cast; linarith) h_step_37777).trans (aux_le_lem_5199 h.1 hb _)
  have hmem : ∀ m : ℕ, S (m + k) ⊔ T.aux_sym_9569 (m : ℝ) (T.o.pow ι) ∈ T.L ι := fun m =>
    Sublattice.sup_mem (hL _) (aux_sym_4249.aux_sym_223.aux_mem_lem_1060 _ (T.aux_sym_2712 ι))
  have aux_sym_5024 : ∀ m : ℕ, S (m + k) ⊔ T.aux_sym_9569 (m : ℝ) (T.o.pow ι) =
      S (m + 1 + k) ⊔ T.aux_sym_9569 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ⊔ T.aux_sym_9569 (m : ℝ) (T.o.pow ι) := by
    intro m
    have hm1 : T.aux_sym_9569 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ≤ T.aux_sym_9569 (m : ℝ) (T.o.pow ι) :=
      aux_sym_4249.aux_sym_223.aux_sym_9837 (by push_cast; linarith) h_step_37777
    rw [show m + 1 + k = m + k + 1 by omega, hS (m + k),
      sup_assoc (S (m + k + 1)) (T.aux_sym_9569 ((m + k : ℕ) : ℝ) (Λ.pow ι)), sup_eq_right.mpr (key m),
      sup_assoc (S (m + k + 1)) (T.aux_sym_9569 ((m + 1 : ℕ) : ℝ) (T.o.pow ι)), sup_eq_right.mpr hm1]
  obtain ⟨A, hA, h_step_25880⟩ := T.limit (fun m => S (m + k) ⊔ T.aux_sym_9569 (m : ℝ) (T.o.pow ι)) hmem aux_sym_5024
  have h_step_34918 : ∀ n j : ℕ, S n = S (n + j) ⊔ T.aux_sym_9569 (n : ℝ) (Λ.pow ι) := by
    intro n j
    induction j with
    | zero =>
      rw [Nat.add_zero, eq_comm, sup_eq_left]
      rw [hS n]
      exact le_sup_right
    | succ j ih =>
      have hj : T.aux_sym_9569 ((n + j : ℕ) : ℝ) (Λ.pow ι) ≤ T.aux_sym_9569 (n : ℝ) (Λ.pow ι) :=
        aux_sym_4249.aux_sym_223.aux_sym_9837 (by push_cast; linarith) h_step_29835
      rw [ih, hS (n + j), sup_assoc, sup_eq_right.mpr hj, Nat.add_assoc]
  refine ⟨A, hA, fun n => ?_⟩
  have hlo := low n
  calc A ⊔ T.aux_sym_9569 (n : ℝ) (Λ.pow ι)
      = A ⊔ (T.aux_sym_9569 ((n + k : ℕ) : ℝ) (T.o.pow ι) ⊔ T.aux_sym_9569 (n : ℝ) (Λ.pow ι)) := by
        rw [sup_eq_right.mpr hlo]
    _ = (A ⊔ T.aux_sym_9569 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.aux_sym_9569 (n : ℝ) (Λ.pow ι) := (sup_assoc _ _ _).symm
    _ = (S (n + k + k) ⊔ T.aux_sym_9569 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.aux_sym_9569 (n : ℝ) (Λ.pow ι) := by
        rw [h_step_25880 (n + k)]
    _ = S (n + k + k) ⊔ T.aux_sym_9569 (n : ℝ) (Λ.pow ι) := by
        rw [sup_assoc, sup_eq_right.mpr hlo]
    _ = S n := by
        rw [show n + k + k = n + (k + k) by omega]
        exact (h_step_34918 n (k + k)).symm

theorem tendsto_nhds_lem_189 (h : AuxNs311 T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.rel A (T.aux_sym_9569 (-φ) (Λ.pow ι)) + T.rel (T.aux_sym_9569 φ (Λ.pow ι)) A) atTop (𝓝 0) := by
  obtain ⟨ψ, -, hb⟩ := aux_le_lem_2039 h
  have hg := (T.tails A hA).comp (tendsto_atTop_add_const_right atTop (-ψ) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) ?_
  intro φ
  simp only [Function.comp, id]
  refine add_le_add (AuxNs2399.aux_le_lem_9646 _ A ?_) (AuxNs2399.aux_le_lem_5168 _ ?_ A)
  · have e := aux_le_lem_5199 (ι := ι) h.1 hb (-φ)
    rwa [show -φ + ψ = -(φ + -ψ) by ring] at e
  · have e := aux_le_lem_5156 (ι := ι) h.1 hb φ
    rwa [sub_eq_add_neg] at e

end aux_sym_223

def _root_.aux_sym_4249.aux_sym_223.aux_sym_4025 (T : aux_sym_223) (Λ : T.Sub Unit) (h : AuxNs311 T Λ) : aux_sym_223 :=
  { T with
    o := Λ
    aux_sym_2712 := fun ι _ => aux_sym_223.aux_mem_lem_358 h ι
    fin := fun _ hA => aux_sym_223.aux_ne_lem_7 h hA
    fld_1308 := fun s ι _ hs => aux_sym_223.ennreal_card_le_lem h s ι hs
    aux_sym_8679 := fun t φ _ _ _ hS => aux_sym_223.aux_eq_lem_15270 h t φ hS
    fld_2495 := fun φ _ _ _ hS => aux_sym_223.aux_mem_lem_1560 h φ hS
    aux_sym_3789 := fun _ hS _ hS' => aux_sym_223.i_sup_eq_lem_37 h hS hS'
    limit := fun S hL hS => aux_sym_223.aux_eq_lem_2260 h S hL hS
    tails := fun _ hA => aux_sym_223.tendsto_nhds_lem_189 h hA }

namespace aux_sym_223

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

@[simp] theorem aux_eq_lem_6758 (h : AuxNs311 T Λ) : (T.aux_sym_4025 Λ h).o = Λ := rfl

@[simp] theorem aux_eq_lem_6262 (h : AuxNs311 T Λ) : (T.aux_sym_4025 Λ h).L ι = T.L ι := rfl

@[simp] theorem aux_eq_lem_5826 (h : AuxNs311 T Λ) : (T.aux_sym_4025 Λ h).C ι = T.C ι := rfl

@[simp] theorem aux_eq_lem_16151 (h : AuxNs311 T Λ) (t : ℝ) (S : T.Sub ι) : (T.aux_sym_4025 Λ h).aux_sym_9569 t S = T.aux_sym_9569 t S := rfl

@[simp] theorem aux_eq_lem_10714 (h : AuxNs311 T Λ) (S S' : T.Sub ι) : (T.aux_sym_4025 Λ h).rel S S' = T.rel S S' := rfl

theorem card_eq_lem_60 (U : T.Sub Unit) :
    T.toAuxStruct262.aux_sym_10069 (U.pow ι) = Fintype.card ι * T.toAuxStruct262.aux_sym_10069 U := by
  simp only [AuxStruct262.aux_sym_10069, aux_sym_4249.aux_sym_223.aux_eq_lem_16223]
  rw [AuxStruct318.card_eq_lem_202, AuxStruct318.card_eq_lem_202, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

theorem card_eq_lem_6 (h : AuxNs311 T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    (T.aux_sym_4025 Λ h).toAuxStruct262.aux_sym_10069 A = T.toAuxStruct262.aux_sym_10069 A - Fintype.card ι * T.toAuxStruct262.aux_sym_10069 Λ := by
  have h1 := AuxStruct262.aux_eq_lem_9990 (N := T.toAuxStruct262) ⟨A, hA⟩ ⟨_, aux_mem_lem_358 h ι⟩
  have h2 := card_eq_lem_60 (T := T) (ι := ι) Λ
  show (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal = _
  have h_step_48525 : T.toAuxStruct262.aux_sym_10069 A - T.toAuxStruct262.aux_sym_10069 (Λ.pow ι) =
      (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal := h1
  linarith

end aux_sym_223

end aux_sym_10207.AuxNs1824
