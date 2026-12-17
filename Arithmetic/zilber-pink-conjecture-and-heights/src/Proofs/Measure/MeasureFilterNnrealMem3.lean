module

public import Proofs.Measure.MeasureSubgroupEventuallyEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1069
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {G : Type} [Group G]
theorem aux_mem_lem_54 (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section AuxStruct334
variable {O : ℕ → AuxNs12 K G} (d : ∀ n, AuxNs1852 (O n).a (O (n + 1)).a)
def aux_decl_214 {n m : ℕ} (h : n ≤ m) : AuxNs1852 (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => AuxNs1852 (O n).a (O m).a) (AuxNs651.aux_sym_169 _).aux_sym_10573
    (fun k _ D => D.trans (d k)) h
theorem aux_eq_lem_13640 (n : ℕ) (x) : (aux_decl_214 d (le_refl n)).aux_sym_4638 x = x := by
  simp [aux_decl_214, Nat.leRec_self]
theorem aux_eq_lem_6678 {n m : ℕ} (h : n ≤ m) (x) :
    (aux_decl_214 d (h.trans m.le_succ)).aux_sym_4638 x = (d m).aux_sym_4638 ((aux_decl_214 d h).aux_sym_4638 x) := by
  simp only [aux_decl_214, Nat.leRec_succ _ _ h]; rfl
theorem aux_eq_lem_7355 {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).aux_sym_4638 (x m)) {m : ℕ}
    (h : n ≤ m) : x m = (aux_decl_214 d h).aux_sym_4638 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [aux_eq_lem_13640]
  | succ m h ih => rw [aux_eq_lem_6678, hx m h, ih]
theorem aux_eq_lem_6390 {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (aux_decl_214 d (n.le_succ.trans h)).aux_sym_4638 x = (aux_decl_214 d h).aux_sym_4638 ((d n).aux_sym_4638 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [aux_eq_lem_6678 d le_rfl, aux_eq_lem_13640, aux_eq_lem_13640]
  | succ m h ih => rw [aux_eq_lem_6678 d (n.le_succ.trans h), aux_eq_lem_6678 d h, ih]

end AuxStruct334

theorem aux_lem_292 (O : ℕ → AuxNs12 K G) (d : ∀ n, AuxNs1852 (O n).a (O (n + 1)).a) :
    ∃ (Ω : AuxNs12 K G) (l : ∀ n, AuxNs1852 (O n).a Ω.a),
      (∀ n x, (l (n + 1)).aux_sym_4638 ((d n).aux_sym_4638 x) = (l n).aux_sym_4638 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).aux_sym_4638 (x m) ∧ y (m + 1) = (d m).aux_sym_4638 (y m) ∧ aux_sym_6129 (x m) (y m) = t) →
        aux_sym_6129 ((l n).aux_sym_4638 (x n)) ((l n).aux_sym_4638 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := aux_exists_lem_556 (hyperfilter ℕ) O
  choose l hl using fun n => U.aux_eq_lem_3842 (aux_mem_lem_54 n) fun m hm => aux_decl_214 d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · let z : ∀ m, (O m).M.F := fun m => if hm : n ≤ m then (aux_decl_214 d hm).aux_sym_4638 x else 0
    rw [(hl n x z fun m hm => dite_eq_left hm).2, (hl (n + 1) _ z fun m hm => ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (aux_eq_lem_6390 d hm x)
  · obtain ⟨aux_sym_4382, hx⟩ := hl n (x n) x fun m hm => aux_eq_lem_7355 d (fun k hk => (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm => aux_eq_lem_7355 d (fun k hk => (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toAuxStruct134.tendsto_nhds_lem_260 (fun m => (O m).one) aux_sym_4382 ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [aux_mem_lem_54 n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → AuxNs3481 K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def auxDef_12112 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.aux_sym_169 _) (fun k _ D => D.trans (E k)) h
theorem aux_eq_lem_7769 (n : ℕ) : auxDef_12112 E (le_refl n) = Ext.aux_sym_169 _ := by
  simp [auxDef_12112, Nat.leRec_self]
theorem aux_eq_lem_10769 {n m : ℕ} (h : n ≤ m) :
    auxDef_12112 E (h.trans m.le_succ) = (auxDef_12112 E h).trans (E m) := by
  simp only [auxDef_12112, Nat.leRec_succ _ _ h]
theorem aux_eq_lem_6592 {n m : ℕ} (h : n + 1 ≤ m) :
    auxDef_12112 E (n.le_succ.trans h) = (E n).trans (auxDef_12112 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [aux_eq_lem_10769 E le_rfl, aux_eq_lem_7769, aux_eq_lem_7769]; rfl
  | succ m h ih => rw [aux_eq_lem_10769 E (n.le_succ.trans h), aux_eq_lem_10769 E h, ih]; rfl

end Ext

theorem aux_eq_lem_13631 (S : ℕ → AuxNs3481 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : AuxNs3481 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := aux_exists_lem_556 (hyperfilter ℕ) fun n => (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := aux_exists_lem_556 (hyperfilter ℕ) fun n => (S n).tgt
  obtain ⟨D, hgr, h_step_5932⟩ :=
    U.toAuxStruct134.aux_eq_lem_14976 (fun n => (S n).src.one) U'.toAuxStruct134 fun n => (S n).d.toAuxStruct334
  have aux_sym_2144 : ∀ g ι [Fintype ι] A,
      D.aux_sym_8744 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.aux_sym_8744 ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n => (S n).d.aux_sym_2144 g ι (B n))
  let T : AuxNs3481 K G := ⟨P, P', { D with aux_sym_2144 }⟩
  choose J aux_sym_5952 using fun n => U.aux_eq_lem_1930 (aux_mem_lem_54 n) fun m hm => (auxDef_12112 E hm).i
  choose J' hJ' using fun n => U'.aux_eq_lem_1930 (aux_mem_lem_54 n) fun m hm => (auxDef_12112 E hm).i'
  refine ⟨T, fun n => ⟨J n, J' n, fun x => ?_⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m => if hm : n ≤ m then (auxDef_12112 E hm).i.aux_sym_4638 x else 0
    obtain ⟨ty, hy⟩ := (aux_sym_5952 n).2 x y fun m hm => dite_eq_left hm
    refine (congrArg D.aux_sym_4638 hy).trans ((h_step_5932 y ty).trans ((hJ' n).2 _ _ fun m hm => ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((auxDef_12112 E hm).comm x)
  · rw [(aux_sym_5952 n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (aux_sym_5952 (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [aux_eq_lem_6592]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [aux_eq_lem_6592]; rfl)

end aux_sym_4249.aux_sym_1256.AuxNs1069
