module

public import Proofs.Measure.MeasureSubgroupEventuallyEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1069
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {G : Type} [Group G]

theorem aux_mem_lem_54 (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section AuxStruct334
variable {O : ℕ → AuxNs12 K G} (d : ∀ n, AuxNs1852 (O n).a (O (n + 1)).a)
def aux_decl_214 {n m : ℕ} (h : n ≤ m) : AuxNs1852 (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => AuxNs1852 (O n).a (O m).a) (AuxNs651.aux_sym_169 _).aux_sym_10573 (fun k _ D => D.trans (d k)) h
theorem aux_eq_lem_13640 (n : ℕ) (x) : (aux_decl_214 d (le_refl n)).aux_sym_4638 x = x := by
  rw [aux_decl_214, Nat.leRec_self]; rfl
theorem aux_eq_lem_6678 {n m : ℕ} (h : n ≤ m) (x) :
    (aux_decl_214 d (h.trans m.le_succ)).aux_sym_4638 x = (d m).aux_sym_4638 ((aux_decl_214 d h).aux_sym_4638 x) := by
  rw [aux_decl_214, Nat.leRec_succ (h1 := h)]; rfl
theorem aux_eq_lem_7355 {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).aux_sym_4638 (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (aux_decl_214 d h).aux_sym_4638 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [aux_eq_lem_13640]
  | succ m h ih => rw [aux_eq_lem_6678 d h, ← ih, hx m h]
theorem aux_eq_lem_6390 {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (aux_decl_214 d (n.le_succ.trans h)).aux_sym_4638 x = (aux_decl_214 d h).aux_sym_4638 ((d n).aux_sym_4638 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [aux_eq_lem_13640, aux_eq_lem_6678 d (le_refl n), aux_eq_lem_13640]
  | succ m h ih => rw [aux_eq_lem_6678 d h, ← ih, aux_eq_lem_6678 d (n.le_succ.trans h)]
end AuxStruct334

theorem aux_lem_292 (O : ℕ → AuxNs12 K G) (d : ∀ n, AuxNs1852 (O n).a (O (n + 1)).a) :
    ∃ (Ω : AuxNs12 K G) (l : ∀ n, AuxNs1852 (O n).a Ω.a), (∀ n x, (l (n + 1)).aux_sym_4638 ((d n).aux_sym_4638 x) = (l n).aux_sym_4638 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).aux_sym_4638 (x m) ∧ y (m + 1) = (d m).aux_sym_4638 (y m) ∧ aux_sym_6129 (x m) (y m) = t) →
        aux_sym_6129 ((l n).aux_sym_4638 (x n)) ((l n).aux_sym_4638 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := aux_exists_lem_556 (hyperfilter ℕ) O
  choose l hl using fun n => U.aux_eq_lem_3842 (aux_mem_lem_54 n) fun m (h : n ≤ m) => aux_decl_214 d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := aux_lem_131 (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (aux_decl_214 d h).aux_sym_4638 x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (aux_eq_lem_6390 d h x)).2
  · obtain ⟨aux_sym_4382, ex⟩ := hl n (x n) x fun m => aux_eq_lem_7355 d fun k hk => (h k hk).1
    obtain ⟨ty, aux_sym_5223⟩ := hl n (y n) y fun m => aux_eq_lem_7355 d fun k hk => (h k hk).2.1
    rw [ex, aux_sym_5223]
    refine tendsto_nhds_unique (U.toAuxStruct134.tendsto_nhds_lem_260 (fun m => (O m).one) aux_sym_4382 ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [aux_mem_lem_54 n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → AuxNs3481 K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def auxDef_12112 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.aux_sym_169 _) (fun k _ D => D.trans (E k)) h
theorem aux_eq_lem_7769 (n : ℕ) : auxDef_12112 E (le_refl n) = Ext.aux_sym_169 _ := Nat.leRec_self _ _
theorem aux_eq_lem_10769 {n m : ℕ} (h : n ≤ m) : auxDef_12112 E (h.trans m.le_succ) = (auxDef_12112 E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem aux_eq_lem_6592 {n m : ℕ} (h : n + 1 ≤ m) : auxDef_12112 E (n.le_succ.trans h) = (E n).trans (auxDef_12112 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [aux_eq_lem_7769, aux_eq_lem_10769 E (le_refl n), aux_eq_lem_7769]; rfl
  | succ m h ih => rw [aux_eq_lem_10769 E h, aux_eq_lem_10769 E (n.le_succ.trans h), ih]; rfl
end Ext

theorem aux_eq_lem_13631 (S : ℕ → AuxNs3481 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : AuxNs3481 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := aux_exists_lem_556 (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := aux_exists_lem_556 (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, aux_sym_8744, aux_sym_4638⟩ := U.toAuxStruct134.aux_eq_lem_14976 (fun m => (S m).src.one) U'.toAuxStruct134 fun m => (S m).d.toAuxStruct334
  have aux_sym_2144 : ∀ g ι [Fintype ι] A, D.aux_sym_8744 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.aux_sym_8744 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, aux_sym_8744, AuxNs1852.aux_sym_2144]
  choose j app lim using fun n => U.aux_eq_lem_1930 (aux_mem_lem_54 n) fun m (h : n ≤ m) => (auxDef_12112 E h).i
  choose j' app' lim' using fun n => U'.aux_eq_lem_1930 (aux_mem_lem_54 n) fun m (h : n ≤ m) => (auxDef_12112 E h).i'
  have comm : ∀ n x, D.aux_sym_4638 ((j n).aux_sym_4638 x) = (j' n).aux_sym_4638 ((S n).d.aux_sym_4638 x) := fun n x => by
    obtain ⟨y, hy⟩ := aux_lem_131 (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (auxDef_12112 E h).i.aux_sym_4638 x
    obtain ⟨aux_sym_10867, e⟩ := lim n x y hy
    rw [e, aux_sym_4638 y aux_sym_10867]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (auxDef_12112 E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, aux_sym_2144⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := aux_lem_131 (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (auxDef_12112 E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), aux_eq_lem_6592 E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := aux_lem_131 (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (auxDef_12112 E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), aux_eq_lem_6592 E h]; rfl).trans
      (app' n ι A T hT).symm

end aux_sym_4249.aux_sym_1256.AuxNs1069
