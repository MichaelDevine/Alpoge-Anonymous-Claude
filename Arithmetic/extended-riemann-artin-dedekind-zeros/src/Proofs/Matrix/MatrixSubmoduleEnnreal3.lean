module

public import Proofs.Polynomial.PolyMatrixFinset16
public import Proofs.Polynomial.PolyMatrixIdealLe
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq8

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2875

open aux_sym_4249 aux_sym_4249.aux_sym_279 Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace AuxNs1002

attribute [-instance] AddCommGroup.toIntModule

variable {T : aux_sym_223}

def aux_sym_240 (ι : Type) [DecidableEq ι] {k : ℕ} (j : Fin k) : Matrix (ι × Fin k) ι ℤ :=
  Matrix.of fun p i => if p = (i, j) then 1 else 0

def matrixDef_224 (ι : Type) [DecidableEq ι] (k n : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.2 : ℕ) < n then 1 else 0

theorem aux_eq_lem_13678 (j : Fin k) (y : ι → T.toAuxStruct26.W) (p : ι × Fin k) :
    aux_sym_47 T.toAuxStruct26.W (aux_sym_240 ι j) y p = if p.2 = j then y p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [aux_sym_9294]
  by_cases h : b = j
  · subst h
    rw [Finset.sum_eq_single a (fun i _ hi => by
        rw [aux_sym_240, Matrix.of_apply, if_neg (fun e => hi (Prod.mk.inj e).1.symm)]
        exact T.toAuxStruct26.mod.zero_smul _) (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [aux_sym_240, Matrix.of_apply, if_pos rfl, if_pos (rfl : (a, b).2 = b)]
    exact T.toAuxStruct26.mod.one_smul _
  · rw [if_neg (show (a, b).2 ≠ j from h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [aux_sym_240, Matrix.of_apply, if_neg (fun e => h (Prod.mk.inj e).2)]
    exact T.toAuxStruct26.mod.zero_smul _

theorem aux_lt_lem_306 (n : ℕ) (x : ι × Fin k → T.toAuxStruct26.W)
    (p : ι × Fin k) : aux_sym_47 T.toAuxStruct26.W (matrixDef_224 ι k n) x p = if (p.2 : ℕ) < n then x p else 0 := by
  rw [aux_sym_9294, Finset.sum_eq_single p (fun q _ hq => by
      rw [matrixDef_224, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
      exact T.toAuxStruct26.mod.zero_smul _) (fun hp => absurd (Finset.mem_univ p) hp), matrixDef_224,
    Matrix.diagonal_apply_eq]
  by_cases h : (p.2 : ℕ) < n
  · rw [if_pos h, if_pos h]
    exact T.toAuxStruct26.mod.one_smul _
  · rw [if_neg h, if_neg h]
    exact T.toAuxStruct26.mod.zero_smul _

theorem sum_eq_lem_408 (x : ι × Fin k → T.toAuxStruct26.W) :
    ∑ j, aux_sym_47 T.toAuxStruct26.W (aux_sym_240 ι j) (x ∘ fun i => (i, j)) = x := by
  funext p
  rw [Finset.sum_apply]
  simp [aux_eq_lem_13678]

omit [Fintype ι] in
theorem aux_eq_lem_3063 (m : Fin k) : low ι m = matrixDef_224 ι k m := by
  unfold low matrixDef_224
  congr 1

theorem aux_sym_46 (J : Fin k → T.Sub ι) (x : ι × Fin k → T.toAuxStruct26.W) :
    x ∈ (AuxStruct26.Sub.aux_decl_151 J).1 ↔ ∀ j, (x ∘ fun i => (i, j)) ∈ (J j).1 :=
  AuxStruct26.Sub.aux_sym_46

theorem finset_eq_lem_13 (J : Fin k → T.Sub ι) :
    AuxStruct26.Sub.aux_decl_151 J = Finset.univ.sup fun j => (J j).map (aux_sym_240 ι j) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · show (AuxStruct26.Sub.aux_decl_151 J).1 ≤ (Finset.univ.sup fun j => (J j).map (aux_sym_240 ι j)).1
    rw [AuxStruct26.Sub.eq_of_finset_lem_355]
    intro x hx
    rw [← sum_eq_lem_408 x]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => ((J j).map (aux_sym_240 ι j)).1) (Finset.mem_univ j)
        (Submodule.mem_map_of_mem ((aux_sym_46 J x).1 hx j))
  · show ((J j).map (aux_sym_240 ι j)).1 ≤ (AuxStruct26.Sub.aux_decl_151 J).1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine (aux_sym_46 J _).2 fun j' => ?_
    by_cases h : j' = j
    · subst h
      have e : (aux_sym_47 T.toAuxStruct26.W (aux_sym_240 ι j') y ∘ fun i => (i, j')) = y := by
        funext i
        simp [aux_eq_lem_13678]
      exact (congrArg (· ∈ (J j').1) e).mpr hy
    · have e : (aux_sym_47 T.toAuxStruct26.W (aux_sym_240 ι j) y ∘ fun i => (i, j')) = 0 := by
        funext i
        simp [aux_eq_lem_13678, h]
      exact (congrArg (· ∈ (J j').1) e).mpr (J j').1.zero_mem

theorem aux_iff_lem_1837 (n : ℕ) (x : ι × Fin k → T.toAuxStruct26.W) :
    x ∈ (AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k n) (⊥ : T.Sub (ι × Fin k))).1 ↔
      ∀ p : ι × Fin k, (p.2 : ℕ) < n → x p = 0 := by
  show aux_sym_47 T.toAuxStruct26.W (matrixDef_224 ι k n) x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toAuxStruct26.W)) ↔ _
  rw [Submodule.mem_bot, funext_iff]
  refine forall_congr' fun p => ?_
  rw [aux_lt_lem_306]
  by_cases h : (p.2 : ℕ) < n <;> simp [h]

theorem aux_iff_lem_1430 (m : Fin k) (x : ι × Fin k → T.toAuxStruct26.W) :
    x ∈ (AuxStruct26.Sub.aux_sym_254 (matrixDef_59 ι m) (⊥ : T.Sub ι)).1 ↔ ∀ i, x (i, m) = 0 := by
  show aux_sym_47 T.toAuxStruct26.W (matrixDef_59 ι m) x ∈ (⊥ : Submodule ℤ (ι → T.toAuxStruct26.W)) ↔ _
  rw [Submodule.mem_bot, matrixDef_59, aux_eq_lem_8387, funext_iff]
  exact Iff.rfl

theorem aux_le_lem_4220 (S : T.Sub (ι × Fin k)) :
    S ≤ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k 0) (⊥ : T.Sub (ι × Fin k)) := by
  show S.1 ≤ (AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k 0) (⊥ : T.Sub (ι × Fin k))).1
  intro x _
  rw [aux_iff_lem_1837]
  intro p hp
  exact absurd hp (Nat.not_lt_zero _)

theorem aux_eq_lem_7329 : AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k k) (⊥ : T.Sub (ι × Fin k)) = ⊥ := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [aux_iff_lem_1837]
  show _ ↔ x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toAuxStruct26.W))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    funext p
    exact h p p.2.isLt
  · rintro rfl p _
    rfl

theorem aux_lem_10716 (m : Fin k) :
    AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) (⊥ : T.Sub (ι × Fin k)) ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_59 ι m) (⊥ : T.Sub ι) =
      AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k ((m : ℕ) + 1)) (⊥ : T.Sub (ι × Fin k)) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  show x ∈ (AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) (⊥ : T.Sub (ι × Fin k))).1 ⊓
      (AuxStruct26.Sub.aux_sym_254 (matrixDef_59 ι m) (⊥ : T.Sub ι)).1 ↔ _
  rw [Submodule.mem_inf, aux_iff_lem_1837, aux_iff_lem_1430, aux_iff_lem_1837]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact h1 p hp
    · have e : p = (p.1, m) := Prod.ext rfl (Fin.ext hp)
      rw [e]
      exact h2 p.1
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), fun i => h (i, m) (Nat.lt_succ_self _)⟩

theorem aux_le_lem_10542 (J : Fin k → T.Sub ι) (m : Fin k) {S : T.Sub (ι × Fin k)}
    (hS : S ≤ AuxStruct26.Sub.aux_decl_151 J) : S.map (matrixDef_59 ι m) ≤ J m := by
  have hS' : S.1 ≤ (AuxStruct26.Sub.aux_decl_151 J).1 := hS
  show (S.map (matrixDef_59 ι m)).1 ≤ (J m).1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have h := (aux_sym_46 J x).1 (hS' hx) m
  rwa [matrixDef_59, aux_eq_lem_8387]

end AuxNs1002

open AuxNs1002

theorem aux_mem_lem_1040 (T : aux_sym_223) (J : Fin k → T.Sub ι) (aux_sym_5952 : ∀ v, J v ∈ T.C ι) :
    AuxStruct26.Sub.aux_decl_151 J ∈ T.C (ι × Fin k) := by
  rw [finset_eq_lem_13]
  exact Finset.sup_induction (p := fun S => S ∈ T.C (ι × Fin k)) (T.bot_mem' _)
    (fun _ ha _ hb => (T.C _).supClosed ha hb) fun j _ => T.matrix_fld_28 _ _ (aux_sym_5952 j)

theorem sum_le_lem_222 (T : aux_sym_223) (J : Fin k → T.Sub ι) (aux_sym_5952 : ∀ v, J v ∈ T.C ι)
    {B : T.Sub (ι × Fin k)} (hB : B ∈ T.C (ι × Fin k)) (h_step_29197 : B ≤ AuxStruct26.Sub.aux_decl_151 J) (W : Fin k → T.Sub ι)
    (hW : ∀ m, W m ≤ (B ⊓ AuxStruct26.Sub.aux_sym_254 (low ι m) ⊥).map (matrixDef_59 ι m)) :
    T.rel (AuxStruct26.Sub.aux_decl_151 J) B ≤ ∑ m, T.rel (J m) (W m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, ∀ i (h : i < k), g i = T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) :=
    ⟨fun i => if h : i < k then T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) else 0, fun i h => dif_pos h⟩
  have key : ∀ n, n ≤ k → T.rel (AuxStruct26.Sub.aux_decl_151 J) B ≤ (∑ i ∈ Finset.range n, g i) +
      T.rel (AuxStruct26.Sub.aux_decl_151 J ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k n) ⊥)
        (B ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k n) ⊥) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add, inf_eq_left.2 (aux_le_lem_4220 _),
        inf_eq_left.2 (aux_le_lem_4220 _)]
    | succ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m : Fin k, (m : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
      have ih' := ih (Nat.le_of_lt m.isLt)
      have hgm : g m = T.rel (J m) (W m) := hg m m.isLt
      have hA : AuxStruct26.Sub.aux_decl_151 J ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.aux_sym_1331 _ _ (aux_mem_lem_1040 T J aux_sym_5952) _ (T.bot_mem' _)
      have hB' : B ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.aux_sym_1331 _ _ hB _ (T.bot_mem' _)
      have hle : B ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) ⊥ ≤ AuxStruct26.Sub.aux_decl_151 J ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) ⊥ :=
        inf_le_inf_right _ h_step_29197
      have split := eq_of_matrix_lem_835 T hA hB' hle (matrixDef_59 ι m)
      rw [inf_assoc, inf_assoc, aux_lem_10716] at split
      have h_step_52881 := hW m
      rw [aux_eq_lem_3063] at h_step_52881
      have aux_sym_5060 : T.rel ((AuxStruct26.Sub.aux_decl_151 J ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) ⊥).map (matrixDef_59 ι m))
          ((B ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_224 ι k m) ⊥).map (matrixDef_59 ι m)) ≤ T.rel (J m) (W m) :=
        (AuxNs5911.aux_le_lem_5168 T (aux_le_lem_10542 J m inf_le_left)).trans
          (AuxNs5911.aux_le_lem_9646 T h_step_52881)
      rw [Finset.sum_range_succ, hgm, add_assoc]
      refine ih'.trans ?_
      rw [split]
      exact add_le_add le_rfl (add_le_add aux_sym_5060 le_rfl)
  have hk := key k le_rfl
  rw [aux_eq_lem_7329, inf_bot_eq, inf_bot_eq, T.aux_sym_7315 (le_refl (⊥ : T.Sub (ι × Fin k))),
    add_zero] at hk
  refine hk.trans (le_of_eq ?_)
  rw [Finset.sum_range fun i => g i]
  exact Finset.sum_congr rfl fun m _ => hg m m.isLt

end aux_sym_10207.aux_sym_4778.AuxNs2875
