module

public import Proofs.Measure.MeasurePolyMatrixDefs3
public import Proofs.Finset.SubalgebraFinsetIndicatorLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem eq_zero_of_finset_sum_lem_4 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure AuxNs3771 (G : AuxStruct56 M) (ε : ℤ) (U : ℕ → M.toAuxStruct26.subalgebraDef_25) (u : K → M.toAuxStruct26.subalgebraDef_25) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  aux_sym_7739 : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem AuxStruct330.aux_lem_11450 (S : AuxStruct330 M) : AuxNs3771 S.toAuxStruct56 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.aux_sym_6619]
  aux_sym_7739 α i l := by rw [one_mul, S.fld_1121]
  off α i j h := S.aux_sym_8579 α i j (by omega)
  add := S.aux_sym_4792

theorem AuxStruct330.aux_decl_608 (S : AuxStruct330 M) : AuxNs3771 S.toAuxStruct56 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.aux_sym_10124
  deg i l := by simpa using S.fld_1276 (i + -1 * l) l
  aux_sym_7739 α i l := by simpa using S.fld_2204 α (i + -1 * l) l
  off α i j h := S.fld_998 α i j (by omega)
  add := S.fld_991

namespace AuxNs3771
variable {G : AuxStruct56 M} {ε : ℤ} {U : ℕ → M.toAuxStruct26.subalgebraDef_25} {u : K → M.toAuxStruct26.subalgebraDef_25} (h : AuxNs3771 G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | aux_sym_1561
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg aux_sym_1561]
    rcases h.sign with rfl | rfl <;> ring

theorem aux_decl_431 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.aux_sym_7739 α i 0

theorem aux_lem_29722 : u 0 = 1 := by
  refine G.aux_eq_lem_14838 fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.aux_sym_8686 i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.aux_decl_431, G.idem]
    · rw [h.aux_sym_7739, zero_pow l.succ_ne_zero, zero_smul, G.aux_sym_8686]
      rcases h.sign with rfl | rfl <;> omega

def aux_sym_303 (α : K) : M.toAuxStruct26.subalgebraDef_25ˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.aux_lem_29722]
  inv_val := by rw [← h.add, neg_add_cancel, h.aux_lem_29722]

theorem aux_lem_11522 (α β : K) : h.aux_sym_303 (α + β) = h.aux_sym_303 α * h.aux_sym_303 β := Units.ext (h.add α β)

theorem aux_eq_lem_13263 : h.aux_sym_303 0 = 1 := Units.ext h.aux_lem_29722

theorem aux_eq_lem_7670 (α : K) : h.aux_sym_303 (-α) = (h.aux_sym_303 α)⁻¹ := Units.ext rfl

theorem aux_eq_lem_8030 {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.aux_sym_262 τ * u (α * t) = u α * G.aux_sym_262 τ := by
  refine G.aux_eq_lem_14838 fun i j => ?_
  rw [G.aux_eq_lem_3364, G.aux_eq_lem_1048]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.aux_sym_7739, h.aux_sym_7739, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem aux_sym_472 {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.aux_lem_17323 (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.aux_sym_256 T
  · rw [h.aux_sym_7739]
    exact ((hU l).mul (hπ _)).smul _

theorem aux_sym_7797 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.aux_sym_684 ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.aux_sym_7739, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.aux_sym_7739, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.aux_eq_lem_1357 fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := eq_zero_of_finset_sum_lem_4 (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.aux_sym_7797 α 1 i (l + m)
    rw [← h.add, h.aux_sym_7739, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem i_sup_eq_lem_39 (s : Set ℤ) :
    ⨆ i, ((G.aux_decl_164 s).linearMapDef_4 (u 1)).linearMapDef_4 (G.π i) = ⨆ l ∈ s, ⨆ m, aux_decl_375 (U m * G.π l) := by
  simp only [← Sub.aux_eq_lem_2636]
  simp only [G.i_sup_eq_lem_20]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, aux_eq_lem_16034]
      exact bot_le
    · rw [h.aux_sym_7739]
      exact (aux_le_lem_8326 _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => aux_decl_375 (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.aux_sym_7739, one_pow, one_smul]

theorem i_sup_mem_lem_4 [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, aux_decl_375 (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, aux_decl_375 (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, aux_decl_375 (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, aux_decl_375 (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => aux_decl_375 (U m * G.π l)) m)
  simp only [Stab, aux_sym_3844.i_sup_eq_lem_75, ← aux_eq_lem_10447]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.aux_eq_lem_7251]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, aux_eq_lem_16034]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (aux_le_lem_8326 _ _).trans (le l hl _)
end AuxNs3771
end aux_sym_4249.aux_sym_1256
