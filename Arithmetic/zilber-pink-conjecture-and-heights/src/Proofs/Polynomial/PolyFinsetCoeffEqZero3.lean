module
public import Proofs.Measure.MeasurePolyMatrixDefs8
public import Proofs.Topology.SubalgebraFilterFinsetLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem eq_zero_of_finset_sum_lem_4 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ => ?_
  have hp : ∑ k ∈ Finset.range n, Polynomial.C (φ (c k)) * Polynomial.X ^ k = 0 := Polynomial.funext fun α => by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := congrArg (Polynomial.coeff · l) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hl] using this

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
  deg i l := by simpa using S.aux_sym_6619 i l
  aux_sym_7739 α i l := by simpa using S.fld_1121 α i l
  off α i j hij := S.aux_sym_8579 α i j (by omega)
  add := S.aux_sym_4792

theorem AuxStruct330.aux_decl_608 (S : AuxStruct330 M) : AuxNs3771 S.toAuxStruct56 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.aux_sym_10124
  deg i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.fld_1276 (i - l) l
  aux_sym_7739 α i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.fld_2204 α (i - l) l
  off α i j hij := S.fld_998 α i j (by omega)
  add := S.fld_991

namespace AuxNs3771
variable {G : AuxStruct56 M} {ε : ℤ} {U : ℕ → M.toAuxStruct26.subalgebraDef_25} {u : K → M.toAuxStruct26.subalgebraDef_25} (h : AuxNs3771 G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases h.sign with rfl | rfl
  · exact if hj : j < i then .inl (by omega) else .inr ⟨(j - i).toNat, by omega⟩
  · exact if hj : i < j then .inl (by omega) else .inr ⟨(i - j).toNat, by omega⟩

private theorem aux_eq_lem_5329 : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> rfl

private theorem aux_ne_lem_246 (i : ℤ) {l : ℕ} (hl : 0 < l) : i ≠ i + ε * l := by rcases h.sign with rfl | rfl <;> omega

theorem aux_decl_431 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by simpa [h.zero, G.idem] using h.aux_sym_7739 α i 0

theorem aux_lem_29722 : u 0 = 1 := G.aux_eq_lem_14838 fun a b => by
  rw [mul_one, G.aux_eq_lem_7251]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · rw [h.off 0 a b hab, ite_eq_right]
    rintro rfl
    simp at hab
  · rcases l.eq_zero_or_pos with rfl | hl
    · simpa [h.zero, G.idem] using h.aux_sym_7739 0 a 0
    · rw [h.aux_sym_7739, zero_pow hl.ne', zero_smul, ite_eq_right (h.aux_ne_lem_246 a hl)]

def aux_sym_303 (α : K) : M.toAuxStruct26.subalgebraDef_25ˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.aux_lem_29722]
  inv_val := by rw [← h.add, neg_add_cancel, h.aux_lem_29722]

theorem aux_lem_11522 (α β : K) : h.aux_sym_303 (α + β) = h.aux_sym_303 α * h.aux_sym_303 β := Units.ext (h.add α β)

theorem aux_eq_lem_13263 : h.aux_sym_303 0 = 1 := Units.ext h.aux_lem_29722

theorem aux_eq_lem_7670 (α : K) : h.aux_sym_303 (-α) = (h.aux_sym_303 α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.aux_lem_11522, neg_add_cancel, h.aux_eq_lem_13263])

theorem aux_eq_lem_8030 {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.aux_sym_262 τ * u (α * t) = u α * G.aux_sym_262 τ := G.aux_eq_lem_14838 fun a b => by
  rw [G.aux_eq_lem_3364, G.aux_eq_lem_1048]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · simp [h.off _ a b hab]
  · rw [h.aux_sym_7739, h.aux_sym_7739, hτ, smul_smul, smul_smul]
    congr 1
    ring

theorem aux_sym_472 {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T :=
  G.aux_lem_25929 fun i j => by
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · rw [h.off α i j hij]
      exact Stab.aux_sym_256 T
    · rw [h.aux_sym_7739]
      exact ((hU l).mul (hπ _)).smul _

theorem aux_sym_7797 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Set.InjOn (fun l : ℕ => i + ε * l) (Finset.range (n + 1)) := fun a _ b _ e => by
    have := congrArg (ε * ·) (add_left_cancel e)
    simp only [← mul_assoc, h.aux_eq_lem_5329, one_mul] at this
    exact_mod_cast this
  have side : ∀ m ∉ (Finset.range (n + 1)).image (fun l : ℕ => i + ε * l),
      G.π i * u α * G.π m = 0 ∨ G.π m * (u β * G.π (i + ε * n)) = 0 := fun m hm => by
    rcases h.cases i m with hm' | ⟨l, rfl⟩
    · exact .inl (h.off α i _ hm')
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      have e : ε * (i + ε * n - (i + ε * l)) = (n : ℤ) - l := by
        linear_combination (↑n - ↑l : ℤ) * h.aux_eq_lem_5329
      exact .inr (by rw [← mul_assoc]; exact h.off β _ _ (by rw [e]; omega))
  rw [← mul_assoc, mul_assoc _ (u β), G.aux_sym_684 _ side, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : i + ε * n = i + ε * l + ε * ↑(n - l) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    ring
  have h2 := h.aux_sym_7739 β (i + ε * l) (n - l)
  rw [← e] at h2
  calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
      = (G.π i * u α * G.π (i + ε * l)) * (G.π (i + ε * l) * u β * G.π (i + ε * n)) := by
        conv_lhs => rw [← G.idem (i + ε * l)]
        simp only [mul_assoc]
    _ = _ := by
      rw [h.aux_sym_7739, h2, smul_mul_smul_comm, mul_assoc (U l), ← mul_assoc (G.π _), h.deg, ← e,
        mul_assoc (U _), G.idem]
      simp only [mul_assoc]

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := G.aux_eq_lem_1357 fun b => by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + ε * ↑(l + m) := ⟨b - ε * ↑(l + m), by ring⟩
  have hsum : ∀ α : K, ∑ k ∈ Finset.range (l + m + 1),
      α ^ k • (U k * U (l + m - k) * G.π (i + ε * ↑(l + m)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * ↑(l + m)))) = 0 := fun α => by
    have e1 := h.aux_sym_7797 α 1 i (l + m)
    rw [← h.add, h.aux_sym_7739, add_pow] at e1
    simp only [one_pow, mul_one, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, smul_smul] at e1 ⊢
    rw [← e1, sub_self]
  have := eq_zero_of_finset_sum_lem_4 hsum (l := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add, sub_eq_zero] at this
  rw [this, smul_mul_assoc]

theorem i_sup_eq_lem_39 (s : Set ℤ) :
    ⨆ i, ((G.aux_decl_164 s).linearMapDef_4 (u 1)).linearMapDef_4 (G.π i) = ⨆ l ∈ s, ⨆ m, aux_decl_375 (U m * G.π l) := by
  simp only [G.i_sup_eq_lem_20, aux_sym_3844.i_sup_eq_lem_75, ← aux_eq_lem_10447, ← mul_assoc]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_)
    (iSup₂_le fun l hl => iSup_le fun k => ?_)
  · rcases h.cases i l with aux_sym_5033 | ⟨k, rfl⟩
    · rw [h.off 1 i _ aux_sym_5033, aux_eq_lem_16034]
      exact bot_le
    · rw [h.aux_sym_7739, one_pow, one_smul]
      exact le_iSup₂_of_le _ hl (le_iSup_of_le k le_rfl)
  · have := h.aux_sym_7739 1 (l - ε * k) k
    rw [sub_add_cancel, one_pow, one_smul] at this
    exact le_iSup_of_le (l - ε * k) (le_iSup₂_of_le l hl (congrArg aux_decl_375 this).ge)

theorem i_sup_mem_lem_4 [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, aux_decl_375 (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, aux_decl_375 (U m * G.π l)) := by
  simp only [Stab, aux_sym_3844.i_sup_eq_lem_75, ← aux_eq_lem_10447]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_,
    fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.aux_eq_lem_7251]
    split_ifs with e
    · rw [e]
      exact le_iSup₂_of_le l hl (le_iSup_of_le m le_rfl)
    · rw [mul_zero, aux_eq_lem_16034]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (aux_le_lem_8326 _ _).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end AuxNs3771
end aux_sym_4249.aux_sym_1256
