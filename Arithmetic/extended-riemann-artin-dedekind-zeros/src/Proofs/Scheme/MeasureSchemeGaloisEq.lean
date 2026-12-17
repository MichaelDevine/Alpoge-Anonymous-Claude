module

public import Proofs.Measure.MeasurableMeasureGalois7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

theorem aux_lem_23003 (F : E.AuxNs1635) {k aux_sym_2730 : ℕ} (hk : k < F.r) (h_step_3248 : aux_sym_2730 = k ∨ aux_sym_2730 = k + 1) :
    aux_sym_4646 F aux_sym_2730 = aux_sym_4518 Finset.univ fun α : Option (Spec k F.S.r ⊕ Unit) =>
      E.ℛ.aux_sym_3555 (F.e (aux_sym_233 k F.S.r α)) (F.S.N (aux_sym_233 k F.S.r α)) (aux_sym_5721 F aux_sym_2730 (aux_sym_233 k F.S.r α)) := by
  classical
  have hR : F.S.r = F.r := F.r_eq
  have h_step_53081 : k < F.S.r := by omega
  have h_step_42498 : aux_sym_2730 ≤ F.S.r := by rcases h_step_3248 with rfl | rfl <;> omega
  let g : ℕ → E.w.W.M.F := fun n => E.ℛ.aux_sym_3555 (F.e n) (F.S.N n) (aux_sym_5721 F aux_sym_2730 n)
  let u : Fin (F.S.r + 1) → E.w.W.M.F := fun n => g n
  let idx : Fin aux_sym_2730 ⊕ Fin (F.S.r + 1 - aux_sym_2730) → ℕ := fun α =>
    Sum.elim (fun i : Fin aux_sym_2730 => (i : ℕ)) (fun i : Fin (F.S.r + 1 - aux_sym_2730) => aux_sym_2730 + (i : ℕ)) α
  let Γ : Fin aux_sym_2730 ⊕ Fin (F.S.r + 1 - aux_sym_2730) → Type := fun α => aux_sym_8728 E.w.D (F.S.N (idx α))
  let Z : ∀ α, aux_sym_1797 → Γ α := fun α => aux_sym_5721 F aux_sym_2730 (idx α)
  have hU := F.X.aux_lem_18355 aux_sym_2730 h_step_42498
  have h1 := aux_sym_1069.aux_lem_17925 hU (Equiv.prodAssoc _ _ _).symm
  have h2 := aux_sym_1069.aux_sym_9113 h1
  have aux_sym_5944 : AuxNs2909 fun ω α => Z α ω := by
    have h3 := aux_sym_1069.aux_lem_17925 h2 (Equiv.sumPiEquivProdPi Γ).symm
    convert h3 using 2 with ω
    funext α
    rcases α with i | i
    · have hi : (i : ℕ) < aux_sym_2730 := i.isLt
      show aux_sym_5721 F aux_sym_2730 (i : ℕ) ω = F.X.X' (i : ℕ) ω
      simp [aux_sym_5721, hi]
    · have hi : ¬ aux_sym_2730 + (i : ℕ) < aux_sym_2730 := by omega
      show aux_sym_5721 F aux_sym_2730 (aux_sym_2730 + (i : ℕ)) ω = F.X.X (aux_sym_2730 + (i : ℕ)) ω
      simp [aux_sym_5721, hi]
  obtain ⟨h_step_18853, h_step_12450⟩ := aux_iff_lem_1763.mp aux_sym_5944
  have hidx : ∀ α, idx α ≤ F.S.r := by
    intro α; rcases α with i | i
    · have := i.isLt; show (i : ℕ) ≤ F.S.r; omega
    · have := i.isLt; show aux_sym_2730 + (i : ℕ) ≤ F.S.r; omega
  have aux_sym_2202 : ∀ α, AuxNs3846 (g (idx α)) ∧ aux_sym_34 (Z α) (g (idx α)) := by
    intro α
    have ht : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e (idx α)) :=
      ⟨le_trans F.fld_1701 F.aux_sym_2600, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, aux_lem_20776 F (idx α)⟩
    have ha : aux_sym_10207.aux_sym_7570 E.w E.sc F.m' (F.S.N (idx α)) := F.adm _ (by have := hidx α; omega)
    exact ⟨E.ℛ.aux_sym_3123 (Z α) ht ha (h_step_18853 α), E.ℛ.fix (Z α) ht ha (h_step_18853 α)⟩
  have : E.w.W.IsDense := E.w.toExt.aux_lem_6289
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 h_step_12450 aux_sym_2202
  have hu : ∀ n, u n ∈ K := by
    intro n
    by_cases hn : (n : ℕ) < aux_sym_2730
    · exact hmem (.inl ⟨n, hn⟩)
    · obtain ⟨j, hj⟩ : ∃ j, (n : ℕ) = aux_sym_2730 + j := ⟨n - aux_sym_2730, by omega⟩
      have hj' : j < F.S.r + 1 - aux_sym_2730 := by have := n.isLt; omega
      have := hmem (.inr ⟨j, hj'⟩)
      simp only [u, hj]
      exact this
  have hF : ∀ t : Finset (Fin (F.S.r + 1)), aux_sym_7945.AuxNs3828 t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hcomp : ∀ {ι : Type} [DecidableEq ι] (e : ι → Fin (F.S.r + 1)) (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → aux_sym_4518 s (fun i => u (e i)) = aux_sym_4518 (s.image e) u := by
    intro ι _ e s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro he
      have hF' : aux_sym_7945.AuxNs3828 (insert a s) (fun i => u (e i)) := ⟨K, hK, fun i _ => hu _⟩
      have aux_sym_7719 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
      have h_step_15935 : e a ∉ s.image e := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j hj h_step_6138
        exact ha ((he j (by simp [hj]) a (by simp) h_step_6138) ▸ hj)
      rw [hF'.aux_lem_218 ha, Finset.image_insert, (hF _).aux_lem_218 h_step_15935, ih aux_sym_7719]
  have hL : aux_sym_4646 F aux_sym_2730 = aux_sym_4518 Finset.univ fun j : Fin F.S.r => u j.castSucc := rfl
  have hcs : ∀ i ∈ (Finset.univ : Finset (Fin F.S.r)), ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      Fin.castSucc i = Fin.castSucc j → i = j := fun i _ j _ h => Fin.castSucc_injective _ h
  have h_step_24187 : (Finset.univ : Finset (Fin F.S.r)).image Fin.castSucc = Finset.univ.erase (Fin.last F.S.r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
    · intro h; exact ⟨n.castPred h, Fin.castSucc_castPred n h⟩
  have hlast : u (Fin.last F.S.r) = 0 := by
    show E.ℛ.aux_sym_3555 (F.e F.S.r) (F.S.N F.S.r) (aux_sym_5721 F aux_sym_2730 F.S.r) = 0
    rw [aux_eq_zero_lem_27 F (by omega)]
    exact E.ℛ.zero _ _
  have h_step_31071 : aux_sym_4518 Finset.univ u = aux_sym_4518 (Finset.univ.erase (Fin.last F.S.r)) u := by
    rw [(hF _).erase (Finset.mem_univ (Fin.last F.S.r)), hlast, aux_sym_3680]
  let h_step_49618 : Option (Spec k F.S.r ⊕ Unit) → Fin (F.S.r + 1) := fun α =>
    ⟨aux_sym_233 k F.S.r α, by have := aux_le_lem_6615 F hk α; omega⟩
  have h_step_20859 : ∀ a ∈ (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))), ∀ b ∈ Finset.univ,
      h_step_49618 a = h_step_49618 b → a = b := by
    intro a _ b _ hab
    have h : aux_sym_233 k F.S.r a = aux_sym_233 k F.S.r b := congrArg Fin.val hab
    rcases a with _ | ((i | i) | ⟨⟩) <;> rcases b with _ | ((j | j) | ⟨⟩) <;> simp only [aux_sym_233] at h <;>
      (try have := i.isLt) <;> (try have := j.isLt) <;>
      first | rfl | omega | (congr 2; congr 1; exact Fin.ext (by omega))
  have h_step_22175 : (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))).image h_step_49618 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hn := n.isLt
    rcases lt_trichotomy (n : ℕ) k with h | h | h
    · exact ⟨some (.inl (.inl ⟨n, h⟩)), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext (by simp [h_step_49618, aux_sym_233, h])⟩
    · by_cases h1 : (n : ℕ) = k + 1
      · exact ⟨some (.inr ()), Fin.ext (by simp [h_step_49618, aux_sym_233, h1])⟩
      · exact ⟨some (.inl (.inr ⟨n - k - 2, by omega⟩)), Fin.ext (by simp [h_step_49618, aux_sym_233]; omega)⟩
  show aux_sym_4646 F aux_sym_2730 = aux_sym_4518 Finset.univ fun α => u (h_step_49618 α)
  rw [hcomp h_step_49618 Finset.univ h_step_20859, h_step_22175, hL, hcomp Fin.castSucc Finset.univ hcs, h_step_24187, ← h_step_31071]

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879

end
