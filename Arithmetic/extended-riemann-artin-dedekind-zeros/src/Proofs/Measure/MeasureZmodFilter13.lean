module
public import Proofs.Measure.MeasureZmodFilter22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.MeasureZmodNs13

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {κ m k N aux_sym_10933 : ℕ}

def aux_decl_454 (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) (h_step_31778 : Finset (AuxStruct196 κ k → ℤ)) (aux_sym_10933 : ℕ) (x : aux_sym_8954 𝓔 N)
    (γ : aux_sym_8954 h_step_31778 aux_sym_10933) : AuxStruct196 κ m → ℤ :=
  fun α => (((x.2 α).val : ℤ) + auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α) / (N : ℤ)

private theorem aux_eq_lem_16524 [NeZero N] (r : ZMod N) (E : ℤ) :
    (((r + (E : ZMod N)).val : ℕ) : ℤ) = ((r.val : ℤ) + E) % (N : ℤ) := by
  have h : r + (E : ZMod N) = (((r.val : ℤ) + E : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast]

private theorem card_lem_12 [NeZero N] (E : ℤ) :
    (((Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0).card : ℕ) : ℤ) ≤ |E| := by
  classical
  set S := Finset.univ.filter fun r : ZMod N => ((r.val : ℤ) + E) / (N : ℤ) ≠ 0 with hS
  have hsub : S.image (fun r : ZMod N => (r.val : ℤ)) ⊆
      Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E) := by
    intro z hz
    simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have aux_sym_6589 : ((r.val : ℕ) : ℤ) < N := by exact_mod_cast r.val_lt
    have aux_sym_10642 : (0 : ℤ) ≤ ((r.val : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [Finset.mem_union, Finset.mem_Ico]
    by_contra hc
    apply hr
    apply Int.ediv_eq_zero_of_lt <;> omega
  have hinj : Function.Injective (fun r : ZMod N => (r.val : ℤ)) := by
    intro a b h
    have h' : ((a.val : ℕ) : ℤ) = b.val := h
    exact ZMod.val_injective N (by exact_mod_cast h')
  have h1 : S.card ≤ E.toNat + (-E).toNat := by
    rw [← Finset.card_image_of_injective S hinj]
    calc _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ) ∪ Finset.Ico 0 (-E)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico ((N : ℤ) - E) (N : ℤ)).card + (Finset.Ico 0 (-E)).card := Finset.card_union_le _ _
      _ = E.toNat + (-E).toNat := by rw [Int.card_Ico, Int.card_Ico]; congr 2 <;> ring
  rw [Int.toNat_add_toNat_neg_eq_natAbs] at h1
  calc ((S.card : ℕ) : ℤ) ≤ ((E.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    _ = |E| := Int.natCast_natAbs E

private theorem sum_eq_lem_594 [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (α : AuxStruct196 κ m) (g : ZMod N → ℕ) :
    (∑ x : aux_sym_8954 𝓔 N, g (x.2 α)) * N = Fintype.card (aux_sym_8954 𝓔 N) * ∑ r, g r := by
  classical
  have hsplit : ∀ h : ZMod N → ℕ, ∑ f : AuxStruct196 κ m → ZMod N, h (f α) =
      Fintype.card ({j // j ≠ α} → ZMod N) * ∑ r, h r := by
    intro h
    rw [← (Equiv.piSplitAt α (fun _ => ZMod N)).symm.sum_comp]
    simp only [Equiv.piSplitAt_symm_apply]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
  have hcard : Fintype.card (AuxStruct196 κ m → ZMod N) = N * Fintype.card ({j // j ≠ α} → ZMod N) := by
    rw [Fintype.card_congr (Equiv.piSplitAt α (fun _ => ZMod N)), Fintype.card_prod, ZMod.card]
  rw [Fintype.sum_prod_type]
  simp only [hsplit, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, hcard,
    Fintype.card_coe]
  ring

theorem of_finset_lem_282 [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (h_step_31778 : Finset (AuxStruct196 κ k → ℤ)) (x : aux_sym_8954 𝓔 N)
    (γ : aux_sym_8954 h_step_31778 aux_sym_10933) :
    finsetDef_400 𝓔 N (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 x γ) =
      finsetDef_400 𝓔 N x + auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) - (N : ℤ) • aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 x γ := by
  funext α
  have h := aux_eq_lem_16524 (x.2 α) (auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α)
  simp only [finsetDef_400, zmodFinsetDef_29, aux_decl_454, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Int.emod_def]
  ring

theorem aux_mem_lem_1764 [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {h_step_31778 : Finset (AuxStruct196 κ k → ℤ)} {B : ℝ}
    (hB : ∀ γ α, |(finsetDef_400 h_step_31778 aux_sym_10933 γ α : ℝ)| ≤ B) (hBN : B < N) (x : aux_sym_8954 𝓔 N) (γ : aux_sym_8954 h_step_31778 aux_sym_10933) :
    aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 x γ ∈ Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ) := by
  rw [Fintype.mem_piFinset]
  intro α
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hE : |auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α| < (N : ℤ) := by
    unfold auxDef_4143
    split_ifs with h
    · have h2 : |(finsetDef_400 h_step_31778 aux_sym_10933 γ (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) : ℝ)| < N :=
        lt_of_le_of_lt (hB γ _) hBN
      exact_mod_cast h2
    · simpa using hN
  have aux_sym_6589 : (((x.2 α).val : ℕ) : ℤ) < N := by exact_mod_cast (x.2 α).val_lt
  have aux_sym_10642 : (0 : ℤ) ≤ (((x.2 α).val : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [abs_lt] at hE
  show (((x.2 α).val : ℤ) + auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α) / (N : ℤ) ∈ ({-1, 0, 1} : Finset ℤ)
  generalize ((x.2 α).val : ℤ) = v at *
  generalize auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α = E at *
  have aux_sym_3024 := Int.mul_ediv_add_emod (v + E) N
  have hr0 := Int.emod_nonneg (v + E) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v + E) hN
  generalize (v + E) / (N : ℤ) = q at *
  generalize (v + E) % (N : ℤ) = s at *
  have aux_sym_1386 : q ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have aux_sym_5010 : -1 ≤ q := by
    by_contra hc
    push Not at hc
    nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem finset_card_ne_zero_lem_3 [NeZero N] [NeZero aux_sym_10933] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {h_step_31778 : Finset (AuxStruct196 κ k → ℤ)} {B : ℝ}
    (hB : ∀ γ α, |(finsetDef_400 h_step_31778 aux_sym_10933 γ α : ℝ)| ≤ B) (hB₀ : 0 ≤ B) (hBN : B ≤ N) :
    ((Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 => aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 p.1 p.2 ≠ 0).card : ℝ) ≤
      (κ * (m + 1) * B / N) * (Fintype.card (aux_sym_8954 𝓔 N) * Fintype.card (aux_sym_8954 h_step_31778 aux_sym_10933)) := by
  classical
  set R := Fintype.card (aux_sym_8954 𝓔 N) with hR
  set aux_sym_9784 := Fintype.card (aux_sym_8954 h_step_31778 aux_sym_10933) with h_step_52766
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hγ : ∀ (α : AuxStruct196 κ m) (γ : aux_sym_8954 h_step_31778 aux_sym_10933),
      (((∑ x : aux_sym_8954 𝓔 N, if aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 x γ α ≠ 0 then 1 else 0 : ℕ)) : ℝ) ≤ B / N * R := by
    intro α γ
    have hs := sum_eq_lem_594 (N := N) 𝓔 α
      (fun r : ZMod N => if ((r.val : ℤ) + auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α) / (N : ℤ) ≠ 0 then 1 else 0)
    have hb := card_lem_12 (N := N) (auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α)
    set c := (Finset.univ.filter fun r : ZMod N =>
      ((r.val : ℤ) + auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α) / (N : ℤ) ≠ 0).card with hc
    have hE : |(auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α : ℝ)| ≤ B := by
      unfold auxDef_4143
      split_ifs with h
      · exact hB γ _
      · simpa using hB₀
    have hb' : (c : ℝ) ≤ B := by
      have : ((c : ℤ) : ℝ) ≤ ((|auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α| : ℤ) : ℝ) := by exact_mod_cast hb
      push_cast at this
      linarith
    have aux_sym_4074 : (∑ x : aux_sym_8954 𝓔 N, if aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 x γ α ≠ 0 then 1 else 0 : ℕ) * N = R * c := by
      rw [hc, Finset.card_filter]
      exact hs
    have hs' : (((∑ x : aux_sym_8954 𝓔 N, if aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 x γ α ≠ 0 then 1 else 0 : ℕ)) : ℝ) * N =
        R * c := by exact_mod_cast aux_sym_4074
    rw [div_mul_eq_mul_div, le_div_iff₀ hN, hs']
    nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hα : ∀ α : AuxStruct196 κ m, ((Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 =>
      aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 p.1 p.2 α ≠ 0).card : ℝ) ≤ B / N * (R * aux_sym_9784) := by
    intro α
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm, Nat.cast_sum]
    calc _ ≤ ∑ γ : aux_sym_8954 h_step_31778 aux_sym_10933, B / N * R := Finset.sum_le_sum fun γ _ => hγ α γ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsub : (Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 => aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 p.1 p.2 ≠ 0) ⊆
      Finset.univ.biUnion fun α : AuxStruct196 κ m =>
        Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 => aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 p.1 p.2 α ≠ 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
    by_contra hc
    push Not at hc
    exact hp (funext hc)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ ((∑ α : AuxStruct196 κ m, (Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 =>
        aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 p.1 p.2 α ≠ 0).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ α : AuxStruct196 κ m, B / N * (R * aux_sym_9784) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun α _ => hα α
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      push_cast
      ring

end aux_sym_10207.AuxNs77.MeasureZmodNs13
