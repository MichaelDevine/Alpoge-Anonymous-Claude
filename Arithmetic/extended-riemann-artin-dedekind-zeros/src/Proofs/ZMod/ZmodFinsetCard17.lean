module

public import Proofs.ZMod.ZmodLt
public import Proofs.ZMod.ZmodLe
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544.ZmodFinsetNs4

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D]

abbrev aux_sym_8669 (S : AuxNs6424) (D : Type) : Type := aux_sym_8728 D S.aux_sym_2654 × ((j : Fin S.r) → aux_sym_8728 D (S.N (j + 1)))

def auxDef_11327 (p : aux_sym_8669 S D) (j : ℕ) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((p.1 c).val : ℤ)
  else if h : j ≤ S.r then ((p.2 ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def aux_sym_6973 (p : aux_sym_8669 S D) : (j : Fin S.r) → aux_sym_8728 D (S.aux_sym_11007 j) := fun j c =>
  ((auxDef_11327 p j c / S.P + auxDef_11327 p (j + 1) c : ℤ) : ZMod (S.aux_sym_11007 j))

theorem aux_eq_lem_7801 : S.N S.r = S.w * S.P ^ (S.r + S.a) := by
  simp only [AuxNs6424.N, AuxNs6424.Ω, Nat.sub_self, zero_mul, add_zero]
  ring

def aux_decl_963 (p : aux_sym_8669 S D) : D → Fin (S.P ^ (S.r + S.a)) := fun c =>
  ⟨(p.2 ⟨S.r - 1, by have := S.fld_2639; omega⟩ c).val / S.w, by
    refine (Nat.div_lt_iff_lt_mul S.aux_sym_717).2 ?_
    have h1 : (p.2 ⟨S.r - 1, by have := S.fld_2639; omega⟩ c).val < S.N (S.r - 1 + 1) := ZMod.val_lt _
    have h2 : S.r - 1 + 1 = S.r := by have := S.fld_2639; omega
    have h3 : S.N (S.r - 1 + 1) = S.w * S.P ^ (S.r + S.a) := by rw [h2, aux_eq_lem_7801]
    rw [mul_comm]
    exact h1.trans_eq h3⟩

def aux_decl_427 (S : AuxNs6424) (D : Type) [Fintype D] [DecidableEq D] (p : aux_sym_8669 S D) :
    ((j : Fin S.r) → aux_sym_8728 D (S.aux_sym_11007 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  (aux_sym_6973 p, Fintype.equivFin _ (aux_decl_963 p))

theorem aux_injective_lem_144 : Function.Injective (aux_decl_427 S D) := by
  intro p p' h
  simp only [aux_decl_427, Prod.mk.injEq] at h
  obtain ⟨hH, hT⟩ := h
  have hT' := (Fintype.equivFin _).injective hT
  have key : ∀ c, ∀ j ≤ S.r, auxDef_11327 p j c = auxDef_11327 p' j c := by
    intro c
    refine ZmodNs.aux_lem_7182 S (fun j => auxDef_11327 p j c) (fun j => auxDef_11327 p' j c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨((p.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [auxDef_11327]⟩
    · exact ⟨((p'.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [auxDef_11327]⟩
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [auxDef_11327, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [auxDef_11327, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p'.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j hj
      exact congrFun (congrFun hH ⟨j, hj⟩) c
    · have hr0 : S.r ≠ 0 := by have := S.fld_2639; omega
      have hq := congrArg Fin.val (congrFun hT' c)
      simp only [aux_decl_963] at hq
      simp only [auxDef_11327, hr0, le_refl, dif_neg, dif_pos, not_false_eq_true]
      rw [← Int.natCast_div, ← Int.natCast_div, hq]
  refine Prod.ext (funext fun c => ?_) (funext fun i => funext fun c => ?_)
  · have h0 := key c 0 (Nat.zero_le _)
    simp only [auxDef_11327, dif_pos] at h0
    have h_step_54887 : (S.Ω : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.Ω
    exact ZMod.val_injective _ (by exact_mod_cast mul_left_cancel₀ h_step_54887 h0)
  · have h1 := key c (i + 1) (by omega)
    have aux_sym_8999 : (i : ℕ) + 1 ≠ 0 := by omega
    have hir : (i : ℕ) + 1 ≤ S.r := by omega
    simp only [auxDef_11327, aux_sym_8999, hir, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

theorem aux_lem_335 : Fintype.card (aux_sym_8669 S D) =
    Fintype.card (((j : Fin S.r) → aux_sym_8728 D (S.aux_sym_11007 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a))))) := by
  have hN : ∀ j, S.N j = S.P * S.aux_sym_11007 j := AuxNs362.aux_eq_lem_5057 S
  have h0 : ∏ j : Fin S.r, S.N j = S.P ^ S.r * ∏ j : Fin S.r, S.aux_sym_11007 j := by
    simp only [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∏ j : Fin S.r, S.N j) * S.N S.r = S.N 0 * ∏ j : Fin S.r, S.N (j + 1) := by
    have a := Fin.prod_univ_castSucc (fun j : Fin (S.r + 1) => S.N j)
    have b := Fin.prod_univ_succ (fun j : Fin (S.r + 1) => S.N j)
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at a b
    rw [← a, b]
  rw [AuxNs362.aux_sym_4848, aux_eq_lem_7801, h0] at h1
  have hpos : 0 < S.P ^ S.r * S.w := Nat.mul_pos (pow_pos (AuxNs362.aux_lem_3482 S) _) S.aux_sym_717
  have hbase : S.aux_sym_2654 * ∏ j : Fin S.r, S.N (j + 1) = (∏ j : Fin S.r, S.aux_sym_11007 j) * S.P ^ (S.r + S.a) := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc S.P ^ S.r * S.w * (S.aux_sym_2654 * ∏ j : Fin S.r, S.N (j + 1))
        = S.Ω * S.aux_sym_2654 * ∏ j : Fin S.r, S.N (j + 1) := by simp only [AuxNs6424.Ω]; ring
      _ = S.P ^ S.r * (∏ j : Fin S.r, S.aux_sym_11007 j) * (S.w * S.P ^ (S.r + S.a)) := h1.symm
      _ = S.P ^ S.r * S.w * ((∏ j : Fin S.r, S.aux_sym_11007 j) * S.P ^ (S.r + S.a)) := by ring
  simp only [aux_sym_8669, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, ← pow_mul, pow_mul, ← mul_pow, hbase]

def cardDef_27 (S : AuxNs6424) (D : Type) [Fintype D] [DecidableEq D] :
    aux_sym_8669 S D ≃ ((j : Fin S.r) → aux_sym_8728 D (S.aux_sym_11007 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  Equiv.ofBijective (aux_decl_427 S D) ((Fintype.bijective_iff_injective_and_card _).2 ⟨aux_injective_lem_144, aux_lem_335⟩)

variable (L : AuxNs4832 S D)

theorem aux_lem_1737 : AuxNs2909 fun ω => (L.V ω, L.A ω) := by
  have h1 := aux_sym_10511 (E := fun ω => L.aux_sym_1535 ω) (E' := fun ω => (L.V ω, L.A ω, L.U ω)) L.aux_sym_4795
  have h2 := aux_lem_17925 h1 (Equiv.prodAssoc _ _ _).symm
  exact aux_sym_9113 (E := fun ω => (L.V ω, L.A ω)) (E' := fun ω => L.U ω) h2

theorem aux_lem_27201 (ω : aux_sym_1797) : cardDef_27 S D (L.V ω, L.A ω) =
    ((fun j : Fin S.r => L.H j ω), Fintype.equivFin _ (aux_decl_963 (L.V ω, L.A ω))) :=
  rfl

theorem aux_lem_28870 : AuxNs2909 fun ω (j : Fin S.r) => L.H j ω := by
  have h := aux_lem_17925 (aux_lem_1737 L) (cardDef_27 S D)
  simp only [aux_lem_27201] at h
  exact aux_sym_9113 h

theorem aux_exists_lem_426 : ∃ (m : ℕ) (C : aux_sym_1797 → Fin m),
    AuxNs2909 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ auxDef_10189 C (fun ω => (L.V ω, L.A ω)) ∧
      auxDef_10189 (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) := by
  have h := aux_lem_17925 (aux_lem_1737 L) (cardDef_27 S D)
  simp only [aux_lem_27201] at h
  refine ⟨_, fun ω => Fintype.equivFin _ (aux_decl_963 (L.V ω, L.A ω)), h,
    aux_lem_24822 (fun ω => (L.V ω, L.A ω)) (fun p => Fintype.equivFin _ (aux_decl_963 p)), ?_⟩
  intro ω ω' e
  refine (cardDef_27 S D).injective ?_
  rw [aux_lem_27201, aux_lem_27201]
  exact e

end aux_sym_10207.aux_sym_141.AuxNs5544.ZmodFinsetNs4
