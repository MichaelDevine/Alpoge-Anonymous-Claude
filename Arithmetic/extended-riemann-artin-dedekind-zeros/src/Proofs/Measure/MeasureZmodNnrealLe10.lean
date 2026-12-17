module
public import Proofs.Measure.MeasureZmodNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ) {N Q : σ → ℕ}

private theorem finset_card_le_lem_8 (n : ℕ) (c : ℤ) :
    ((Finset.range n).filter (fun k : ℕ => (k : ℤ) + c < 0 ∨ (n : ℤ) ≤ k + c)).card ≤ c.natAbs := by
  rcases le_or_gt 0 c with hc | hc
  · have hca : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
    calc _ ≤ (Finset.Ico (n - c.natAbs) n).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_Ico]
          omega
      _ ≤ c.natAbs := by simp; omega
  · have hca : (c.natAbs : ℤ) = -c := by rw [Int.ofNat_natAbs_of_nonpos hc.le]
    calc _ ≤ (Finset.range c.natAbs).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_range]
          omega
      _ = c.natAbs := Finset.card_range _

private theorem zmod_finset_eq_lem_10 (n : ℕ) [NeZero n] (f : ℕ → ℕ) :
    ∑ a : ZMod n, f a.val = ∑ k ∈ Finset.range n, f k := by
  obtain _ | k := n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range (fun i => f i) (k + 1)

private theorem card_lem_12 (n m : ℕ) [NeZero n] [NeZero m] (u : ℤ) :
    (Finset.univ.filter (fun p : ZMod n × ZMod m =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (n : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ)))).card ≤
      m * (u.natAbs * m) := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc _ ≤ ∑ _b : ZMod m, u.natAbs * m := by
        apply Finset.sum_le_sum
        intro b _
        have h1 := zmod_finset_eq_lem_10 n (fun k => if ((k : ℤ) + u * (b.val : ℤ) < 0 ∨
          (n : ℤ) ≤ (k : ℤ) + u * (b.val : ℤ)) then 1 else 0)
        rw [h1, ← Finset.card_filter]
        refine (finset_card_le_lem_8 n _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (ZMod.val_lt b).le
    _ = m * (u.natAbs * m) := by simp [ZMod.card]


theorem aux_le_lem_7149 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] (u : ℤ) {Z : aux_sym_1797 → Box N} (aux_sym_5944 : AuxNs2909 Z)
    {aux_sym_8064 : ℝ} (aux_sym_5952 : 0 < aux_sym_8064) (aux_sym_3898 : auxDef_2464 e N (|u| * aux_sym_8064) 1) (π : Pl) :
    aux_sym_297 (fun o => auxDef_12370 e u (Z o) π = true) ≤ 1 / aux_sym_8064 := by
  classical
  have hab : e.up π ≠ e.lo π := by
    intro h
    have := e.injective h
    simp at this
  let f : Box N →+ ZMod (N (e.up π)) × ZMod (N (e.lo π)) :=
    { toFun := fun z => (z (e.up π), z (e.lo π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨Pi.single (e.up π) x + Pi.single (e.lo π) y, ?_⟩
    simp [f, hab, hab.symm]
  have hU : AuxNs2909 (fun o => f (Z o)) := aux_sym_5944.comp (aux_lem_30302 f hf)
  have hpr : aux_sym_297 (fun o => auxDef_12370 e u (Z o) π = true) = aux_sym_297 (fun o => (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))) (f (Z o))) :=
    aux_sym_1069.aux_eq_lem_4678 fun o => by simp [auxDef_12370, f]
  rw [hpr]
  refine (le_of_eq (aux_sym_1069.aux_eq_lem_2616 hU (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))))).trans ?_
  rw [aux_sym_10343.aux_sym_297]
  have hcard := card_lem_12 (N (e.up π)) (N (e.lo π)) u
  have hn : (0 : ℝ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hg := aux_sym_3898 π
  have hu : ((|u| : ℤ) : ℝ) = (u.natAbs : ℝ) := (Nat.cast_natAbs u).symm
  rw [hu, mul_one] at hg
  rw [Fintype.card_prod, ZMod.card, ZMod.card, div_le_div_iff₀ (by rw [Nat.cast_mul]; exact mul_pos hn hm) aux_sym_5952]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Finset.filter_congr_decidable]
  push_cast at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_right hc aux_sym_5952.le, mul_le_mul_of_nonneg_left hg hm.le]

end aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460
