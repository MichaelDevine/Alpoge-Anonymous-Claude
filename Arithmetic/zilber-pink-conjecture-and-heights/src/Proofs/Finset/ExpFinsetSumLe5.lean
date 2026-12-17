module

public import Proofs.Finset.FinsetOptionSumEq4
import Proofs.Topology.FilterExpLogEq2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314 AuxNs4565
open Flat (aux_sym_9435)

theorem exp_sum_le_lem_16 {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G)
    (h : G ≤ g) (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) :
    ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg : 0 < g := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hγ (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) = ∑ i, Real.exp (γ i / g) * Real.exp (γ i * (1 / G - 1 / g)) :=
        sum_congr rfl fun i _ => by rw [← Real.exp_add]; ring_nf
    _ ≤ (∑ i, Real.exp (γ i / g)) * Real.exp (Γ * (1 / G - 1 / g)) := by
        rw [sum_mul]; gcongr with i; exact hγ i
    _ ≤ Real.exp (Γ / G) := by
        grw [hs]; rw [← Real.exp_add]; ring_nf; rfl

theorem exp_sum_le_of_finset_lem (F : Flat) (a : aux_sym_10314) {M ι : Type} [DecidableEq M] [Fintype ι]
    (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ aux_sym_9435 fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0)
    (he : Function.Injective e) :
    ∑ i, Real.exp ((a.auxDef_7188 fun x => if c v₀ (x v₀) = e i then a.T x else 0).aux_sym_9299 F / G) ≤
      Real.exp (a.aux_sym_9299 F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  have hg : 0 < F.g fun v : S => a.y v := by rw [aux_eq_lem_6618]; exact hG.trans_le h
  have key := AuxNs4565.exp_log_le_lem_106 (S := S) (m₀ := i₀) F.toAuxStruct18 a.y hT hg
    (fun v z => a.wt v z.1)
  have hp := (auxDef_11793 F.toAuxStruct18 a.y).aux_le_lem_2546 (T := a.T) (aux_ne_zero_lem_200 (m₀ := i₀) ⟨v₀, h₀⟩
      (T := fun i x => if c v₀ (x v₀) = e i then a.T x else 0) (hT i₀))
    (fun v z => if v ∈ S then c v z.1 = e z.2 else z.2 = i₀) (fun _ => Prod.fst) ?_ ?_ a.wt
  · have hs := (Real.log_le_iff_le_exp (sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)).1
      ((le_div_iff₀ hg).2 (by linarith [key.trans hp]))
    have := exp_sum_le_lem_16 hG (by rwa [aux_eq_lem_6618]) hs
    simp only [aux_sym_9299, auxDef_7188, add_div, Real.exp_add, ← sum_mul]
    gcongr; exact this
  · intro z hz
    rw [aux_eq_lem_12249 h₀]
    by_cases hx : a.T (fun v => (z v).1) = 0
    · simp [hx]
    have aux_sym_6589 (u) (hu : u ∈ S) : c u (z u).1 = e (z u).2 := by simpa [hu] using hz u
    rw [ite_eq_left ⟨fun u hu => he ((aux_sym_6589 u hu).symm.trans ((hc _ hx u hu v₀ h₀).trans (aux_sym_6589 v₀ h₀))),
      fun u hu => by simpa [hu] using hz u⟩]
    simp [aux_sym_6589 v₀ h₀]
  · intro z hz v
    rw [aux_eq_lem_12249 h₀] at hz
    split_ifs at hz with h_step_1484 aux_sym_10642 <;> try exact absurd rfl hz
    split_ifs with h_step_36671
    · rw [h_step_1484.1 v h_step_36671, ← aux_sym_10642]; exact hc _ hz v h_step_36671 v₀ h₀
    · exact h_step_1484.2 v h_step_36671

end aux_sym_4249.AuxNs65.AuxNs1794
