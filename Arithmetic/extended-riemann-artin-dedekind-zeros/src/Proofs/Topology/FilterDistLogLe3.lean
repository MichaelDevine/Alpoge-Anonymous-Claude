module

public import Proofs.Topology.EventuallyFilterLog3
public import Proofs.Topology.EventuallyFilterExp5
public import Proofs.Topology.FilterExpLogLe5
public import Proofs.Euclidean.EuclideanFilterDist3
import Proofs.Finset.LogFinsetSum6

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs389
open AuxNs385 AuxNs1051

private theorem log_card_le_lem_8 {P : Type} (F : AuxStruct18 P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : aux_sym_340 κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (aux_sym_2072 (aux_sym_51 κ Q) y) := by
  have h := F.aux_sym_81 (AuxNs2818.sub'
    (S := aux_decl_662 (fun (e : Fin 2 × Fin κ) (b : Bool) => ((e.1, !b, e.2) : aux_sym_340 κ)) fun _ => Q)
    (T := aux_sym_51 κ Q) (fun v z => z (v.1, v.2.2))
    fun x => by simp [aux_decl_662, aux_sym_51, Prod.forall]).aux_sym_81 y
  rw [F.aux_decl_662] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

theorem aux_lem_15717 (h : ¬ AuxNs665) : ¬ HasMonotoneFlatCostWith auxDef_9127 := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, aux_sym_8282⟩ := dist_sum_le_lem_14 κ
  have aux_sym_8036 : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he => by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, aux_sym_8036⟩⟩
  set G := F.toAuxStruct18.aux_sym_254 pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by simp [G, F.aux_sym_8423]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, h_step_35628, aux_sym_5952, hS, hL⟩, hu, hcu⟩ :=
    ((aux_lem_31066 h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, h_step_6656, hH⟩ := log_sum_le_lem_20 h_step_35628 L hS
  have hT := AuxNs3171.of_log_lem_21 (β := β) hinj (by omega) aux_sym_8282 hu h_step_35628 aux_sym_5952 h_step_6656 hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using aux_sym_8036⟩
  have key := AuxStruct18.AuxNs462.le' (hF.aux_sym_254 pos) (aux_sym_8192.aux_sym_9569 β) (aux_sym_9249 (aux_ne_zero_lem_617 hE) β)
    hT id
  rw [AuxStruct18.push', AuxStruct18.pow] at key
  have lo := log_card_le_lem_8 G (Q := Fin (2 ^ u)) hm (l := κ) fun i j => by rw [hd, hlen]
  have hi := G.aux_le_lem_27 (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he =>
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have h_step_27920 : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [h_step_27920] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

theorem aux_lem_22921 (h : ¬ AuxNs665) : ¬ HasStrictFourCycleDiagonalCost auxDef_9127 := fun hn => aux_lem_15717 h hn.aux_sym_3472

theorem aux_lem_3636 (h : ¬ AuxNs665) : auxDef_7339 := aux_lem_31118 (aux_lem_22921 h)

theorem aux_lem_25711 (h : ¬ AuxNs665) : submoduleDef_26 := aux_lem_21716 (aux_lem_22921 h)

end AuxNs389

end aux_sym_4249
