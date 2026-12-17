module

public import Proofs.Topology.EventuallyFilterLog
public import Proofs.Topology.TendstoEventuallyFilter
public import Proofs.Submodule.SubmoduleFilterExpIff
public import Proofs.Euclidean.EuclideanFilterDist
import Proofs.Finset.LogFinsetCard12

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs389
open AuxNs385 AuxNs1051

private theorem log_card_le_lem_8 {P : Type} (F : AuxStruct18 P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : aux_sym_340 κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (aux_sym_2072 (aux_sym_51 κ Q) y) := by
  have h : AuxNs2818 (aux_decl_662 (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : aux_sym_340 κ)) fun _ => Q) (aux_sym_51 κ Q) :=
    AuxNs2818.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [aux_decl_662, aux_sym_51]
  refine le_trans (le_of_eq ?_) (F.aux_sym_81 h.aux_sym_81 y)
  simp [F.aux_decl_662, hy]

theorem aux_lem_15717 (h : ¬ AuxNs665) : ¬ HasMonotoneFlatCostWith auxDef_9127 := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, aux_sym_8282⟩ := dist_sum_le_lem_14 κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toAuxStruct18.aux_sym_254 pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, h_step_35628, aux_sym_5952, h_step_54498, hL⟩, hu, huc⟩ := ((aux_lem_31066 h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, h_step_6656, hH⟩ := log_sum_le_lem_20 h_step_35628 L h_step_54498
  have aux_sym_1247 := Real.log_two_gt_d9
  have h_step_32988 := Real.log_two_lt_d9
  have hle := AuxNs3171.of_log_lem_21 (β := β) hpos (by omega) aux_sym_8282 hu h_step_35628 aux_sym_5952 h_step_6656 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have aux_sym_1515 := AuxStruct18.AuxNs462.le' (F := G) (AuxStruct18.AuxNs462.aux_sym_254 hF pos) (aux_sym_8192.aux_sym_9569 β)
    (aux_sym_9249 (aux_ne_zero_lem_617 ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := log_card_le_lem_8 G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.aux_le_lem_27 (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at aux_sym_1515
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at aux_sym_1515
  nlinarith

theorem aux_lem_22921 (h : ¬ AuxNs665) : ¬ HasStrictFourCycleDiagonalCost auxDef_9127 := fun h' => aux_lem_15717 h h'.aux_sym_3472

theorem aux_lem_3636 (h : ¬ AuxNs665) : auxDef_7339 := aux_lem_31118 (aux_lem_22921 h)

theorem aux_lem_25711 (h : ¬ AuxNs665) : submoduleDef_26 := aux_lem_21716 (aux_lem_22921 h)

end AuxNs389

end aux_sym_4249
