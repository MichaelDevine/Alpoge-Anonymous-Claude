module

public import Proofs.Integration.IntegralFilterLog2
import Proofs.Measure.MeasureEventuallyFilterEq6
import Proofs.Finset.FinsetIff3
import Proofs.Finset.ExpLogFinsetLe18

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {I I' J : Finset auxDef_9505} {j : ℕ}

def aux_sym_8238.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : aux_sym_8238 J j) : aux_sym_8238 I j × aux_sym_8238 I' j :=
  (ω.aux_sym_81 h, ω.aux_sym_81 h')

theorem aux_sym_8238.aux_injective_lem_327 (h : I ⊆ J) (h' : I' ⊆ J) (aux_sym_5952 : J ⊆ I ∪ I') :
    Function.Injective (aux_sym_8238.split h h' : aux_sym_8238 J j → _) := by
  intro ω ω' e
  simp only [aux_sym_8238.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (aux_sym_5952 n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem aux_sym_8238.aux_iff_lem_904 {Y : aux_sym_384 auxDef_9505} {ω ω' : aux_sym_8238 I j} :
    ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y ↔ ∀ i, Y (aux_sym_383 I (ω.1 i)) (aux_sym_383 I (ω'.1 i)) := by
  simp only [funext_iff, aux_sym_8238.aux_sym_5829, aux_sym_205, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

theorem aux_sym_8238.aux_iff_lem_1097 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I')
    (ω ω' : aux_sym_8238 J j) :
    ω.aux_sym_5829 (Y ⊓ Y') = ω'.aux_sym_5829 (Y ⊓ Y') ↔
      (ω.aux_sym_81 h).aux_sym_5829 Y = (ω'.aux_sym_81 h).aux_sym_5829 Y ∧ (ω.aux_sym_81 h').aux_sym_5829 Y' = (ω'.aux_sym_81 h').aux_sym_5829 Y' := by
  rw [← aux_sym_8238.aux_iff_lem_678 h hY, ← aux_sym_8238.aux_iff_lem_678 h' hY']
  simp only [aux_sym_8238.aux_iff_lem_904, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem aux_le_lem_6571 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I)
    (hY' : Y'.aux_sym_7508 I') :
    #(univ.image (aux_sym_8238.aux_sym_5829 (Y ⊓ Y') : aux_sym_8238 J j → AuxNs1832 J j)) ≤
      #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j)) *
        #(univ.image (aux_sym_8238.aux_sym_5829 Y' : aux_sym_8238 I' j → AuxNs1832 I' j)) := by
  let P := fun ω : aux_sym_8238 J j => ((ω.aux_sym_81 h).aux_sym_5829 Y, (ω.aux_sym_81 h').aux_sym_5829 Y')
  have hP : Function.FactorsThrough (aux_sym_8238.aux_sym_5829 (Y ⊓ Y')) P :=
    fun ⦃_ _⦄ e => (aux_sym_8238.aux_iff_lem_1097 h h' hY hY' _ _).2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend P (aux_sym_8238.aux_sym_5829 (Y ⊓ Y')) fun _ _ => ∅) ?_
  intro x hx
  obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩

private theorem aux_lt_lem_823 (hj : #I ≤ j) (Y : aux_sym_384 auxDef_9505) :
    (0 : ℝ) < #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j)) := by
  obtain ⟨ω⟩ := aux_sym_8238.aux_nonempty_lem hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

theorem le_of_finset_lem_114 (I I' : Finset auxDef_9505) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : aux_sym_384 auxDef_9505, Y.aux_sym_7508 I → Y'.aux_sym_7508 I' →
      aux_sym_9555 (Y ⊓ Y') (I ∪ I') j ≤ aux_sym_9555 Y I j + aux_sym_9555 Y' I' j ∧
      aux_sym_9555 Y I j + aux_sym_9555 Y' I' j ≤ aux_sym_9555 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := le_of_finset_lem_125 I
  obtain ⟨C₂, h₂⟩ := le_of_finset_lem_125 I'
  obtain ⟨C₃, h₃⟩ := le_of_finset_lem_125 (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j aux_sym_5952 Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans aux_sym_5952
  have hI' := (card_le_card subset_union_right).trans aux_sym_5952
  refine ⟨?_, ?_⟩
  · have := aux_le_lem_6571 (j := j) subset_union_left subset_union_right hY hY'
    unfold aux_sym_9555
    rw [← Real.log_mul (aux_lt_lem_823 hI Y).ne' (aux_lt_lem_823 hI' Y').ne']
    exact Real.log_le_log (aux_lt_lem_823 aux_sym_5952 _) (by exact_mod_cast this)
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j aux_sym_5952)
    rw [aux_eq_lem_1216 hd hY hY', mul_add] at a₃
    linarith

private theorem aux_eq_lem_5756 : aux_sym_9555 (aux_sym_3124 I) I j = aux_sym_2064 I j := by
  have inj : Function.Injective (aux_sym_8238.aux_sym_5829 (aux_sym_3124 I) : aux_sym_8238 I j → AuxNs1832 I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => aux_sym_383 I (ω.1 i) n) = fun n : I => aux_sym_383 I (ω'.1 i) n :=
      aux_sym_8238.aux_iff_lem_904.1 e i
    simpa [aux_sym_383] using congrFun e' n
  rw [aux_sym_9555, aux_sym_2064, card_image_of_injective _ inj, card_univ]

private theorem aux_le_lem_2279 (hj : #I ≤ j) (Y : aux_sym_384 auxDef_9505) : aux_sym_9555 Y I j ≤ aux_sym_2064 I j :=
  Real.log_le_log (aux_lt_lem_823 hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem card_lt_lem_21 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (aux_sym_8238 I j) := by
  have := aux_sym_8238.aux_nonempty_lem hj
  exact_mod_cast Fintype.card_pos

private theorem aux_le_lem_6425 : Fintype.card (aux_sym_8238 I j) ≤ Fintype.card (aux_decl_75 I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : aux_sym_8238 I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_le_lem_181 (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (aux_sym_8238 (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_114 I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have aux_sym_5952 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans aux_sym_5952
  have hI' := (card_le_card subset_union_right).trans aux_sym_5952
  have key := (hC j aux_sym_5952 (aux_sym_3124 I) (aux_sym_3124 I') le_rfl le_rfl).2
  rw [aux_eq_lem_5756, aux_eq_lem_5756] at key
  have hle := aux_le_lem_2279 aux_sym_5952 (aux_sym_3124 I ⊓ aux_sym_3124 I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have h_step_16956 : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := card_lt_lem_21 aux_sym_5952
  rw [← Real.log_le_log_iff (mul_pos (card_lt_lem_21 hI) (card_lt_lem_21 hI')) (by positivity),
    Real.log_mul (card_lt_lem_21 hI).ne' (card_lt_lem_21 hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold aux_sym_2064 at key hle
  linarith

open Classical in
theorem card_le_lem_280 (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (aux_sym_5952 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (aux_sym_8238 J j) ≤
        lo * (Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j)) ∧
      (hi : ℝ) * (Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (aux_sym_8238 J j) ∧
      ∀ (a : aux_sym_8238 I j) (a' : aux_sym_8238 I' j),
        #{c | ∃ ω : aux_sym_8238 J j, ((g c).1 • ω.aux_sym_81 h, (g c).2 • ω.aux_sym_81 h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm aux_sym_5952 (union_subset h h')
  obtain ⟨c, hc⟩ := card_le_lem_181 hd
  set D := Fintype.card (aux_decl_75 I) * Fintype.card (aux_decl_75 I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have h_step_54021 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans h_step_54021
  have hI' := (card_le_card subset_union_right).trans h_step_54021
  have hW := card_lt_lem_21 h_step_54021
  set N : ℝ := Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j)
  have hN : 0 < N := mul_pos (card_lt_lem_21 hI) (card_lt_lem_21 hI')
  set p : ℝ := Fintype.card (aux_sym_8238 (I ∪ I') j) / N
  have h_step_13302 : p * N = Fintype.card (aux_sym_8238 (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hp0 : 0 < p := div_pos hW hN
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have h_step_22190 : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (aux_le_lem_6425 (I := I) (j := j))
      (aux_le_lem_6425 (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := ExpLogNs36.log_le_lem_579 hk hN h_step_22190 hp
  push_cast at hm
  obtain ⟨g, hg⟩ := ExpLogNs36.eq_of_log_finset_lem_2 (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨aux_sym_8238.split h h', aux_sym_8238.aux_injective_lem_327 h h' aux_sym_5952⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact h_step_13302) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have aux_sym_2439 : 0 < q := mul_pos (by positivity) hp0
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) aux_sym_2439), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← h_step_13302]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) aux_sym_2439.le)) hN.le
      _ = _ := by rw [hq, ← h_step_13302]; ring
  · simpa [aux_sym_8238.split] using hg (a, a')

end aux_sym_4249.AuxNs65
