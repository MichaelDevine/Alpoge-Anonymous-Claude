module

public import Proofs.Integration.IntegralFilterLog
import Proofs.Measure.MeasureEventuallyFilterEq3
import Proofs.Finset.FinsetIff
import Proofs.Finset.ExpLogFinsetLe3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {I I' J : Finset auxDef_9505} {j : ℕ}

def aux_sym_8238.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : aux_sym_8238 J j) : aux_sym_8238 I j × aux_sym_8238 I' j := (ω.aux_sym_81 h, ω.aux_sym_81 h')

theorem aux_sym_8238.aux_injective_lem_327 (h : I ⊆ J) (h' : I' ⊆ J) (aux_sym_5952 : J ⊆ I ∪ I') :
    Function.Injective (aux_sym_8238.split h h' : aux_sym_8238 J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (aux_sym_5952 n.2) with hn | hn
  · exact congrArg (fun η : aux_sym_8238 I j × aux_sym_8238 I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : aux_sym_8238 I j × aux_sym_8238 I' j => η.2.1 i ⟨n, hn⟩) e

private theorem aux_sym_8238.aux_iff_lem_904 {Y : aux_sym_384 auxDef_9505} {ω ω' : aux_sym_8238 I j} :
    ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y ↔ ∀ i, Y (aux_sym_383 I (ω.1 i)) (aux_sym_383 I (ω'.1 i)) := by
  simp only [funext_iff, aux_sym_8238.aux_sym_5829, aux_sym_205, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem aux_sym_8238.aux_iff_lem_1097 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I') (ω ω' : aux_sym_8238 J j) :
    ω.aux_sym_5829 (Y ⊓ Y') = ω'.aux_sym_5829 (Y ⊓ Y') ↔
      (ω.aux_sym_81 h).aux_sym_5829 Y = (ω'.aux_sym_81 h).aux_sym_5829 Y ∧ (ω.aux_sym_81 h').aux_sym_5829 Y' = (ω'.aux_sym_81 h').aux_sym_5829 Y' := by
  rw [← aux_sym_8238.aux_iff_lem_678 h hY, ← aux_sym_8238.aux_iff_lem_678 h' hY']
  simp only [aux_sym_8238.aux_iff_lem_904]
  exact forall_and

private theorem aux_le_lem_6571 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I') :
    #(univ.image (aux_sym_8238.aux_sym_5829 (Y ⊓ Y') : aux_sym_8238 J j → AuxNs1832 J j)) ≤
      #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j)) *
        #(univ.image (aux_sym_8238.aux_sym_5829 Y' : aux_sym_8238 I' j → AuxNs1832 I' j)) := by
  let pair (ω : aux_sym_8238 J j) := ((ω.aux_sym_81 h).aux_sym_5829 Y, (ω.aux_sym_81 h').aux_sym_5829 Y')
  have hfac : Function.FactorsThrough (aux_sym_8238.aux_sym_5829 (Y ⊓ Y')) pair := fun ω ω' e =>
    (aux_sym_8238.aux_iff_lem_1097 h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (aux_sym_8238.aux_sym_5829 (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem aux_lt_lem_823 (hj : #I ≤ j) (Y : aux_sym_384 auxDef_9505) :
    (0 : ℝ) < #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j)) :=
  have := aux_sym_8238.aux_nonempty_lem hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem le_of_finset_lem_114 (I I' : Finset auxDef_9505) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : aux_sym_384 auxDef_9505, Y.aux_sym_7508 I → Y'.aux_sym_7508 I' →
      aux_sym_9555 (Y ⊓ Y') (I ∪ I') j ≤ aux_sym_9555 Y I j + aux_sym_9555 Y' I' j ∧
      aux_sym_9555 Y I j + aux_sym_9555 Y' I' j ≤ aux_sym_9555 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_125 I
  obtain ⟨C', hC'⟩ := le_of_finset_lem_125 I'
  obtain ⟨C'', hC''⟩ := le_of_finset_lem_125 (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [aux_sym_9555, aux_sym_9555, aux_sym_9555, ← Real.log_mul (aux_lt_lem_823 hI Y).ne' (aux_lt_lem_823 hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (aux_lt_lem_823 hj _)
      (Nat.cast_le.2 (aux_le_lem_6571 subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [aux_eq_lem_1216 hd hY hY'] at h₃
    linarith

private theorem aux_eq_lem_5756 : aux_sym_9555 (aux_sym_3124 I) I j = aux_sym_2064 I j := by
  have hinj : Function.Injective (aux_sym_8238.aux_sym_5829 (aux_sym_3124 I) : aux_sym_8238 I j → AuxNs1832 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [aux_sym_383] using AuxNs2836.aux_iff_lem_2007.1 (aux_sym_8238.aux_iff_lem_904.1 e i) n n.2
  rw [aux_sym_9555, card_image_of_injective _ hinj, card_univ, aux_sym_2064]

private theorem aux_le_lem_2279 (hj : #I ≤ j) (Y : aux_sym_384 auxDef_9505) : aux_sym_9555 Y I j ≤ aux_sym_2064 I j :=
  Real.log_le_log (aux_lt_lem_823 hj Y) (Nat.cast_le.2 card_image_le)

private theorem card_lt_lem_21 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (aux_sym_8238 I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (aux_sym_8238.aux_nonempty_lem hj))

private theorem aux_le_lem_6425 : Fintype.card (aux_sym_8238 I j) ≤ Fintype.card (aux_decl_75 I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : aux_sym_8238 I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_le_lem_181 (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (aux_sym_8238 (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_114 I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have aux_sym_5952 : #(I ∪ I') ≤ j := by omega
  have hI := card_lt_lem_21 ((card_le_card subset_union_left).trans aux_sym_5952)
  have hI' := card_lt_lem_21 ((card_le_card subset_union_right).trans aux_sym_5952)
  have h := (hC j aux_sym_5952 (aux_sym_3124 I) (aux_sym_3124 I') le_rfl le_rfl).2
  rw [aux_eq_lem_5756, aux_eq_lem_5756] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have aux_sym_5417 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (card_lt_lem_21 aux_sym_5952)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (card_lt_lem_21 aux_sym_5952).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (aux_le_lem_2279 aux_sym_5952 _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem card_le_lem_280 (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (aux_sym_5952 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (aux_sym_8238 J j) ≤
        lo * (Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j)) ∧
      (hi : ℝ) * (Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (aux_sym_8238 J j) ∧
      ∀ (a : aux_sym_8238 I j) (a' : aux_sym_8238 I' j),
        #{c | ∃ ω : aux_sym_8238 J j, ((g c).1 • ω.aux_sym_81 h, (g c).2 • ω.aux_sym_81 h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := aux_sym_5952.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := card_le_lem_181 hd
  let D := Fintype.card (aux_decl_75 I) * Fintype.card (aux_decl_75 I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have h_step_54021 : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (aux_sym_8238 I j) * Fintype.card (aux_sym_8238 I' j) with hN
  have aux_sym_6804 : 0 < N :=
    mul_pos (card_lt_lem_21 ((card_le_card h).trans h_step_54021)) (card_lt_lem_21 ((card_le_card h').trans h_step_54021))
  have h_step_22190 : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul aux_le_lem_6425 aux_le_lem_6425
  let p : ℝ := Fintype.card (aux_sym_8238 (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (card_lt_lem_21 h_step_54021) aux_sym_6804
  have h_step_13302 : p * N = Fintype.card (aux_sym_8238 (I ∪ I') j) := div_mul_cancel₀ _ aux_sym_6804.ne'
  have h_step_51422 : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div aux_sym_6804, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := ExpLogNs36.log_le_lem_579 hk aux_sym_6804 h_step_22190 h_step_51422
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := ExpLogNs36.eq_of_log_finset_lem_2 (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨aux_sym_8238.split h h', aux_sym_8238.aux_injective_lem_327 h h' aux_sym_5952⟩) (p := p) (by rw [card_map, card_univ, h_step_13302])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← h_step_13302, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) aux_sym_6804.le
  · rw [← h_step_13302, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) aux_sym_6804.le
  · convert hg (a, a') using 4
    simp [aux_sym_8238.split]

end aux_sym_4249.AuxNs65
