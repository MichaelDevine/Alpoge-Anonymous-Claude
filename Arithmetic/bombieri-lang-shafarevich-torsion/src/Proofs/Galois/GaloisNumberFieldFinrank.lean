import Proofs.Galois.GaloisNumberFieldMvpoly2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq
import Proofs.Matrix.MatrixFinrankComplex

namespace AuxNs4304

open SchemeGaloisNs Height Module NumberField

def auxDef_12512 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N n : ℕ) : ℕ :=
  let d := auxDef_12209 g k N n
  let c := finsetSumDef_69 e C g k N (aux_sym_1997 g N) d * (n + 1)
  (c + (1 + c) * listSumDef_3 g N d (1 + c * 2 + 4 ^ g * d) ^ 2 + 1) * d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N n c c' : ℕ} {p : ℤ → Prop}

theorem AuxNs4178.mono (h : AuxNs4178 g k N n c p) (hc : c ≤ c') : AuxNs4178 g k N n c' p :=
  fun K _ A σ m X P z η a b d f q => by
    obtain ⟨L, f₁, f₂, i, y, r, deg, le⟩ := h K A σ m X P z η a b d f q
    have : 0 < c * η := by linarith [logHeight_nonneg y]
    exact ⟨L, f₁, f₂, i, y, r, deg.trans hc, le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc)
      (pos_of_mul_pos_right this c.cast_nonneg).le)⟩

theorem of_galois_number_field_lem_15 (level : auxDef_5135 g N) (h : ∀ (K : AuxStruct297) [NumberField K] (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (o : AuxNs6058 g N L) η, finrank ℚ L ≤ auxDef_12209 g k N n →
      p (discr K) → o.AuxNs6367 η → (∀ e C c, AuxNs2565.AuxNs2475 e C → numberFieldMatrixFinrankDef_13 g N c → logHeight (o.y 0) ≤
        finsetSumDef_69 e C g k N c (auxDef_12209 g k N n) * (η + 1 + Real.log |(discr K : ℝ)|)) →
      1 + logHeight (o.y 0) ≤ c * η) : AuxNs4178 g k N n ((c + 1) * auxDef_12209 g k N n) p := by
  intro K _ A σ m X P z η hK hp dense hz aux_sym_1741
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) level.2.1).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) level.2.2)
  obtain ⟨L, f₁, f₂, _, _, Y, deg, h_step_54887, -, rfl⟩ := X.galois_number_field_le_of_ring_hom_lem N₀ (.trans (by decide) level.2.2) hK dense hz
  obtain ⟨o, D, e₁, e₂, -, aux_sym_1167, value, aux_sym_4531⟩ := Y.mvpoly_trace_eq_zero_lem N₀ even
  replace aux_sym_1167 := aux_sym_1167 η aux_sym_1741
  have h_step_565 : 0 ≤ η := nonneg_of_mul_nonneg_right aux_sym_1167.aux_sym_189 (Nat.cast_pos.2 finrank_pos)
  refine ⟨L, f₁, f₂, o.i, o.y 0, by rw [← h_step_54887, ← e₁, ← o.aux_lem_16921]; exact o.aux_sym_8965 0,
    deg.trans (Nat.le_mul_of_pos_left _ c.succ_pos), (h K L o _ deg hp aux_sym_1167 fun e C c aux_sym_3533 aux_sym_5421 =>
      o.log_le_of_mvpoly_trace_lem aux_sym_3533 aux_sym_5421 N₀ even Y.ne_zero deg e₁ e₂ D value aux_sym_4531 aux_sym_1167).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  gcongr
  · exact c.le_succ
  · exact (Nat.le_mul_of_pos_left _ finrank_pos).trans ((finrank_mul_finrank ℚ K L).trans_le deg)

theorem aux_le_lem_2005 (aux_sym_3533 : AuxNs2565.AuxNs2475 e C) (level : auxDef_5135 g N) (k n : ℕ) :
    AuxNs4178 g k N n (auxDef_12512 e C g k N n) (·.natAbs ≤ n) :=
  of_galois_number_field_lem_15 level fun K _ L _ _ _ _ o η deg hp aux_sym_1167 h => aux_sym_1167.aux_le_lem_3546 level.1
    (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) level.2.1).ne'
    (even_iff_two_dvd.2 (.trans (by decide) level.2.2)) deg
    ((h e C _ aux_sym_3533 (aux_lem_23860 level.2.1 (.trans (by decide) level.2.2))).trans (by
      have : Real.log |(discr K : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 hp)
      rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
      gcongr
      nlinarith [mul_nonneg n.cast_nonneg aux_sym_1167.aux_sym_189]))

open AuxNs2315 in
private theorem computable_lem_133 : Computable₂ aux_sym_1997 := by
  have h₁ : Computable auxDef_10090 := by
    unfold auxDef_10090
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => aux_decl_772 (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (aux_sym_6589 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold aux_decl_772
    generalize auxDef_10090 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => auxDef_6241 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold auxDef_6241
    fun_prop
  exact computable_lem_870.comp (h₃ _ _ (h₂ _ _ .fst .snd) .fst)

attribute [local irreducible] Computable in
theorem computable_lem_436 (he : Computable e) (hC : Computable₂ C) {α : Type} [Primcodable α] {g k N t : α → ℕ}
    (hg : Computable g) (hk : Computable k) (hN : Computable N) (ht : Computable t) :
    Computable fun x => auxDef_12512 e C (g x) (k x) (N x) (t x) := by
  have name {f : α → ℕ} (h : Computable f) : ∃ u : α → ℕ, Computable u ∧ ∀ x, f x = u x := ⟨f, h, fun _ => rfl⟩
  obtain ⟨d, hd, aux_sym_7311⟩ := name (f := fun x => auxDef_12209 (g x) (k x) (N x) (t x))
    (by unfold auxDef_12209; fun_prop)
  obtain ⟨n, hn, en⟩ := name (f := fun x => auxDef_4689 (g x) (k x) (N x) (d x))
    (by unfold auxDef_4689 auxDef_1742; fun_prop)
  obtain ⟨s, hs, aux_sym_4847⟩ := name (f := fun x => auxDef_10069 (n x)) (by unfold auxDef_10069; fun_prop)
  obtain ⟨b, hb, aux_sym_8738⟩ := name (f := fun x => auxDef_14108 e (n x) (s x * d x + 1))
    ((AuxNs6749.computable_lem_816 he).comp (by fun_prop))
  obtain ⟨u, hu, aux_sym_538⟩ := name (f := fun x => ∑ t ∈ Finset.range (d x + 1), ∑ m ∈ Finset.range (b x), C m t)
    (show Computable fun x => ((List.range (d x + 1)).map fun t => ((List.range (b x)).map (C · t)).sum).sum from
      aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (by fun_prop) (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.aux_lem_230 (hb.comp .fst))
        (hC.comp .snd (Computable.snd.comp .fst))))))
  obtain ⟨w, hw, aux_sym_8790⟩ := name (computable_lem_133.comp hg hN)
  obtain ⟨m, hm, em⟩ := name (f := fun x => auxDef_243 (g x) (2 * k x) ((b x + n x * n x) * (d x * N x ^ 2)))
    (by unfold auxDef_243; fun_prop)
  obtain ⟨c, hc, aux_sym_4538⟩ := name (f := fun x => finsetSumDef_69 e C (g x) (k x) (N x) (w x) (d x) * (t x + 1)) (by
    simp only [finsetSumDef_69, auxDef_12141, auxDef_1989, auxDef_13363, en, aux_sym_4847, aux_sym_8738, aux_sym_538, em]
    fun_prop)
  obtain ⟨z, hz, aux_sym_3994⟩ := name (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (computable_lem_819.comp
    (g := fun x => 3 ^ (1 + c x * 2 + 4 ^ g x * d x + d x)) (by fun_prop)) (h := fun _ => List.length)
      (Computable.list_length.comp .snd)))
  simp only [auxDef_12512, listSumDef_3, auxDef_243, aux_sym_7311, aux_sym_8790, aux_sym_4538, aux_sym_3994]
  fun_prop

theorem aux_lem_1759 : computableDef_143 := by
  refine ⟨fun ⟨_, _, h⟩ g k N n level => ⟨_, aux_le_lem_2005 h level k n⟩, fun ⟨e, C, he, hC, h⟩ => ?_,
    fun h g k N d level => ?_⟩
  · have sum {α : Type} [Primcodable α] {f : α × ℕ → ℕ} {t : α → ℕ} (hf : Computable f) (ht : Computable t) :
        Computable fun x => ((List.range (t x + 1)).map fun i => f (x, i)).sum :=
      aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (by fun_prop) hf)
    refine ⟨_, sum (sum (sum (computable_lem_436 he hC (g := (·.1.1.2)) (k := (·.1.2)) (t := (·.1.1.1))
      (by fun_prop) (by fun_prop) .snd (by fun_prop)) (Computable.fst.comp .fst)) .fst) .id,
      fun g k N n le level => (aux_le_lem_2005 h level k n).mono ?_⟩
    refine le_trans ?_ (list_sum_le_lem_4 _ (show g ≤ n by omega))
    refine le_trans ?_ (list_sum_le_lem_4 _ (show k ≤ n by omega))
    exact list_sum_le_lem_4 (auxDef_12512 e C g k · n) (show N ≤ n by omega)
  · obtain ⟨c, hc⟩ := (aux_lem_8286 g N _ level.1 level.2.1 (.trans (by decide) level.2.2)).1 h
    exact ⟨_, of_galois_number_field_lem_15 level fun _ _ L _ _ _ _ o η deg _ aux_sym_1167 _ => hc L o η deg trivial aux_sym_1167⟩

end AuxNs4304
