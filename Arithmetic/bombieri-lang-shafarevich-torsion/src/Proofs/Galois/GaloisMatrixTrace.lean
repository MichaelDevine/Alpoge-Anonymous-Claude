import Proofs.NumberField.NumberFieldMatrixTraceDefs
import Proofs.Galois.GaloisNumberFieldMatrixEqZero
import Proofs.NumberField.NumberFieldMvpolyMatrix48
import Proofs.MvPolynomial.MvpolyMatrixAlgHom3
import Proofs.Galois.GaloisNumberFieldMatrixMem
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Height Module

def auxDef_4689 (g k N d : ℕ) : ℕ := 2 * d * (N ^ (2 * g)) ^ d + auxDef_1742 g (2 * k * (d * N ^ 2)) + g

def auxDef_13363 (e : ℕ → ℕ) (N d n : ℕ) : ℕ := (auxDef_14108 e n (auxDef_10069 n * d + 1) + n * n) * (d * N ^ 2)

def auxDef_9564 (g d n c s : ℕ) : ℕ := d * ((auxDef_10069 n * d + 1) * (c + (g + 1) * (3 * d * auxDef_1989 d)) +
  auxDef_10069 n * ((4 ^ g + 1) * d + d * auxDef_1989 d + 1) + s) + ((4 ^ g + 1) * d + d * auxDef_1989 d)

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem AuxNs3983.AuxNs6579.aux_le_lem_121 (aux_sym_3533 : AuxNs2565.AuxNs2475 e C) (aux_sym_5421 : numberFieldMatrixFinrankDef_13 g N c) (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : AuxNs3983 g k ⊤} (sep : X.AuxNs6579 r) (r₀ : r ≠ 0) (hd : d = auxDef_13393 g k N)
    (hn : n = auxDef_4689 g k N d) (hr : (auxDef_13363 e N d n).factorial ∣ r) : X.aux_decl_66.encard ≤ ((2 * 3 ^ auxDef_9564 g d n c
      (∑ m ∈ Finset.range (auxDef_14108 e n (auxDef_10069 n * d + 1)), C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.aux_lem_1074 N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := finrank_exists_of_number_field_lem L
  have hF : auxDef_1989 (finrank ℚ L) ≤ auxDef_1989 d := by
    unfold auxDef_1989
    gcongr
  choose a ha using fun m : X.aux_decl_66 => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : AuxNs352 i (p b hb) (aux_sym_296 N X.Ω ((N : ℝ) • aux_sym_152 b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.aux_sym_8979 · (aux_sym_152 b))).symm.trans h.2⟩
  have ne (b : aux_sym_9092 (Fin g)) (hb : (b : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66) (s) : ∃ l, D.form s l (aux_sym_152 b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', aux_sym_6518, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 X.aux_sym_5808 even N₀ ((N : ℝ) • aux_sym_152 b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero aux_sym_6518 fun z => hl (by simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66 := fun σ => map_zero _
  have hy : AuxNs352 i (p 0 zero) (aux_sym_1156 N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [aux_eq_lem_13289 X.aux_sym_5808, show aux_sym_152 (0 : aux_sym_9092 (Fin g)) = 0 by ext <;> simp [aux_sym_152]]
    simp [aux_sym_79, aux_sym_1156, sym, aux_sym_6445.aux_eq_lem_5043]
  choose J aux_sym_5952 using ne 0 zero
  have hE := D.prod_lem_97 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => aux_sym_5952 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_finrank_lem_2 δ
  have mem (m : X.aux_decl_66) : (a m : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66 := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) → aux_sym_6119 (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_lem_4, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, auxDef_4689, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) : logHeight (aux_decl_599 δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * auxDef_1989 d : ℕ) := by
    have h₁ := frame.finrank_le_of_galois_lem (p b hb)
    have h₂ := finrank_le_of_number_field_ring_hom_lem_2 X.aux_sym_5808 N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 b
      obtain ⟨l, hl⟩ := AuxNs4764.aux_iff_lem_1106.1 hm
      exact_mod_cast aux_sym_6445.aux_lem_31831 (a := aux_sym_152 b) ⟨m, l, m₀, .trans (by ext <;> simp [aux_sym_152]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg) (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := finset_sum_le_of_mvpoly_lem aux_sym_3533 (n := n) (r := auxDef_10069 n * d + 1) (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => matrixComplexDerivDef_28 (D.trace δ) x) (AuxNs3983.aux_lem_1606 theta hE E₀ hS)
    (fun j Q hQ z x => mvpoly_eval_eq_zero_of_complex_lem_4 (fun l => (theta l).1) hQ
      (AuxNs3983.eval_eq_zero_of_mvpoly_complex_lem theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_ne_zero_lem_3 frame N₀ even x.2)
    (fun f => (AuxNs3983.mvpoly_complex_ne_zero_of_option_lem theta (by positivity) f).imp fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, auxDef_4689]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold auxDef_1742
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : aux_sym_9092 (Fin g) // (b : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66} => ⟨aux_sym_152 b, ne b b.2⟩)
    (fun b => D.trace_alg_hom_lem_3 δ (hp b b.2))
    (fun j hj Q hQ z x => sep.aux_sym_8031 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * auxDef_1989 d) : ℕ)) (by positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.finrank_card_le_of_trace_lem frame N₀ even aux_sym_5421 hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (card_le_lem_286 (X.eq_zero_of_subgroup_complex_lem (mul_ne_zero X.ne_zero N₀))
    (x := fun m => aux_decl_599 δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz => ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.trace_alg_hom_lem_3 δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.trace_ne_zero_lem_3 frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [auxDef_9564, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.trace_alg_hom_lem_3 δ (hp _ (mem m))
    obtain ⟨κ', aux_sym_6518, hκ'⟩ := D.trace_alg_hom_lem_3 δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.eq_of_complex_lem_427 frame (ne _ (mem m)) (z := κ * z / κ') (a' := aux_sym_152 (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := eq_of_complex_lem_34 X.aux_sym_5808 N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (AuxNs4764.aux_iff_lem_1106.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [aux_sym_152, mul_sub]

private theorem aux_sym_385 (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum).sum,
    fun hf => aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (by fun_prop) (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (by fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (list_sum_le_lem_4 (fun k => f (g, k)) (by omega)).trans (list_sum_le_lem_4
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

attribute [local irreducible] Computable in
theorem aux_lem_21448 (aux_sym_5421 : AuxNs6593) : computableDef_154 := by
  intro e C aux_sym_3533
  obtain ⟨c, hc, aux_sym_5421⟩ := aux_sym_5421
  obtain ⟨N, hN, aux_sym_2971⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * aux_sym_5756 x.1 :=
    ⟨_, by unfold aux_sym_5756; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, aux_sym_7311⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = auxDef_13393 x.1 x.2 (N x) :=
    ⟨_, by unfold auxDef_13393; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = auxDef_4689 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold auxDef_4689 auxDef_1742; fun_prop, fun _ => rfl⟩
  obtain ⟨r, hr, le⟩ := aux_sym_385 fun x => auxDef_13363 e (N x) (d x) (n x)
  obtain ⟨B, hB, le'⟩ := aux_sym_385 fun x => (2 * 3 ^ auxDef_9564 x.1 (d x) (n x) (c x.1 (N x))
    (∑ m ∈ Finset.range (auxDef_14108 e (n x) (auxDef_10069 (n x) * d x + 1)), C m 1) + 1) ^ n x * (x.2 * N x * x.2) ^ (2 * x.1)
  refine ⟨fun t => 2 * (r t).factorial, B, fun he hC => ?_, fun t => ⟨by positivity, even_two_mul _,
    fun g k X ht sep => ?_⟩⟩
  · obtain ⟨s, hs, aux_sym_4847⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = auxDef_10069 (n x) :=
      ⟨_, by unfold auxDef_10069; fun_prop, fun _ => rfl⟩
    obtain ⟨b, hb, aux_sym_8738⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = auxDef_14108 e (n x) (s x * d x + 1) :=
      ⟨_, (AuxNs6749.computable_lem_816 he).comp (by fun_prop), fun _ => rfl⟩
    obtain ⟨u, hu, aux_sym_538⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ Finset.range (b x), C m 1 :=
      ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
        aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.aux_lem_230 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
    obtain ⟨w, hw, aux_sym_8790⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = c x.1 (N x) := ⟨_, hc.comp .fst hN, fun _ => rfl⟩
    have := hr (by simp only [auxDef_13363, ← aux_sym_4847, ← aux_sym_8738]; fun_prop)
    exact ⟨by fun_prop, hB (by simp only [auxDef_9564, auxDef_1989, ← aux_sym_4847, ← aux_sym_8738, ← aux_sym_538, ← aux_sym_8790]; fun_prop)⟩
  · have h_step_21241 : 8 ∣ N (g, k) := aux_sym_2971 _ ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _) 2
    exact (sep.aux_le_lem_121 aux_sym_3533 (aux_sym_5421 g _ (aux_sym_2971 (g, k)).ge ((by norm_num : 4 ∣ 8).trans h_step_21241))
      (by rw [aux_sym_2971, aux_sym_5756]; positivity) h_step_21241 (by positivity) (aux_sym_7311 (g, k)) (en (g, k))
      ((Nat.factorial_dvd_factorial (le t g k ht)).mul_left 2)).trans (Nat.cast_le.2 (le' t g k ht))

end AuxNs4304
