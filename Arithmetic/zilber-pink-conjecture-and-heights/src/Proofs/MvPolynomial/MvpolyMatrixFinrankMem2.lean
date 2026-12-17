import Proofs.NumberField.NumberFieldMvpolyMatrix119
import Proofs.Scheme.SchemeNumberFieldMvpoly9
import Proofs.General.CardOptionLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly150
import Proofs.MvPolynomial.MvpolyMatrixAlgHom15

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open Matrix Complex aux_sym_9078 aux_sym_2832 Filter Topology
open MvPolynomial (aeval rename)
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 up aux_eq_lem_9873)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht finrankLogDef_3 aux_sym_7418 aux_sym_9930 aux_sym_3795 aux_decl_452 aux_decl_328 aux_sym_638 AuxNs104 auxDef_6)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
open AuxNs893.H (aux_sym_6415 aux_sym_135 auxDef_10362 auxDef_6556 complexSumDef_58 finsetDef_93 mvpolyComplexEventuallyDef_3 numberFieldFinrankComplexDef_5 auxDef_10987)
variable {g r M : ℕ}

theorem sum_mem_of_finset_lem_73 {𝔲 : aux_sym_2832.Sub r} {ι : Type} (s : Finset ι) {χ : aux_sym_6554 r → ℤ} {e : ι → aux_sym_6554 r → ℤ} (n : ℤ) (a : ι → ℤ) (h : aux_sym_8204 𝔲 χ)
    (he : ∀ i, aux_sym_8204 𝔲 (e i)) : aux_sym_8204 𝔲 fun o => n * χ o - ∑ i ∈ s, a i * e i o := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.1, (he _).1, mul_zero, Finset.sum_const_zero, sub_zero]
  · push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.2 S hS, (he _).2 S hS, mul_zero, Finset.sum_const_zero, sub_zero]
theorem aeval_iff_of_mvpoly_complex_lem {σ : Type} {N : ℕ} {f : MvPolynomial σ ℚ} {P : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f) (z : σ → ℂ) : aeval z P = 0 ↔ aeval z f = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, h, map_mul, map_pow, map_ofNat]
  exact mul_eq_zero_iff_left (pow_ne_zero _ two_ne_zero)
theorem aux_le_lem_6743 {R μ n : ℕ} (h_step_33566 : aux_sym_6058 R) (hg : g ≤ R) (hr : r ≤ R) (hM : M ≤ R) (hμ : μ ≤ R) (hn : n ≤ R) (T : aux_sym_3628 (g + r)) :
    2 * Fintype.card (aux_sym_2711 M T × (aux_sym_3063 g r M ⊕ aux_sym_9930 r ⊕ Fin n)) + Fintype.card (Fin μ ⊕ AuxNs4034 g r M (aux_sym_9930 r ⊕ Fin n)) ≤ E 11 R ∧
    aux_sym_8248 5 R ≤ E 11 R ∧ 2 * aux_sym_8248 2 R ≤ E 11 R ∧ E 10 R ≤ E 11 R ∧ Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) * (4 * (E 3 (E 11 R) *
      (Fintype.card (Option (Fin 4 × aux_sym_6119 g M)) * E 20 R + 1))) ≤ E 30 R := by
  classical
  have a : Le 5 R (aux_sym_8248 5 R) := fun _ => le_rfl
  have b : Le 2 R (aux_sym_8248 2 R) := fun _ => le_rfl
  have c : E 3 (E 11 R) ≤ E 20 R := by rw [aux_eq_lem_9873]; exact up le_rfl
  have d := le_refl (E 20 R)
  generalize E 3 (E 11 R) = x at c
  refine ⟨aux_sym_302 (k := 10) h_step_33566 ?_, up (aux_sym_10407 h_step_33566 a.mono), up (aux_sym_10407 h_step_33566 (Le.mul Le.aux_sym_373 b).mono), up le_rfl,
    up (aux_sym_302 (k := 20) h_step_33566 ?_)⟩ <;>
  repeat' first | (apply Le.aux_decl_227; with_reducible assumption) | (apply Le.aux_decl_256; with_reducible assumption) | (apply Le.aux_lem_283; decide) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.card_lem_99 | apply Le.card_lem_42 | apply Le.card_lem_123 | apply Le.card_option_lem_6 | apply Le.card_lem_83 | apply Le.card_lem_54)

attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248 in
theorem top (h0 : auxDef_6) (aux_sym_9404 : aux_sym_7922) (go : auxDef_13305 7) (aux_sym_7824 : auxDef_10362) (aux_sym_3864 : auxDef_6556) (aux_sym_2320 : complexSumDef_58) (aux_sym_4076 : finsetDef_93) (par : mvpolyComplexEventuallyDef_3) (aux_sym_2717 : numberFieldFinrankComplexDef_5)
    (inv : auxDef_10987) (tan : auxDef_1285) : auxDef_6280 := by
  classical
  rintro core g M lv r 𝔲 D R aux_sym_8806 μ hμ 𝒢 pr k k₁ _ _ a T aux_sym_6776 y t aux_sym_10749 rk aux_sym_8060 ⟨s, c, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ aux_sym_2268 wt
  have hT : T ∈ aux_sym_10858 g r := aux_sym_8060.1
  have aux_sym_2561 : M ≤ R := (aux_le_lem_6896 95 M).trans aux_sym_8806.1.1
  have h_step_33566 : aux_sym_6058 R := lv.aux_decl_868.mono aux_sym_2561
  have aux_sym_533 : g ≤ R := (Nat.le_add_right g r).trans aux_sym_8806.1.2
  have rR : r ≤ R := (Nat.le_add_left r g).trans aux_sym_8806.1.2
  have h4 : 4 ∣ M := lv.aux_lem_104 (by norm_num) (le_trans (by norm_num) ((AuxNs34.aux_sym_7269 g).E 7))
  obtain ⟨c₀, nm⟩ : ∃ c₀ : aux_sym_2711 M T, ∀ m ∈ s, aux_sym_2832.co M T (some m, c₀.1 (some m)) = aux_sym_2832.co M T (none, c₀.1 none) := by
    obtain ⟨_, 𝒯, hg⟩ := go g M lv
    choose c' hc' using ((aux_sym_9404 g r M _ 𝒯 hg).off T hT).2
    refine ⟨⟨fun o => if aux_sym_2832.co M T (o, c o) = 0 then c' o else c o, fun o => ?_⟩, fun m hm => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg aux_sym_6691, if_neg ((aux_sym_5404 m hm).trans_ne aux_sym_6691), aux_sym_5404 m hm]
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := aux_le_lem_6743 h_step_33566 aux_sym_533 rR aux_sym_2561 hμ aux_sym_8806.2.1 T
  obtain ⟨n, e₁, n0, nb, he₁, aux_sym_1952⟩ := aux_sym_4076 r R 𝔲 s h_step_33566 rR aux_sym_8806.2.2.2 aux_sym_8407
  obtain ⟨e₂, he₂, par⟩ := par g r M 𝔲 D R h_step_33566 aux_sym_8806 μ 𝒢 c₀.1 pr
  have pp : ∀ χ, aux_sym_8204 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun m => (he₁ m).1, fun i => (he₂ i).1⟩
  have aux_sym_10199 := fun c => mem_of_sum_prod_lem (fun e => inv g M lv r 𝔲 D R aux_sym_8806 T hT k e aux_sym_10749 rk) c pp
  have cn := aux_eq_lem_8891 (M := M) hT.1
  obtain ⟨x, hx⟩ : ∃ x : aux_sym_2711 M T × (aux_sym_3063 g r M ⊕ aux_sym_9930 r ⊕ Fin D.n) → k, ∀ c j, (x (c, j) : ℂ) = aux_sym_10007 c.1 (Sum.elim e₁ e₂) T j :=
    ⟨fun j => ⟨_, aux_sym_10199 j.1.1 j.2⟩, fun _ _ => rfl⟩
  have aux_sym_9717 : ∀ b, (x (c₀, .inl (none, b)) : ℂ) = aux_sym_177 M (c₀.1 none) (aux_sym_358 T) b := fun b => by
    rw [hx, aux_sym_10007, Sum.elim_inl, cn, cn, aux_sym_177]
  have gt : ∀ (c : aux_sym_2711 M T) o b, (x (c, .inl (o, b)) : ℂ) = aux_sym_3795 M (aux_sym_358 T) b (aux_sym_2814 T o) / aux_sym_3795 M (aux_sym_358 T) (c.1 o) (aux_sym_2814 T o) :=
    fun c o b => (hx c _).trans (show aux_sym_2832.co M T (o, b) / aux_sym_2832.co M T (o, c.1 o) = _ by
      rw [aux_sym_2649 hT.1 o b, aux_sym_2649 hT.1 o (c.1 o), mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)])
  have om : ∀ (v : AbsoluteValue k ℝ) E' (c : aux_sym_2711 M T) o, AuxNs4682 v E' → v 2⁻¹ ≤ E' →
      (∀ b, v (x (c₀, .inl (none, b))) ≤ E' ∧ v (x (c₀, .inl (none, b)))⁻¹ ≤ E') → (∀ p, v (x (c, .inl p)) ≤ 1) →
      ∃ A : aux_sym_6119 g M → aux_sym_6119 g M → k, (∀ a b, v (A a b) ≤ E' ^ E 11 R) ∧
        ∀ w b, aux_decl_452 M (aux_sym_358 T) (c₀.1 none) 0 w b = ∑ a, A b a * aux_decl_452 M (aux_sym_358 T) (c.1 o) (aux_sym_2814 T o) w a :=
    fun v E' c o a1 a2 a3 aux_sym_6438 => (aux_sym_2320 g M R h4 lv.1 h_step_33566 aux_sym_533 aux_sym_2561 _ hT.2 k (c₀.1 none) (c.1 o) (aux_sym_2814 T o)
      (fun b => x (c₀, .inl (none, b))) (fun b => x (c, .inl (o, b))) v E' aux_sym_10749 (cn _ ▸ c₀.2 none)
      (left_ne_zero_of_mul (aux_sym_2649 (M := M) hT.1 o _ ▸ c.2 o)) a1 a2 fun b => ⟨aux_sym_9717 b, gt c o b, aux_sym_6438 _, a3 b⟩).imp
      fun A h => ⟨fun a b => (h.1 a b).trans (pow_le_pow_right₀ a1.1 f2), h.2⟩
  obtain ⟨v, v1, v2⟩ := triv k
  choose A _ hA using fun o => om v 1 c₀ o ⟨le_rfl, Real.exp_zero ▸ v2⟩ (v1 _) (fun _ => ⟨v1 _, v1 _⟩) fun _ => v1 _
  obtain ⟨𝒟, W, sq, aux_sym_7230⟩ := aux_sym_3864 g M R h4 lv.1 h_step_33566 aux_sym_533 aux_sym_2561 {c | aux_sym_9136 M (aux_sym_358 T) c = 0} (c₀.1 none)
  have ok : AuxStruct232.AuxNs149 ⟨T, c₀, Sum.elim e₁ e₂, 𝒟, W, a, ⟨_, aux_sym_10749⟩, fun b => x (c₀, .inl (none, b)), x, A, AuxNs104 M 𝔲 T⟩ (E 11 R) := by
    refine ⟨h_step_33566.E 11, f1, hT, rfl, aux_sym_9717, hx, aux_sym_7230 _ hT.2 rfl fun h => c₀.2 none ((cn _).trans h),
      fun c => ⟨(aux_sym_7824 _ _ _ _ 0).1 (sq c).1 f2, fun a b => (aux_sym_7824 _ _ _ _ 0).1 ((sq c).2 a b) f2⟩,
      fun χ => ⟨(pp χ).1, fun o => ?_⟩, ⟨n, sᶜ, .inl, n0, nb.trans f2, fun χ o => sub_eq_zero.1 (congrFun (aux_sym_1952 _
        (sum_mem_of_finset_lem_73 sᶜ n (fun m => Sum.elim e₁ e₂ χ (some m)) (pp χ) fun m => (he₁ m).1) fun m hm => ?_) o)⟩, hA,
      fun w ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ => tan g M lv r R aux_sym_8806.1 T hT c₀.1 c₀.2 w ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634, fun f h => aux_sym_6603 f (h.mono aux_sym_9157)⟩, om,
      fun v c χ O hb hV h => aux_sym_9398 v O hV (by_contra fun hn => h ⟨fun m => Sum.elim e₁ e₂ χ (some m), c.1, fun Z aux_sym_5944 => ?_,
        fun o c' => ?_, ?_⟩), fun Δ S a1 a2 a3 aux_sym_6438 => par _ T aux_sym_6776 c₀.2 Δ S a1 a2 a3 aux_sym_2268 ?_ _ _ pp⟩
    · rcases χ with m | i
      exacts [((he₁ m).2.1 o).trans f2, ((he₂ i).2 o).trans (aux_le_lem_6896 11 R)]
    · simp only [(he₁ _).2.2 m hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, hm, not_false_eq_true, if_true]
      ring
    · have := (pp χ).2 Z aux_sym_5944
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (O.valuation_le_one_iff _).2 ((hV _).2 (hb (o, c')))
      rwa [hx, aux_sym_10007, Sum.elim_inl, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (c.2 o)))] at this
    · have e := prod_eq_of_complex_sum_lem (fun o => aux_sym_2832.co M T (o, c.1 o)) _ (pp χ).1 (c.2 none)
      rw [Fintype.prod_option, div_self (c.2 none), _root_.one_zpow, one_mul] at e
      rw [e]
      exact fun z => hn ((congrArg _ (hx c (.inr χ))).trans z)
    · rintro f ⟨⟨P, p1, p2⟩, aux_sym_838⟩
      have e : ∀ T' : aux_sym_3628 (g + r), aeval (Sum.elim (aux_sym_135 a) (aux_sym_10007 c₀.1 (Sum.elim e₁ e₂) T')) (rename (Sum.map id (Sum.map id .inr)) P) = 0 ↔
          aeval (Sum.elim (fun i => (a i : ℂ)) (aux_sym_10007 c₀.1 e₂ T')) f = 0 := fun T' => by
        rw [MvPolynomial.aeval_rename, ← aeval_iff_of_mvpoly_complex_lem p1]
        exact iff_of_eq (congrArg (aeval · P = 0) (funext (by rintro (_ | _ | _) <;> rfl)))
      exact (aux_sym_6438 _ ((of_mvpoly_lem_49 p2 _).mono (by omega) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two aux_sym_2616)) ((e T).2 aux_sym_838)).mono
        fun s h => (e _).1 h
  have e1 : ht x ≤ _ := core g r M k _ _ _ _ _ _ ok subset_rfl t wt
  obtain ⟨p1, p2, aux_sym_838⟩ := aux_lem_24013 k wt
  have e2 := (card_sum_ne_zero_of_number_field_lem (c₀ := c₀.1) h0 aux_sym_8060.2.2 c₀.2 (fun χ => (pp χ).1) (fun j => x (c₀, j)) (hx c₀)).2 (by
    rintro (_ | m)
    · exact .inl rfl
    by_cases hm : m ∈ s
    · exact .inl (nm m hm)
    refine .inr ⟨.inl m, (((he₁ m).2.2 m hm).trans (if_pos rfl)).trans_ne n0, ?_⟩
    rintro (_ | m') h
    · exact .inr rfl
    by_cases hm' : m' ∈ s
    · exact .inr (nm m' hm')
    · exact .inl (((he₁ m).2.2 m' hm').trans (if_neg fun e => h (congrArg some e))))
  have aux_sym_7858 : ht (fun j => x (c₀, j)) ≤ ht x := by
    rw [aux_sym_8026 x, Fintype.sum_prod_type, aux_sym_8026]
    exact Finset.single_le_sum (f := fun c => ∑ j, aux_sym_9766 (x (c, j))) (fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_3373 _)
      (Finset.mem_univ c₀)
  have aux_sym_6786 : ∀ b, aux_sym_9766 (x (c₀, .inl (none, b))) ≤ E 20 R * (finrankLogDef_3 k + Module.finrank ℚ k) := fun b => by
    obtain ⟨u, hu⟩ : ∃ u : aux_sym_6119 g M × aux_sym_6119 g M → k, ∀ c, (u c : ℂ) = aux_sym_638 (aux_sym_9136 M (aux_sym_358 T)) c :=
      ⟨fun c => ⟨_, by
        have := aux_sym_10199 (fun _ => c.2) (.inl (none, c.1))
        rwa [aux_sym_10007, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show x (c₀, .inl (none, b)) = u (b, c₀.1 none) from Subtype.ext ((aux_sym_9717 b).trans (hu (b, c₀.1 none)).symm)]
    exact (aux_le_lem_1191 u _).trans (aux_sym_2717 g M lv R ⟨aux_sym_8806.1.1, aux_sym_533⟩ _ hT.2 k u aux_sym_10749 hu)
  have s0 := (aux_le_lem_3373 _).trans (aux_sym_6786 (c₀.1 none))
  have z0 : aux_sym_9766 (0 : k) = 0 := by rw [aux_sym_9766, Height.logHeight₁_zero, zero_div]
  have aux_sym_7014 : aux_sym_9766 (⟨_, aux_sym_10749⟩ : k) = 0 := by
    have := (AuxNs893.P.aux_sym_196 h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)).2
    push_cast at this
    exact (AuxNs893.P.aux_eq_lem_16543 h0 k ⟨_, aux_sym_10749⟩).symm.trans this
  have aux_sym_755 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => aux_lem_22924 (ζ := (⟨_, aux_sym_10749⟩ : k)) (p := 0) (q := 0)
    (fun w => aux_sym_9766 w ≤ E 20 R * (finrankLogDef_3 k + Module.finrank ℚ k)) (aux_sym_7014.trans_le s0)
    (fun b => ⟨aux_sym_6786 b, by rw [aux_sym_9766, Height.logHeight₁_inv]; exact aux_sym_6786 b⟩) (fun _ => z0.trans_le s0) (fun _ => z0.trans_le s0) i
  rw [aux_sym_8026 (AuxStruct232.auxDef_206 _), Fintype.sum_sum_type] at e1
  replace e1 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (aux_sym_8026 a).ge aux_sym_755) le_rfl) (Nat.cast_nonneg _))
  have a0 : 0 ≤ ht a := (Finset.sum_nonneg fun i _ => aux_le_lem_3373 (a i)).trans (aux_sym_8026 a).ge
  refine e2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_3991) (by positivity)))
  rw [nsmul_eq_mul, Finset.card_univ] at e1
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (aux_sym_7858.trans (e1.trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) (by norm_num)) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Option (Fin 4 × aux_sym_6119 g M))))
    (Nat.cast_nonneg (E 20 R))) (add_nonneg p2 a0)]
end AuxNs893.AuxNs643
