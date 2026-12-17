import Proofs.WittVector.WittNumberFieldMvpoly44
import Proofs.NumberField.NumberFieldFinrankLog39
import Proofs.NumberField.NumberFieldValuationPolyLe19
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq25
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation81
import Proofs.NumberField.NumberFieldPolyFinrankLe25
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly21

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Polynomial Module AuxNs5932
open aux_sym_10058 (aux_sym_7889 aux_le_lem_6563)
open D.AuxNs6858 (aux_le_lem_1098)

theorem aux_le_lem_2604 {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ aux_sym_1615 (2 * δ * (14 * δ ^ 8)) N ^ g) :
    (30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2) ^ 18 * (B + 1) ≤ δ ^ (379 + 41 * g) := by
  have h1 : 30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2 ≤ δ ^ 21 :=
    calc _ ≤ 30 * (2 * δ * (14 * δ ^ 8)) * δ ^ 2 := by gcongr
      _ = 840 * δ ^ 11 := by ring
      _ ≤ δ ^ 10 * δ ^ 11 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 10))
      _ = _ := by ring
  have h2 : aux_sym_1615 (2 * δ * (14 * δ ^ 8)) N ≤ δ ^ 41 :=
    calc _ ≤ 300 * (2 * δ * (14 * δ ^ 8)) ^ 2 * δ ^ 5 := by unfold aux_sym_1615; gcongr
      _ = 235200 * δ ^ 23 := by ring
      _ ≤ δ ^ 18 * δ ^ 23 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 18))
      _ = _ := by ring
  have h3 : B + 1 ≤ δ * (δ ^ 41) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left h2 g)
    have : 1 ≤ (δ ^ 41) ^ g := Nat.one_le_pow _ _ (by positivity)
    have := Nat.mul_le_mul_right ((δ ^ 41) ^ g) hδ
    omega
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h1 18) h3).trans (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  congr 1
  omega

theorem aux_le_lem_9289 {g g' : ℕ} (h : 14 + g = g') : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ g)) ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem aux_le_lem_2190 {c y U T h : ℝ} (hc : 1 ≤ c) (hy : 1 ≤ y) (hU : 0 ≤ U) (hT : T ≤ y * (c * U + 2 * U))
    (hh : h ≤ c * (U + T)) : h ≤ 4 * (c * c * y) * U := by
  have aux_sym_3389 : U ≤ c * U := le_mul_of_one_le_left hU hc
  have aux_sym_8407 : c * U ≤ y * (c * U) := le_mul_of_one_le_left (by linarith) hy
  have aux_sym_6691 : T ≤ y * (3 * (c * U)) := hT.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have aux_sym_5404 := hh.trans (mul_le_mul_of_nonneg_left (show U + T ≤ 4 * (y * (c * U)) by linarith) (by linarith))
  linarith

open AuxNs4750.AuxNs5662 in
theorem aux_le_lem_2032 {x H f τ m β B κ l g T Y h Λ : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hf : 1 ≤ f) (hτ : f ≤ τ)
    (hm : 0 ≤ m) (hβ : 1 ≤ β) (hB : 0 ≤ B) (hb : β * (B + 1) ≤ x ^ e) (he : 2 + (5 * 200 + 5 * 200 + e) ≤ e')
    (hκ : κ ≤ x) (hl : l ≤ 2 * x ^ 4) (aux_sym_4786 : 0 ≤ T) (h_step_46660 : Λ = (x + 2) ^ 22 * (H + f))
    (hg : g ≤ (14 * x ^ 8 + x + 2) ^ 14 * ((x + 2) ^ 12 * (Λ + 1) + Λ + 1))
    (hY : Y ≤ (2 * x ^ 3 + 1) * ((2 * x ^ 3 + 1) * (Λ + 2 + 2 * x ^ 3 * T)) + 1) (hh : h ≤ Y + Λ + 3 + T + κ)
    (hT : T ≤ Λ + 1 ∨ T ≤ β * (B + 1) * (g + l + f + m) + B * τ) : h ≤ x ^ e' * (H + m + τ) := by
  have h1 : 1 ≤ x := le_trans one_le_two hx
  have h0 : 0 ≤ x := le_trans zero_le_one h1
  have h_step_47210 : 0 ≤ H + f - 1 := by linarith only [hH, hf]
  have h4 : 4 ≤ x ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 2)
  have hX : 15 * x ≤ x ^ 5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 4)) h0
  have h_step_24673 : 0 ≤ Λ := by rw [h_step_46660]; positivity
  have hΛ : Λ ≤ (x ^ 5) ^ 20 * (H + f - 1 + 1) := by
    rw [h_step_46660, sub_add_cancel, ← pow_mul]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
      (show x + 2 ≤ x ^ 2 by nlinarith only [hx]) 22).trans ?_) (by positivity)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hn3 : 2 * x ^ 3 + 1 ≤ (x ^ 5) ^ 3 := by
    have a1 := pow_le_pow_left₀ (by positivity) hX 3
    have a2 : 1 ≤ x ^ 3 := one_le_pow₀ h1
    rw [mul_pow] at a1
    linarith only [a1, a2]
  have hfin : 4 * ((x ^ 5) ^ 200 * (x ^ 5) ^ 200 * x ^ e) ≤ x ^ e' := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 he)
    rw [pow_add, pow_add, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hy : 1 ≤ x ^ e := one_le_pow₀ h1
  have hX1 : 1 ≤ x ^ 5 := one_le_pow₀ h1
  have hp := aux_le_lem_962 (κ := κ) (h := h) (by linarith only [hX, hx]) (by positivity) hn3 (by linarith only [hX, hκ, hx])
    aux_sym_4786 h_step_47210 h_step_24673 hΛ (by linarith only [hh, hY])
  have hS := aux_le_lem_1041 hx hX h_step_47210 h_step_24673 hΛ hg hl
  replace hΛ := hΛ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (show 20 ≤ 200 by norm_num))
    (by linarith only [h_step_47210]))
  have hc : 1 ≤ (x ^ 5) ^ 200 := one_le_pow₀ hX1
  clear hg hY hn3 h_step_46660 hl hX hX1 hh
  generalize (x ^ 5) ^ 200 = c at hp hS hΛ hc hfin
  generalize x ^ e = y at hb hy hfin
  have hU : 0 ≤ H + m + τ := by linarith
  have hcU : c * (1 + (H + f - 1)) ≤ c * (H + m + τ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_25342 : 0 ≤ c * (H + m + τ) := mul_nonneg (by linarith) hU
  refine (aux_le_lem_2190 (T := T) hc hy hU ?_ (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))).trans
    (mul_le_mul_of_nonneg_right hfin hU)
  rcases hT with hT | hT
  · exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hy)
  · have aux_sym_8407 : B ≤ y := le_trans (by nlinarith only [hβ, hB]) hb
    have aux_sym_6691 := (mul_le_mul_of_nonneg_left (show g + l + f + m ≤ c * (H + m + τ) + (H + m + τ) by linarith)
      (show 0 ≤ β * (B + 1) by positivity)).trans (mul_le_mul_of_nonneg_right hb (by linarith))
    have aux_sym_5404 := mul_le_mul aux_sym_8407 (show τ ≤ H + m + τ by linarith) (by linarith) (by linarith)
    linarith

open AuxNs4750.AuxNs5662 in
theorem aux_lem_23149 (hC : numberFieldDef_30) (hSM : AuxNs1290) (hW : AuxNs166) : AuxNs1421 := by
  intro δ g n K _ _ i G H S aux_sym_8921 h_step_40749 hgn hH P hP hint j
  classical
  obtain ⟨hirr, Ω, _, _, x, y, hx, hxy, h_step_41509, h_step_38034, h_step_12109⟩ := h_step_40749
  obtain ⟨M, C, κ, a₀, hκ, ha₀, h_step_19756, h_step_2179, hgen, -, h_step_31441⟩ := hSM δ K i G H Ω x y aux_sym_8921 hH ⟨hirr, hx, hxy, h_step_41509⟩
  have h_step_6742 : {v : aux_sym_9762 Ω | 1 < v.1 C.t}.encard = n := by
    rw [← h_step_12109]
    refine congrArg _ (Set.ext fun v => ?_)
    have h_step_34571 : v.1 (κ : Ω) ≤ 1 := natCast_mem v.1.integer κ
    have hmul : v.1 y ≤ 1 → v.1 (κ * y) ≤ 1 := fun h => by rw [map_mul]; exact mul_le_one' h_step_34571 h
    simp only [Set.mem_setOf_eq, ← not_le, ← not_and_or, not_iff_not]
    refine ⟨fun h => ?_, fun h => h_step_2179 ▸ v.1.map_sub_le h.1 (hmul h.2)⟩
    have h1 := aux_le_lem_126 i v M.monic hgen.1 h
    rw [map_mul, v.2.2 _ ((map_ne_zero i).2 (by exact_mod_cast ha₀)), one_mul] at h1
    refine ⟨?_, h1⟩
    rw [show x = C.t + κ * y by rw [h_step_2179]; ring]
    exact v.1.map_add_le h (hmul h1)
  obtain ⟨A, hAs, h_step_31414⟩ := (aux_lem_19531 aux_lem_22259 aux_sym_4612 (aux_lem_18545 aux_sym_4612) aux_sym_5772 aux_sym_4433)
    K δ _ M i Ω C _ hgen
  set f : 𝓞 K →+* aux_sym_4014 := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  have h_step_29702 : M.Δ.map f ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).2 M.ne_zero
  have h_step_34360 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ (M.Δ.map f).roots.toFinset := by
    intro v b e h_step_18509 he
    have h0 := (aux_sym_5772 K δ _ M i Ω C _ v b e hgen h_step_18509 he).1
    simp only [aux_sym_42, eval₂_C, coe_eval₂RingHom] at h0
    rw [Multiset.mem_toFinset, mem_roots h_step_29702, IsRoot.def, eval_map]
    exact h0
  have h_step_43949 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
  have h_step_15706 : (M.Δ.map f).roots.toFinset.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le (f := f)).trans h_step_43949))
  obtain ⟨h_step_23302, l, hl, hnorm⟩ := AuxNs5172 Ω C g n _ _ h_step_38034 h_step_6742 hgn h_step_31414 h_step_34360
  have h_step_9379 : C.aux_sym_327 ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := h_step_23302.trans h_step_9379
  have hl' : l ≤ 2 * δ ^ 4 := hl.trans ((Nat.mul_le_mul h_step_15706 h_step_9379).trans_eq (by ring))
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', aux_sym_4336, h_step_41708, aux_sym_5102, aux_sym_2202⟩ := aux_lem_5368 K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C _ A hgen hAs hnm h_step_31414.1
  obtain ⟨h_step_15124, h_step_46238, aux_sym_1977, hat⟩ := aux_lem_24512 K i Ω C _ _ l G' (Nat.one_le_iff_ne_zero.2 (by positivity)) h_step_23302 aux_sym_4336
    h_step_31414.2.1 aux_sym_5102 hnorm
  have h_step_47028 := aux_le_lem_6085 M.monic M.sized.1 (h_step_31441 P hP)
  have h_step_40667 := aux_le_lem_2895 ha₀ h_step_19756 κ P j
  have aux_sym_2202 := aux_sym_2202 _ _ (h_step_31441 P hP)
  have ht₀ : ∀ v ∉ S, v.valuation K (P 0 - κ * P 1) ≤ 1 := fun v aux_sym_6589 => by
    refine (v.valuation K).map_sub_le (hint v aux_sym_6589 0) ?_
    rw [map_mul]
    exact mul_le_one' (natCast_mem (v.valuation K).integer κ) (hint v aux_sym_6589 1)
  obtain ⟨B, hB, h_step_31614⟩ := hC (aux_sym_1615 (2 * δ * (14 * δ ^ 8)) C.aux_sym_327) (by
    have : 0 < (2 * δ * (14 * δ ^ 8)) ^ 2 * C.aux_sym_327 ^ 5 := by positivity
    rw [aux_sym_1615, mul_assoc]
    omega)
  have hfe : 1 ≤ aux_sym_7889 K := aux_le_lem_6563
  have hft := le_of_number_field_lem_14 K
  have hT := fun s (hs : G'.eval₂ (MvPolynomial.eval ![1, P 0 - κ * P 1]) s = 0) =>
    hW _ _ l B K _ S s _ _ (mul_nonneg (Nat.cast_nonneg B) (by linarith)) (h_step_31614 K) h_step_15124 h_step_46238
      ((hat _ _).symm.trans hs) ht₀
  have hb : aux_sym_363 (2 * δ * (14 * δ ^ 8)) C.aux_sym_327 1 ^ 18 * ((B : ℝ) + 1) ≤ (δ : ℝ) ^ (379 + 41 * 2 ^ 406) := by
    have := (Nat.cast_le (α := ℝ)).2 (aux_le_lem_2604 hδ2 h_step_9379 hB)
    generalize 379 + 41 * 2 ^ 406 = e at this ⊢
    generalize 2 * δ * (14 * δ ^ 8) = a at this ⊢
    simpa [aux_sym_363] using this
  have hb1 : 1 ≤ aux_sym_363 (2 * δ * (14 * δ ^ 8)) C.aux_sym_327 1 ^ 18 := one_le_pow₀ (by
    have : 1 ≤ 30 * (2 * δ * (14 * δ ^ 8)) * C.aux_sym_327 ^ 2 * 1 := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold aux_sym_363
    exact_mod_cast this)
  have he : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ 406)) ≤ 2 ^ 420 := aux_le_lem_9289 rfl
  clear hB
  generalize 379 + 41 * 2 ^ 406 = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  generalize aux_sym_363 (2 * δ * (14 * δ ^ 8)) C.aux_sym_327 1 ^ 18 = β at hb hb1 hT
  push_cast at h_step_41708 h_step_47028
  refine aux_le_lem_2032 (by exact_mod_cast hδ2) ((aux_le_lem_1098 _).trans (hH 0)) hfe hft
    (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hb1 (Nat.cast_nonneg B)
    hb he (Nat.cast_le.2 hκ) ?_ (aux_le_lem_1098 _) rfl (aux_sym_1977.trans h_step_41708) h_step_47028 h_step_40667
    (aux_sym_2202.imp_right fun ⟨s, hs⟩ => hT s hs)
  exact (Real.log_le_sub_one_of_pos (Nat.cast_add_one_pos l)).trans
    ((add_sub_cancel_right _ _).trans_le (by exact_mod_cast hl'))

end aux_sym_5167.AuxNs4750.AuxNs3829
