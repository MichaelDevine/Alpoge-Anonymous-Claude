module
public import Proofs.Measure.MeasureZmodPrime143
public import Proofs.Measure.MeasureZmodNnrealLe10
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasurableMeasureIntegralEq47

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs105

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

section h_step_13228

theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun o ho => h o ho)

theorem aux_le_lem_9602 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B := by
  unfold aux_sym_297
  have : {o | A o ∨ B o} = {o | A o} ∪ {o | B o} := by ext; simp
  rw [this]
  exact measureReal_union_le _ _

theorem sum_le_lem_379 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i ∈ s, A i o) ≤ ∑ i ∈ s, aux_sym_297 (A i) := by
  unfold aux_sym_297
  have : {o | ∃ i ∈ s, A i o} = ⋃ i ∈ s, {o | A i o} := by ext; simp
  rw [this]
  exact measureReal_biUnion_finset_le _ _

end h_step_13228

section AuxNs4832

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ)

theorem zmod_eq_lem_115 {n : ℕ} [NeZero n] (s : ℤ) (h0 : 0 ≤ s) (h1 : s < n) (q : ℕ) :
    ((((s : ZMod n)).val : ℕ) : ZMod q) = ((s : ℤ) : ZMod q) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < n := by exact_mod_cast h1
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hk, Int.cast_natCast]

theorem zmod_lem_59 {N : σ → ℕ} [∀ α, NeZero (N α)] (v : ℤ) (z : Box N) (π : Pl)
    (h : auxDef_12370 e v z π = false) (q : ℕ) :
    ((((e.aux_sym_4519 v z (e.up π)).val : ℕ) : ZMod q)) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod q) := by
  rw [aux_sym_6449.zmod_eq_lem_116]
  have hw : 0 ≤ ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) ∧
      ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) < (N (e.up π) : ℤ) := by
    simp only [auxDef_12370, decide_eq_false_iff_not, not_or, not_lt, not_le] at h
    exact h
  have hcast : z (e.up π) + (((v * ((z (e.lo π)).val : ℤ) : ℤ)) : ZMod (N (e.up π))) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod (N (e.up π))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, zmod_eq_lem_115 _ hw.1 hw.2]

theorem aux_injective_lem_230 : Function.Injective e.up := by
  intro a b h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem aux_ne_lem_118 (π π' : Pl) : e.up π ≠ e.lo π' := by
  intro h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact absurd this.2 (by decide)

theorem zmod_lem_94 [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (m : ℕ) [NeZero m]
    (s : ZMod m) : AuxNs234 (fun E : σ → ZMod m => fun π => E (e.up π) + s * E (e.lo π)) := by
  classical
  let f : (σ → ZMod m) →+ (Pl → ZMod m) :=
    { toFun := fun E π => E (e.up π) + s * E (e.lo π)
      map_zero' := by funext π; simp
      map_add' := by intro E E'; funext π; simp only [Pi.add_apply]; ring }
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨fun α => if h : ∃ π, e.up π = α then t h.choose else 0, ?_⟩
    funext π
    have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
    have hch : hex.choose = π := aux_injective_lem_230 e hex.choose_spec
    have hlo : ¬ ∃ π', e.up π' = e.lo π := fun ⟨π', h⟩ => aux_ne_lem_118 e π' π h
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dif_pos hex, dif_neg hlo, mul_zero, add_zero, hch]
  exact aux_lem_30302 f hsurj

end AuxNs4832


section AuxNs1163

variable {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)

open Classical in
theorem zmod_card_le_lem_18 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (B : aux_sym_1797 → Box Q) (hB : AuxNs2909 B) (v : ℤ) {h_step_222 : ℝ}
    (h_step_34225 : 0 < h_step_222) (aux_sym_3898 : auxDef_2464 e Q (|v| * h_step_222) 1) {m : ℕ} [NeZero m] (E : σ → aux_sym_1797 → ZMod m) {τ : ℝ}
    (hE : AuxNs1163 τ E (fun α => aux_sym_1850 fun o => B o α)) :
    aux_sym_297 (fun o => (fun π => ((((zmodDef_281 e v B o π)).val : ℕ) : ZMod m)) ≠
             fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) ≤ Fintype.card Pl * (1 / h_step_222 + 2 * τ) := by
  have hsub : ∀ o, (fun π => ((((zmodDef_281 e v B o π)).val : ℕ) : ZMod m)) ≠
      (fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) →
      ∃ π ∈ Finset.univ, (auxDef_12370 e v (B o) π = true ∨
        (E (e.up π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.lo π)) o)) := by
    intro o aux_sym_8036
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    apply aux_sym_8036
    funext π
    obtain ⟨hw, hu, hl⟩ := aux_sym_3246 π (Finset.mem_univ _)
    have hw' : auxDef_12370 e v (B o) π = false := by simpa using hw
    show ((((e.aux_sym_4519 v (B o) (e.up π))).val : ℕ) : ZMod m) = _
    rw [zmod_lem_59 e v (B o) π hw' m, hu, hl]
    simp only [aux_sym_4713, aux_sym_1850]
    push_cast
    ring
  have hπ : ∀ π : Pl, aux_sym_297 (fun o => auxDef_12370 e v (B o) π = true ∨
      (E (e.up π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.lo π)) o)) ≤
        1 / h_step_222 + 2 * τ := by
    intro π
    have h1 := aux_le_lem_7149 e v hB h_step_34225 aux_sym_3898 π
    have h2 := hE.2 (e.up π)
    have h3 := hE.2 (e.lo π)
    have h4 := aux_le_lem_9602 (fun o => E (e.up π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.up π)) o)
      (fun o => E (e.lo π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.lo π)) o)
    have h5 := aux_le_lem_9602 (fun o => auxDef_12370 e v (B o) π = true)
      (fun o => E (e.up π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.lo π)) o)
    linarith
  calc _ ≤ _ := aux_le_lem_8408 hsub
    _ ≤ _ := sum_le_lem_379 _ _
    _ ≤ ∑ h_step_23829 : Pl, (1 / h_step_222 + 2 * τ) := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AuxNs1163

section Target

theorem zmod_of_prime_lem_3 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    (E₁ E₂ : aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (h₂ : AuxNs2909 E₂) (s : ZMod (P : ℕ))
    (hL : AuxNs2909 fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) :
    (w.core P).aux_decl_62 (zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ))))) =
      aux_sym_9505 (w.A.res P) fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := by
  have aux_sym_9320 : zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ)))) =
      zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (auxDef_5939 n 1) (fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) ⊞₂
        zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n 0 E₂ := rfl
  rw [aux_sym_9320, aux_eq_zero_lem_1251 (w.sys P h_step_7542) h₂, aux_sym_4274, aux_lem_7330 (w.sys P h_step_7542) w.aux_sym_545 le_rfl hL]
  have h_step_23599 : (aux_sym_27 (P : ℕ) n ∘ fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) =
      fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := funext fun o => eq_of_zmod_lem_193 _
  rw [h_step_23599, (w.core P).aux_eq_lem_12468 hL.1]

theorem zmod_finset_of_prime_lem_3 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    {Pl h_step_43816 σ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o α => E α o) (s : ZMod (P : ℕ)) {Γ : Type} (R : aux_sym_1797 → Γ)
    (hR : Loc R) :
    (w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 (E (e.up π))
        (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ))))) ⊞₂ aux_sym_9505 (w.core P).W' R) =
      aux_sym_9505 (w.A.res P) (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) ⊞₂
        aux_sym_9505 (w.A.res P) R := by
  classical
  have hΛ : AuxNs2909 (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    hE.comp (zmod_lem_94 e _ _)
  have h_step_22783 : ∀ π, AuxNs2909 (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    fun π => aux_lem_23252 (E := fun π o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) hΛ π
  rw [(w.core P).aux_eq_lem_1073, (w.core P).aux_eq_lem_12468 hR, aux_sym_9833.Core.eq_of_finset_lem_235]
  congr 1
  have h_step_55675 : (fun π => (w.core P).aux_decl_62 (zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 (E (e.up π))
      (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ)))))) =
      fun π => aux_sym_9505 (w.A.res P) (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    funext fun π => zmod_of_prime_lem_3 w P h_step_7542 n _ _ (aux_lem_23252 hE (e.lo π)) s (h_step_22783 π)
  rw [h_step_55675]
  have h1 := aux_sym_9833.aux_eq_lem_4154 (w.A.res P) (aux_lem_722 hΛ) (fun π => (h_step_22783 π).1)
  simpa [aux_sym_9833.aux_sym_4646] using h1

end Target


section h_step_16671

variable {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ)

theorem eq_of_zmod_lem_19 {q : σ → ℕ} [∀ α, NeZero (q α)] (t : ∀ π, ZMod (q (e.up π))) : ∃ b : Box q, ∀ π, b (e.up π) = t π := by
  classical
  refine ⟨fun α => if h : ∃ π, e.up π = α then ((t h.choose).val : ZMod (q α)) else 0, fun π => ?_⟩
  have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
  have key : ∀ π' : Pl, π' = π → ((t π').val : ZMod (q (e.up π))) = t π := by
    rintro π' rfl
    exact ZMod.natCast_zmod_val _
  simp only
  rw [dif_pos hex]
  exact key _ (aux_injective_lem_230 e hex.choose_spec)

theorem zmod_lem_17 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    AuxNs234 (fun p : Box Q × Box N => ((fun π => p.1 (e.up π) : ∀ π, ZMod (Q (e.up π))),
      (fun π => p.2 (e.up π) : ∀ π, ZMod (N (e.up π))))) := by
  classical
  let f : Box Q × Box N →+ (∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))) :=
    { toFun := fun p => (fun π => p.1 (e.up π), fun π => p.2 (e.up π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨t₁, t₂⟩
    obtain ⟨b₁, h₁⟩ := eq_of_zmod_lem_19 e t₁
    obtain ⟨b₂, h₂⟩ := eq_of_zmod_lem_19 e t₂
    refine ⟨(b₁, b₂), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Prod.ext (funext h₁) (funext h₂)
  exact aux_lem_30302 f hsurj

end h_step_16671

section Num

theorem aux_le_lem_1023 {T : ℝ} (hT : 100 ≤ T) {c c₁ : ℕ} (hc : 8 * c₁ + 64 ≤ c) {τ₀ : ℝ} (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ 3 * T * (T ^ c)⁻¹) : τ₀ ≤ 1 / 2 ∧ aux_sym_2300 τ₀ (T ^ 2) ≤ 2 * (T ^ (c₁ + 4))⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_5406 : T ^ (4 * c₁ + 18) ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hsplit : T ^ (4 * c₁ + 18) = T * T * T ^ (4 * c₁ + 16) := by ring
  have hA : 0 < T ^ (4 * c₁ + 16) := by positivity
  have hb : 3 * T * (T ^ c)⁻¹ ≤ (T ^ (4 * c₁ + 16))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hA]
    have h3 : 3 * T * T ^ (4 * c₁ + 16) ≤ T * T * T ^ (4 * c₁ + 16) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA.le
    linarith
  have hA1 : (1 : ℝ) ≤ T ^ (4 * c₁ + 16) := one_le_pow₀ aux_sym_9572
  refine ⟨?_, ?_⟩
  · have : (T ^ (4 * c₁ + 16))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by nlinarith) (le_self_pow₀ aux_sym_9572 (by omega)))
    linarith
  · have he : (0 : ℝ) < (T ^ (c₁ + 2))⁻¹ := by positivity
    have he1 : (T ^ (c₁ + 2))⁻¹ ≤ 1 / T ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
    have aux_sym_10464 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
    have heq : ((T ^ (c₁ + 2))⁻¹ / T ^ 2) ^ 4 = (T ^ (4 * c₁ + 16))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    have h := aux_le_lem_6175 aux_sym_10464 he he1 h0 (by     rw [heq]; linarith)
    have heq2 : 2 * (T ^ (c₁ + 2))⁻¹ / T ^ 2 = 2 * (T ^ (c₁ + 4))⁻¹ := by
      rw [mul_div_assoc, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [heq2] at h
    exact h

end Num


section Final

theorem dist_le_lem_6 {K : Type} [Field K] (W : AuxStruct53 K) (x x' y : W.M.F) {b : ℝ}
    (h : dist x x' ≤ b) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ b := by
  have h1 := dist_lem_19 x y x' y
  rw [dist_self, add_zero] at h1
  exact h1.trans h

theorem le_of_log_lem_15 {T Θ q n : ℝ} (hT : 100 ≤ T) {c : ℕ} (hc : 64 ≤ c) (hn : 1 ≤ n) (hq : n * T ^ c ≤ q)
    (hΘ : Real.log q ≤ Θ) : 4 ≤ Θ := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_13241 : 0 < T ^ c := pow_pos aux_sym_4786 c
  have hq' : T ^ c ≤ q := le_trans (le_mul_of_one_le_left h_step_13241.le hn) hq
  have aux_sym_5417 : Real.log (T ^ c) ≤ Real.log q := Real.log_le_log h_step_13241 hq'
  rw [Real.log_pow] at aux_sym_5417
  have aux_sym_7560 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_step_24669 := Real.log_two_gt_d9
  have h_step_49275 : (64 : ℝ) ≤ c := by exact_mod_cast hc
  have h_step_10141 : (0.69 : ℝ) ≤ Real.log T := by linarith
  have : (64 : ℝ) * 0.69 ≤ (c : ℝ) * Real.log T := mul_le_mul h_step_49275 h_step_10141 (by norm_num) (by linarith)
  linarith

theorem aux_le_lem_1416 {s Θ x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : s = 0 ∨ 4 ≤ Θ) : s * (4 * x) ≤ s * Θ * x := by
  rcases h with h | h
  · simp [h]
  · have := mul_le_mul_of_nonneg_left h (mul_nonneg hs hx)
    nlinarith

theorem aux_le_lem_9194 {T s x Θ f₁ f₂ : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ T)
    (hA : s * (4 * x) ≤ s * Θ * x) (hf₁ : f₁ ≤ 2 * (T ^ (c₁ + 4))⁻¹) (hf₂ : f₂ ≤ 2 * (T ^ (c₁ + 4))⁻¹) :
    s * (4 * x + 4 / T ^ (c₁ + 2)) + (4 * f₁ + 2 * f₂) ≤ s * Θ * x + (T ^ c₁)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_39874 : s * (4 / T ^ (c₁ + 2)) ≤ T * (4 / T ^ (c₁ + 2)) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hu : 0 < (T ^ c₁)⁻¹ := by positivity
  have e2 : T * (4 / T ^ (c₁ + 2)) = 4 * ((T ^ c₁)⁻¹ * T⁻¹) := by
    rw [pow_add]; field_simp
  have aux_sym_755 : (T ^ (c₁ + 4))⁻¹ = (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ := by rw [pow_add, mul_inv]
  have hTi : T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_step_2192 : (T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num)))
  have aux_sym_5336 : (T ^ c₁)⁻¹ * T⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTi hu.le
  have aux_sym_5555 : (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left h_step_2192 hu.le
  have aux_sym_4200 : s * (4 * x + 4 / T ^ (c₁ + 2)) = s * (4 * x) + s * (4 / T ^ (c₁ + 2)) := mul_add _ _ _
  rw [aux_sym_755] at hf₁ hf₂
  linarith

end Final

end aux_sym_10207.AuxNs124.MeasureZmodNs105
