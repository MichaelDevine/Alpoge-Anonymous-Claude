import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe29
import Proofs.MvPolynomial.MvpolyPolyRingHom81

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
open NumberField aux_sym_6671.H.AuxNs6496 Classical
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m₀ : ℕ}

theorem aux_sym_8482 {n d A P : ℕ} {η : ℝ} (aux_sym_5940 : 0 ≤ η) (aux_sym_3199 : 2 ≤ P) (h : A = 2 * P * (n * d) + 1) :
    n * ((d : ℝ) * (η + 1) / A) ≤ (η / P + 1) / 2 := by
  have aux_sym_918 : (2 : ℝ) ≤ P := by exact_mod_cast aux_sym_3199
  have e : η / P * P = η := div_mul_cancel₀ _ (by linarith)
  have a := div_nonneg aux_sym_5940 P.cast_nonneg
  have b := mul_nonneg (n.cast_nonneg (α := ℝ)) d.cast_nonneg
  rw [← mul_div_assoc, div_le_iff₀ (by rw [h]; positivity), h]
  push_cast
  generalize η / P = q at e a
  subst e
  nlinarith [mul_nonneg b (show (0 : ℝ) ≤ P - 1 by linarith)]
def aux_sym_1756 (n d P : ℕ) : ℕ := 2 * P * (n * d) + 1
section
variable (loc : AuxNs488) (hB : aux_sym_9078.aux_sym_6091.auxDef_10264) (hH : aux_sym_9078.aux_sym_6091.finrankDef_7) (z : aux_sym_2361 C ζ) (aux_sym_1814 : auxDef_2716 C) (G : aux_sym_1905 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (aux_sym_3759 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ aux_decl_700 G.x) (aux_sym_6682 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ p₀))
  (E : aux_sym_6957 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z aux_sym_1814 aux_sym_3759 e0 hΨ aux_sym_6682 x0 n₀ hj E
theorem aux_sym_7970 (tow : ∀ a, ∃ t : Fin G.n → G.K, AuxNs1472 Ψ N e a t) : ∃ c : ℕ, ∀ y (k : AuxStruct297) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : aux_sym_4464 G.x →+* ℂ),
    C.AuxStruct101 k y → C.AuxNs211 k y η → auxDef_4041 D U y → D.AuxNs244 U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) < 1) →
    AuxStruct21 (aux_sym_995 C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl aux_sym_446 using aux_sym_5657 (m₀ := m₀) loc hB hH z aux_sym_1814 G aux_sym_3759 e0 hΨ aux_sym_6682 x0 n₀ hj E
  obtain ⟨a, a0, ho, -, aux_sym_4696⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have aux_sym_10624 : ∀ i, G.x i ∈ aux_sym_4464 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.aux_sym_5331 i
    have := mul_mem (aux_mem_lem_207 G.ξ (G.M : ℚ)⁻¹) (h ▸ aux_sym_8037 (aux_sym_4464 G.ξ) (aux_sym_1568 _) f : (G.M : G.K) * G.x i ∈ aux_sym_4464 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have aux_sym_3981 : ∀ b : F, b.1 ∈ aux_sym_4464 G.x ∧ b.1 ∈ aux_sym_4464 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨aux_mem_lem_2043 (hΨ _ h), aux_le_lem_10005 aux_sym_10624 (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.aux_sym_6480 o, aux_sym_1568 _ o⟩
  obtain ⟨M, M0, hM⟩ := lt_of_subring_finset_lem (ι := F) Finset.univ (aux_decl_700 G.ξ) fun b => aux_lt_lem_1052 (aux_sym_3981 b).2
  obtain ⟨q, Y, hq, aux_sym_638⟩ := aux_lem_12302 fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  have pd := (aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.mul (.const a)).mul (.const (Y ^ Fintype.card F))
  have aux_sym_6909 : ∀ {n d}, aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800 n → aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800 d → aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800 fun P => aux_sym_1756 (n P) (d P) P := fun n d =>
    (((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const 2).mul .aux_decl_6).mul (n.mul d)).add (.const 1)
  have aux_sym_2443 := aux_sym_6909 (.const Ψ.card) (pd.mul (.const g))
  have pr := aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const m).mul ((pr.mul (aux_sym_2443.add (.const 1))).mul ((pd.mul aux_sym_2443).mul (.const g)))).add (pd.mul aux_sym_2443)).add
    (pr.mul aux_sym_2443)).add (aux_sym_6909 (aux_sym_2443.pow Ψ.card) ((pd.mul aux_sym_2443).mul (.const g)))).add ((aux_sym_2443.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k η U N₀ v P s pt aux_sym_7472 hs aux_sym_5150 hpr aux_sym_3199 hk n0 hp h0 hQ => ?_⟩
  replace hc := (hc P aux_sym_3199).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := aux_sym_7472.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have aux_sym_5940 := hs.1
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace aux_sym_638 : ∀ b : F, q.eval₂ (aux_sym_1037 fun o : Option _ => o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := AuxNs991.aux_lem_18375 pt G.aux_sym_6480 (mul_mem (natCast_mem _ M) (aux_sym_3981 b).1) (aux_sym_638 b)
    rwa [funext hp, aux_lem_585 pt (natCast_mem _ M) (aux_sym_3981 b).1, aux_eq_lem_4] at this
  obtain ⟨k₀, _, l₀, aux_sym_10749, r₀⟩ := aux_sym_4696 k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := number_field_poly_le_of_mvpoly_lem k₀ hq.1 (Option.forall.2 ⟨aux_sym_10749, fun c => l₀ (aux_sym_7472.2.2.2 c c₀)⟩) aux_sym_638
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, aux_sym_4982, t0, t1, t2⟩ := aux_lem_484 hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : AuxStruct297) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ aux_sym_2850] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, aux_sym_8753⟩ := aux_sym_5102 hq (aux_sym_5940.trans l) t0 (aux_sym_638 ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have aux_sym_10939 : AuxNs677 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) aux_sym_5940, mul_nonneg M.cast_nonneg aux_sym_5940]
    exact ⟨i, fun k' _ le x e => aux_lem_17594 x (mul_mem (pow_mem (le (l₁ (l₀ aux_sym_4982))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) aux_sym_2850)
      ((u1.mul aux_sym_10939).mono u4) (by rw [e, mul_assoc]; exact aux_sym_8753.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have aux_sym_1305 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have aux_sym_8407 := aux_sym_8482 (n := Ψ.card) (d := d * g) aux_sym_5940 aux_sym_3199 (A := aux_sym_1756 _ _ P) rfl
  have aux_sym_2105 : 0 < aux_sym_1756 Ψ.card (d * g) P := Nat.succ_pos _
  generalize aux_sym_1756 Ψ.card (d * g) P = A at hc aux_sym_8407 aux_sym_2105
  have aux_sym_6691 := aux_sym_8482 (n := A ^ Ψ.card) (d := d * A * g) aux_sym_5940 aux_sym_3199 (A := aux_sym_1756 _ _ P) rfl
  have A1 : 0 < aux_sym_1756 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize aux_sym_1756 (A ^ Ψ.card) (d * A * g) P = A' at hc aux_sym_6691 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (AuxStruct21.aux_lem_284 (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => log_sum_le_of_prime_lem_3 (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    AuxStruct21.aux_lem_284 (fun p => ∃ ψ, aux_sym_4211 k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (AuxNs334 (fun ψ => aux_sym_4211 k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => aux_lem_12693 hB aux_sym_2105
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (aux_sym_1305 ψ)).trans (by simpa using aux_sym_8407)) fun s₂ _ h₂ => (AuxStruct21.card_of_finset_lem_3 (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => aux_sym_6486 (C.𝒯 3) (aux_sym_138 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using aux_sym_6691)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, aux_sym_8494⟩ := hQ p b
    have wp := (comap_iff_of_ring_hom_lem_22 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_step_31248, aux_sym_4537, aux_sym_9748⟩ := aux_sym_4795 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => aux_sym_9748 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (aux_iff_lem_131.1 (aux_iff_lem_1957.2 ⟨q, hq.1, aux_sym_638 ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨aux_sym_9078.aux_sym_6397.aux_lem_19358 O z.1, mem⟩))
      rwa [map_mul, aux_eq_lem_14526 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (aux_sym_1305 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, aux_sym_1305 ψ, pp, _, π, wp, h_step_31248, (hj ψ).trans_le (pow_le_pow_right_of_le_one' h_step_31248.le c)⟩⟩,
      pp, O, π, vp, aux_eq_lem_14526 O vp pp fun h => nd (h.mul_left _), (comap_iff_of_ring_hom_lem_22 _ O π).1 h_step_31248, mem, fun T h => (comap_lem_5 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (aux_sym_7472.2.2.2 c c₀))⟩ π).1 (aux_sym_4537 _ ((comap_iff_of_ring_hom_lem_22 _ O _).2 (aux_sym_8494 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, aux_sym_8248⟩ := tow (ex a)
    have := hc₁ t aux_sym_8248.2.1
    exact (aux_sym_446 t _ aux_sym_8248 y k₁ η U N₀ v s pt g _ A A' B aux_sym_7472.1 aux_sym_5940 aux_sym_5150 hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono aux_sym_5940 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

end aux_sym_6671.H.U
