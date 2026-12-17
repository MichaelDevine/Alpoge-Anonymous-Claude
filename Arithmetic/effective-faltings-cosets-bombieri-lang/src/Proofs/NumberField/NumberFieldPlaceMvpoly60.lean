module
public import Proofs.NumberField.NumberFieldPlaceMvpoly100
public import Proofs.NumberField.NumberFieldPlaceDerivationEq4
public import Proofs.Derivation.DerivationMvpolyPoly41
public import Proofs.NumberField.NumberFieldPlaceLogLe3
public import Proofs.NumberField.NumberFieldPlaceIdealNeZero2
public import Proofs.NumberField.NumberFieldPlaceFinrankLe38
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq30
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial IsDedekindDomain aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs5603 AuxNs3816

namespace AuxNs3816

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem aux_lem_21531 (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (hΦ : Φ.AuxNs3915 g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) {u₀ : K} (h_step_22970 : aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) u₀)
    (t : Fin (r + 2)) : aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (aux_sym_2772 ξ b β u₀ t) := by
  refine Fin.cases ?_ (fun l => ?_) t
  · simpa [aux_sym_2772] using h_step_22970
  · simpa [aux_sym_2772] using (aux_lem_15820 hL hG hΦ hb β l).2

private theorem log_le_lem_286 {x y C : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ C * y) (hC : 0 < C) :
    Real.log x ≤ Real.log C + Real.log y := by
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with hy' | hy'
    · exact hy'
    · rw [← hy', mul_zero] at h; linarith
  rw [← Real.log_mul hC.ne' hy'.ne']
  exact Real.log_le_log hx h

end AuxNs3816

set_option maxHeartbeats 1000000 in
theorem aux_lem_24544 : AuxNs3816 := by
  intro G G' aux_sym_5952 hT g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ F _ _ z hz a b
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hL : AuxNs32.AuxNs263 G := hT.1
  obtain ⟨s, hs⟩ := hΦ.2.2.2.1
  have aux_sym_6910 := sum_eq_lem_35 s Φ.e hs
  have hn : Φ.n ≤ g := by
    have h1 := Φ.independent.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    have := hΦ.2.1
    omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_step_12363 : ∀ {i : ℕ} {x : K}, i ≤ 99 → aux_sym_9536 (G^[i] g) (finsetDef_443 c U ξ T) x →
      x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) := fun hi hx => hz _ (aux_sym_10705 hx (aux_le_lem_10398 aux_sym_5952 hi g))
  have hg2 : g ≤ G^[2] g := aux_le_lem_5421 hG (i := 0) (by norm_num) le_rfl
  have h_step_52872 : ξ o = 1 := Φ.aux_sym_9201.2.1
  have h_step_6787 : ω.Λ o = ∅ := Φ.aux_sym_9201.1
  have h_step_49849 : z.val (ξ o) = 1 := by rw [h_step_52872, AuxNs5603.aux_lem_319]
  have h_step_54585 : ∀ j, algebraMap k K (c j) ∈ z.A := fun j => (h_step_12363 (i := 0) (by norm_num) (alg_hom_lem_79 hΦ j)).1
  have h_step_50307 : ∀ l, ξ l ∈ z.A := fun l => (h_step_12363 (i := 0) (by norm_num) (aux_lem_24770 hΦ l)).1
  have h_step_11615 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A := fun b l hb =>
    (h_step_12363 (i := 2) (by norm_num) (aux_lem_15820 hL hG hΦ hb (fun _ => false) l).1).1
  have h_step_46070 : ∀ u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K,
      (∀ b β, ξ b ≠ 0 → aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (u₀ b β)) →
      ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 → matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)) ∈ z.A := by
    intro u₀ h_step_22970 b β τ hb
    have h := aux_lem_5687 hL hG hΦ hg2 _ fun m => aux_lem_21531 hL hG hΦ hb β (h_step_22970 b β hb) (τ m)
    rw [← Function.iterate_add_apply] at h
    exact (h_step_12363 (by norm_num) h).1
  obtain ⟨h_step_19817, h_step_17621⟩ := card_le_lem_300 (G := G) hG hΦ
  haveI : Fintype (AuxNs1888 g Φ c U T) := Fintype.ofFinite _
  have h_step_290 : ∀ β : AuxNs1888 g Φ c U T, Φ.D β.1.2 β.1.1 / β.1.1 ∈ z.A := fun β =>
    (h_step_12363 (i := 3) (by norm_num) (aux_lem_20536 hL hG hΦ le_rfl β.2.1 β.1.2).2).1
  have h_step_33724 : ∀ β : AuxNs1888 g Φ c U T, z.val β.1.1 ≠ 0 := fun β =>
    (h_step_12363 (i := 0) (by norm_num) β.2.1).2 fun h => β.2.2 (by rw [h, map_zero])
  set src : Fin (r + 1) → (Fin (r + 1) → Bool) → Option (AuxNs1888 g Φ c U T) → K :=
    fun b β p => p.elim (aux_sym_2394 ξ b β o) fun p => p.1.1 with hsrc
  have h_step_24406 : ∀ b β p, ξ b ≠ 0 → aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (src b β p) := by
    intro b β p hb
    rcases p with _ | p
    · exact (aux_lem_15820 hL hG hΦ hb β o).2
    · exact aux_sym_10705 p.2.1 hg2
  set aux_sym_7116 : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (AuxNs1888 g Φ c U T) →
      Fin Φ.n → K := fun f m => aux_sym_2772 ξ f.1 f.2.1 (src f.1 f.2.1 f.2.2.2) (f.2.2.1 m) with h_step_52178
  have h_step_44259 : ∀ f, ξ f.1 ≠ 0 → ∀ m, aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (aux_sym_7116 f m) := fun f hb m =>
    aux_lem_21531 hL hG hΦ hb f.2.1 (h_step_24406 _ _ _ hb) _
  let Y := {f : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (AuxNs1888 g Φ c U T) //
    ξ f.1 ≠ 0 ∧ matrixDetDef_17 Φ (aux_sym_7116 f) ≠ 0}
  have h_step_27310 : Fintype.card Y ≤ G^[20] g := by
    refine (Fintype.card_subtype_le _).trans ?_
    have hP : Fintype.card (AuxNs1888 g Φ c U T) ≤ G^[3] g := by rw [← Nat.card_eq_fintype_card]; exact h_step_17621
    have h := aux_le_lem_7775 hG hr hn hP
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    calc _ = (r + 1) * 2 ^ (r + 1) * (r + 2) ^ Φ.n * (Fintype.card (AuxNs1888 g Φ c U T) + 1) := by ring
      _ ≤ _ := h
  have hyA : ∀ f : Y, ∀ m, z.val (aux_sym_7116 f.1 m) ≠ 0 := fun f m =>
    (h_step_12363 (i := 2) (by norm_num) (h_step_44259 f.1 f.2.1 m)).2 fun h0 => f.2.2 (by
      unfold matrixDetDef_17
      exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0])
  have h_step_34781 := finrank_alg_hom_le_of_number_field_lem_8 aux_sym_5952 hT hΦ (Y := Y) (fun f => aux_sym_7116 f.1) h_step_27310
    (fun f m => aux_sym_10705 (h_step_44259 f.1 f.2.1 m) (aux_le_lem_5421 hG (by norm_num) le_rfl))
    (fun f => f.2.2) z hz
  set ν : AbsoluteValue F ℝ → ℝ := fun w => prodDef_59 w fun j => z.val (algebraMap k K (c j)) with hν
  have h_step_31800 : ∀ w, 1 ≤ ν w := fun w => aux_le_lem_1348 w _
  have h_step_53496 : ∀ v : InfinitePlace F, ∃ f : Y,
      Real.log (v ((fun β : Option (AuxNs1888 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) ≤
        Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) + Real.log (v (z.val (matrixDetDef_17 Φ (aux_sym_7116 f.1)))) := by
    intro v
    have hK : 0 < (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n :=
      pow_pos (mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (by linarith [h_step_31800 v.1]) _)) _
    have key : ∀ (q : K) (p : Option (AuxNs1888 g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        AuxNs1237 Φ (aux_sym_357 s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ f : Y, v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n * v (z.val (matrixDetDef_17 Φ (aux_sym_7116 f.1))) := by
      intro q p J hq h_step_26342 aux_sym_2439
      obtain ⟨b', β', τ, hb', hle⟩ := of_number_field_place_lem_14 hρ Φ s c g hΦ.2.2.1 z h_step_54585 h_step_50307 h_step_11615 q _ J hq h_step_26342
        (h_step_46070 _ fun b β hb => h_step_24406 b β p hb) v
      have h_step_35628 : matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, AuxNs5603.aux_sym_290, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 aux_sym_2439)) hle
      exact ⟨⟨(b', β', τ, p), hb', h_step_35628⟩, hle⟩
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, aux_sym_8036⟩ := hc
      obtain ⟨f, hf⟩ := key _ (some β) _ (eq_of_sum_lem_23 hρ Φ (aux_sym_357 s) aux_sym_6910 β.1.1 β.1.2) (h_step_290 β) aux_sym_8036
      refine ⟨f, ?_⟩
      simp only [hβ, Option.elim]
      exact log_le_lem_286 (InfinitePlace.pos_iff.2 aux_sym_8036) (apply_nonneg v _) hf hK
    · have h_step_46413 : Real.log (v ((fun β : Option (AuxNs1888 g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h0]
      obtain ⟨f, hf⟩ := key 1 none Fin.succ (of_sum_lem_28 hρ Φ (aux_sym_357 s) aux_sym_6910 _) (one_mem _)
        (by rw [AuxNs5603.aux_lem_319]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [h_step_46413]
      rw [AuxNs5603.aux_lem_319, map_one] at hf
      have := log_le_lem_286 one_pos (apply_nonneg v _) hf hK
      rwa [Real.log_one] at this
  have aux_sym_6804 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have h_step_20472 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := aux_sym_6804 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  set aux_sym_5800 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_step_34767 : ∀ w : FinitePlace F, ∃ f : Y,
      Real.log (w ((fun β : Option (AuxNs1888 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) -
          (if ∃ t, w ((fun (β : Option (AuxNs1888 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1
            then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        Real.log (ν w.1 ^ (g * Φ.n)) + (Real.log (w (z.val (matrixDetDef_17 Φ (aux_sym_7116 f.1)))) -
          (if ∃ t, w (z.val (aux_sym_7116 f.1 t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if aux_sym_5800 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have hK : 0 < ν w.1 ^ (g * Φ.n) := pow_pos (by linarith [h_step_31800 w.1]) _
    have key : ∀ (q : K) (p : Option (AuxNs1888 g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        AuxNs1237 Φ (aux_sym_357 s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ (f : Y) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (aux_sym_7116 f.1 m)) ≠ 1 → w (z.val (src b' β' p)) ≠ 1 ∨ aux_sym_5800 w) ∧
          (∀ l, w (z.val (aux_sym_2394 ξ b' β' l)) ≠ 1 → aux_sym_5800 w) ∧
          Real.log (w (z.val q)) ≤ Real.log (ν w.1 ^ (g * Φ.n)) + Real.log (w (z.val (matrixDetDef_17 Φ (aux_sym_7116 f.1)))) := by
      intro q p J hq h_step_26342 aux_sym_2439
      obtain ⟨b', β', τ, hb', hle, hunit⟩ := of_number_field_place_lem_19 hρ Φ s c g hΦ.2.2.1 z h_step_54585 h_step_50307 h_step_11615 q _ J hq
        h_step_26342 (h_step_46070 _ fun b β hb => h_step_24406 b β p hb) w
      have h_step_20504 : 0 < w (z.val q) := FinitePlace.pos_iff.2 aux_sym_2439
      have h_step_35628 : matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, AuxNs5603.aux_sym_290, map_zero, mul_zero] at hle
        linarith
      refine ⟨⟨(b', β', τ, p), hb', h_step_35628⟩, b', β', fun m hm => ?_, hunit,
        log_le_lem_286 h_step_20504 (apply_nonneg w _) hle hK⟩
      rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
      · refine Or.inl ?_
        have hm' : w (z.val (aux_sym_2772 ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [aux_sym_2772] using hm'
      · refine Or.inr (hunit l ?_)
        have hm' : w (z.val (aux_sym_2772 ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [aux_sym_2772] using hm'
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, aux_sym_8036⟩ := hc
      obtain ⟨f, b', β', h_step_52623, -, aux_sym_5417⟩ :=
        key _ (some β) _ (eq_of_sum_lem_23 hρ Φ (aux_sym_357 s) aux_sym_6910 β.1.1 β.1.2) (h_step_290 β) aux_sym_8036
      refine ⟨f, ?_⟩
      have hp := h_step_20472 w (∃ t, w (z.val (aux_sym_7116 f.1 t)) ≠ 1) (∃ t : Unit, w (z.val β.1.1) ≠ 1) (aux_sym_5800 w)
        (fun ⟨m, hm⟩ => (h_step_52623 m hm).imp (fun h => ⟨(), h⟩) id)
      simp only [hβ, Option.elim]
      linarith
    · have h_step_46413 : Real.log (w ((fun β : Option (AuxNs1888 g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h0]
      obtain ⟨f, b', β', h_step_52623, h_step_29353, aux_sym_5417⟩ := key 1 none Fin.succ (of_sum_lem_28 hρ Φ (aux_sym_357 s) aux_sym_6910 _)
        (one_mem _) (by rw [AuxNs5603.aux_lem_319]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [AuxNs5603.aux_lem_319, map_one, Real.log_one] at aux_sym_5417
      have hp := h_step_20472 w (∃ t, w (z.val (aux_sym_7116 f.1 t)) ≠ 1) False (aux_sym_5800 w) (fun ⟨m, hm⟩ => by
        rcases h_step_52623 m hm with h | h
        · exact Or.inr (h_step_29353 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w ((fun (β : Option (AuxNs1888 g Φ c U T)) (_ : Unit) =>
          β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact aux_sym_6804 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [h_step_46413]
      linarith
  choose a' ha' using h_step_53496
  choose b' hb' using h_step_34767
  have h_step_32549 : ∀ (β : Option (AuxNs1888 g Φ c U T)) (t : Unit),
      (fun (β : Option (AuxNs1888 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) β t ≠ 0 := by
    rintro (_ | β) t
    · simp
    · simpa using h_step_33724 β
  have h_step_42928 : (Function.support fun w : FinitePlace F => Real.log (ν w.1)).Finite := by
    have hfin : (⋃ j, {w : FinitePlace F | 1 < w (z.val (algebraMap k K (c j)))}).Finite := by
      refine Set.finite_iUnion fun j => ?_
      by_cases hj : z.val (algebraMap k K (c j)) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (algebraMap k K (c j))) := hw
        rw [hj, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    by_contra hnot
    apply hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h1 : ν w.1 = 1 := Finset.prod_eq_one fun j _ => max_eq_left (hnot j)
    simp [h1]
  have h_step_25493 : (Function.support fun w : FinitePlace F => Real.log (ν w.1 ^ (g * Φ.n))).Finite :=
    h_step_42928.subset fun w hw h0 => hw (by
      show Real.log (ν w.1 ^ (g * Φ.n)) = 0
      rw [Real.log_pow, show Real.log (ν w.1) = 0 from h0, mul_zero])
  have h_step_41272 : {w | aux_sym_5800 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_step_6787
    rw [h_step_49849, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := place_ideal_le_of_number_field_lem_3
    (fun β : Option (AuxNs1888 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))
    (fun (β : Option (AuxNs1888 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b
    (fun f : Y => z.val (matrixDetDef_17 Φ (aux_sym_7116 f.1))) (fun f m => z.val (aux_sym_7116 f.1 m)) a' b' h_step_32549 hyA
    (fun v => Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n)) (fun w => Real.log (ν w.1 ^ (g * Φ.n)))
    h_step_25493 aux_sym_5800 h_step_41272 ha' (fun w => by convert hb' w)
  have h_step_41594 := h_step_34781 a' b'
  have aux_sym_7917 := AuxNs5524.place_ideal_le_of_number_field_lem_5 ω (fun l => z.val (ξ l)) o h_step_49849 h_step_6787 aux_sym_5800 fun w h => h
  have h_step_1230 : 0 ≤ ω.aux_sym_2182 (fun l => z.val (ξ l)) := by
    have h := AuxNs5524.place_ideal_le_of_number_field_lem_5 ω (fun l => z.val (ξ l)) o h_step_49849 h_step_6787 (fun _ => False)
      fun w h => h.elim
    simpa using h
  set C₀ : ℝ := Real.log ((r : ℝ) + 2) + g * Real.log 2 with hC₀
  have h_step_12338 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      (v.mult : ℝ) * (Φ.n * C₀) + (Φ.n * g) * ((v.mult : ℝ) * Real.log (ν v.1)) := by
    intro v
    have h_step_12390 : ν v.1 ≠ 0 := by linarith [h_step_31800 v.1]
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ h_step_12390), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, hC₀]
    ring
  have h_step_52409 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      finrank ℚ F * (Φ.n * C₀) + (Φ.n * g) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) := by
    rw [Finset.sum_congr rfl fun v _ => h_step_12338 v, Finset.sum_add_distrib, place_sum_lem_2, ← Finset.mul_sum]
  have h_step_33515 : ∑ᶠ w : FinitePlace F, Real.log (ν w.1 ^ (g * Φ.n)) =
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) := by
    simp_rw [Real.log_pow]
    rw [mul_finsum]
    push_cast
    rfl
  set Hc : ℝ := ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) with h_step_3871
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) + ∑ᶠ w : FinitePlace F, Real.log (ν w.1) =
      Hc := place_log_eq_of_number_field_lem_3 (F := F) fun j => z.val (algebraMap k K (c j))
  have h_step_30118 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h4 : (4 * (Φ.n * g) : ℝ) ≤ G' g := by
    exact_mod_cast (aux_le_lem_1416 hG hn).trans (aux_le_lem_10398 aux_sym_5952 (i := 5) (by norm_num) g)
  have h_step_47354 : (1 : ℝ) ≤ G' g := by
    have h : g ≤ G' g := aux_le_lem_10398 aux_sym_5952 (i := 0) (by norm_num) g
    have : 1 ≤ G' g := by omega
    exact_mod_cast this
  have aux_sym_8921 : (2 * (finrank ℚ F * (Φ.n * (g + 1 + g))) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast (aux_le_lem_5491 hG hn (d := finrank ℚ F)).trans
      (aux_le_lem_10398 aux_sym_5952 (i := 8) (by norm_num) _)
  have h_step_29006 : C₀ ≤ g + 1 + g := by
    have h1 : Real.log ((r : ℝ) + 2) ≤ r + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r + 2 by positivity); linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr' : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
    have h3 : (g : ℝ) * Real.log 2 ≤ g := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    rw [hC₀]; linarith
  have aux_sym_9303 := log_le_lem_414 F
  have h_step_21744 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ G' (g + finrank ℚ F) / 2 * (1 + Real.log |(discr F : ℝ)|) := by
    have aux_sym_9176 : 0 ≤ C₀ := by
      rw [hC₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ r + 2 by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have e1 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ finrank ℚ F * (Φ.n * (g + 1 + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left h_step_29006 (Nat.cast_nonneg _)
    have e2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith
  have h_step_45098 : (Φ.n * g : ℝ) * Hc ≤ G' g / 4 * Hc := by
    apply mul_le_mul_of_nonneg_right _ h_step_30118
    linarith
  have h_step_37737 : ω.aux_sym_2182 (fun l => z.val (ξ l)) ≤ G' g * ω.aux_sym_2182 (fun l => z.val (ξ l)) := by
    nlinarith
  have h_step_43943 : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  unfold AuxNs3590.numberFieldMvpolyFinrankDef_63
  rw [h_step_52409, h_step_33515] at hcmp
  have h_step_14397 : (Φ.n * g : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) = (Φ.n * g) * Hc := by
    rw [← hsum]; ring
  nlinarith


end AuxNs3019.AuxNs3294
