import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs1713

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_lem_65 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff x).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := hm.symm
    _ ≤ O.valuation x := mul_le_of_le_one_right' a2

theorem aux_eq_lem_3829 {Y : AuxNs400 L K} {b : Fin (Y.M + 1)} {aux_sym_3143 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.aux_sym_7565 b)} (h_step_33471 : (aux_sym_3143 : Set K) = Y.aux_sym_5398 b c1)
    {α : Y.aux_sym_7565 b} (hα : α ∉ c1.asIdeal) : aux_sym_3143.valuation (α : K) = 1 := by
  refine aux_lem_65 (aux_ne_zero_lem_578 hα) ?_ ?_
  · rw [← SetLike.mem_coe, h_step_33471]; exact aux_mem_lem_2205 c1 α.2
  · rw [← SetLike.mem_coe, h_step_33471]; exact aux_mem_lem_290 hα

theorem aux_mem_lem_2577 {Y : AuxNs400 L K} {b : Fin (Y.M + 1)} {aux_sym_3143 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.aux_sym_7565 b)} (h_step_33471 : (aux_sym_3143 : Set K) = Y.aux_sym_5398 b c1)
    {α : Y.aux_sym_7565 b} (hlt : aux_sym_3143.valuation (α : K) < 1) : α ∈ c1.asIdeal := by
  by_contra hn
  rw [aux_eq_lem_3829 h_step_33471 hn] at hlt
  exact lt_irrefl _ hlt

theorem aux_lt_lem_228 {Y : AuxNs400 L K} {b : Fin (Y.M + 1)} {O aux_sym_3143 : ValuationSubring K}
    (h : ∀ a ∈ Y.aux_sym_7565 b, a ∈ O) {c1 : PrimeSpectrum (Y.aux_sym_7565 b)}
    (hc1 : c1.asIdeal ≤ (aux_decl_415 O h).asIdeal) (h_step_33471 : (aux_sym_3143 : Set K) = Y.aux_sym_5398 b c1)
    {x : K} (hx : x ∈ Y.aux_sym_5398 b (aux_decl_415 O h)) (hlt : aux_sym_3143.valuation x < 1) :
    O.valuation x < 1 := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs1 : aux_sym_3143.valuation (s : K) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← SetLike.mem_coe, h_step_33471]
    exact aux_mem_lem_2205 c1 s.2
  have h1 : aux_sym_3143.valuation (((⟨_, hsx⟩ : Y.aux_sym_7565 b)) : K) < 1 := by
    show aux_sym_3143.valuation ((s : K) * x) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left' hs1).trans_lt hlt
  have h2 : O.valuation ((s : K) * x) < 1 := hc1 (aux_mem_lem_2577 h_step_33471 h1)
  have hs' : ¬ O.valuation (s : K) < 1 := hs
  have aux_sym_6589 : O.valuation (s : K) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h _ s.2)) (not_lt.1 hs')
  rwa [map_mul, aux_sym_6589, one_mul] at h2

theorem mvpoly_poly_lem_13 {n : ℕ} (z : Fin n → K) (a : K) (P : MvPolynomial (Fin (n + 1)) L) :
    aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P) := by
  refine MvPolynomial.induction_on (motive := fun P => aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P)) P ?_ ?_ ?_
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem eval₂_mem (S : Subalgebra L K) {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ∈ S) {a : K}
    (ha : a ∈ S) (F : Polynomial (MvPolynomial (Fin n) L)) :
    Polynomial.eval₂ (aeval z).toRingHom a F ∈ S := by
  have hG : ∀ G : MvPolynomial (Fin n) L, aeval z G ∈ S := fun G => by
    refine MvPolynomial.induction_on (motive := fun G => aeval z G ∈ S) G ?_ ?_ ?_
    · intro r; rw [aeval_C]; exact S.algebraMap_mem r
    · intro p q hp hq; rw [map_add]; exact S.add_mem hp hq
    · intro p i hp; rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)
  have e : ∀ G : MvPolynomial (Fin n) L, (aeval z).toRingHom G = aeval z G := fun _ => rfl
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => ?_
  rw [e]
  exact S.mul_mem (hG _) (S.pow_mem ha _)

theorem mem_of_mvpoly_aeval_lem_3 {n : ℕ} {Y : AuxNs400 L K} {b : Fin (Y.M + 1)} {O aux_sym_3143 : ValuationSubring K}
    (h : ∀ a ∈ Y.aux_sym_7565 b, a ∈ O) {c1 : PrimeSpectrum (Y.aux_sym_7565 b)}
    (hc1 : c1.asIdeal ≤ (aux_decl_415 O h).asIdeal) (h_step_33471 : (aux_sym_3143 : Set K) = Y.aux_sym_5398 b c1)
    (z : Fin n → K) (h_step_31574 : AuxNs670 L O z) (hz : ∀ i, z i ∈ Y.aux_sym_5398 b (aux_decl_415 O h))
    (P : MvPolynomial (Fin (n + 1)) L) (hP : P ≠ 0) (a : Y.aux_sym_7565 b)
    (ha : a ∈ (aux_decl_415 O h).asIdeal)
    (hlt : aux_sym_3143.valuation (aeval (Fin.cons (a : K) z : Fin (n + 1) → K) P) < 1) :
    a ∈ c1.asIdeal := by
  by_contra hac
  have hva : aux_sym_3143.valuation (a : K) = 1 := aux_eq_lem_3829 h_step_33471 hac
  set Q := MvPolynomial.finSuccEquiv L n P with h_step_49587
  have h_step_17208 : Q ≠ 0 := by
    rw [h_step_49587]; exact (MvPolynomial.finSuccEquiv L n).injective.ne_iff' (map_zero _) |>.2 hP
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc0 : Q'.coeff 0 ≠ 0 := by
    have e := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at e
    rw [← e]
    exact mt Polynomial.trailingCoeff_eq_zero.1 h_step_17208
  set ψ := (aeval z : MvPolynomial (Fin n) L →ₐ[L] K).toRingHom
  have hloc : ∀ F, Polynomial.eval₂ ψ (a : K) F ∈ aux_decl_367 (aux_decl_415 O h) :=
    eval₂_mem _ z hz (aux_mem_lem_2205 _ a.2)
  have hR1 : aux_sym_3143.valuation (Polynomial.eval₂ ψ (a : K) Q') < 1 := by
    rw [mvpoly_poly_lem_13, ← h_step_49587, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul,
      map_pow, hva, one_pow, one_mul] at hlt
    exact hlt
  have h_step_2433 := aux_lt_lem_228 h hc1 h_step_33471 (hloc Q') hR1
  have hsplit := Polynomial.divX_mul_X_add Q'
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h_step_2433
  have h_step_1219 : O.valuation (ψ (Q'.coeff 0)) = 1 := h_step_31574 _ hc0
  have h_step_41736 : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX * (a : K)) <
      O.valuation (ψ (Q'.coeff 0)) := by
    rw [h_step_1219, map_mul]
    have hd : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (aux_subset_lem_157 O h (hloc _))
    exact (mul_le_of_le_one_left' hd).trans_lt ha
  rw [Valuation.map_add_eq_of_lt_right _ h_step_41736, h_step_1219] at h_step_2433
  exact lt_irrefl _ h_step_2433

end AuxNs1713

theorem AuxNs1713 : auxDef_8938 := by
  intro hSC h_step_44809 h_step_29959 L K _ _ _ _ Y p b O z hT hM hO h h_step_31574 hz
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h _ ((Y.aux_sym_7565 b).algebraMap_mem a)
  obtain _ | n := p
  · obtain ⟨P, i, -⟩ := h_step_29959 L K 0 O Fin.elim0 hT hO hL (fun i => i.elim0)
    exact i.elim0
  have aux_sym_9897 := hSC L K Y (n + 1) hT hM b
  have : Algebra.FiniteType L (Y.aux_sym_7565 b) := (Subalgebra.fg_iff_finiteType _).1 aux_sym_9897.1
  have : IsNoetherianRing (Y.aux_sym_7565 b) := Algebra.FiniteType.isNoetherianRing L _
  set c := aux_decl_415 O h with h_step_47321
  obtain ⟨a0, h_step_12399, ha0⟩ : ∃ a0 ∈ c.asIdeal, a0 ≠ 0 := by
    by_contra! aux_sym_3246
    refine hO (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨α, s, hα, hs, hs0, rfl⟩ := aux_lem_33464 Y b y
    refine aux_subset_lem_157 O h ⟨⟨s, hs⟩, fun hm => hs0 ?_, ?_⟩
    · exact congrArg Subtype.val (aux_sym_3246 _ hm)
    · show s * (α / s) ∈ Y.aux_sym_7565 b
      rwa [mul_div_cancel₀ _ hs0]
  have : Submodule.IsPrincipal (Ideal.span {a0}) := ⟨⟨a0, rfl⟩⟩
  obtain ⟨h_step_17152, aux_sym_2099, hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 h_step_12399)
  have hpr : h_step_17152.IsPrime := aux_sym_2099.1.1
  have h_step_13691 : h_step_17152.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ aux_sym_2099)
      (Order.one_le_iff_ne_zero.2 fun h0 => ha0 ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.1 h0
    have : a0 ∈ h_step_17152 := aux_sym_2099.1.2 (Ideal.subset_span rfl)
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  set c1 : PrimeSpectrum (Y.aux_sym_7565 b) := ⟨h_step_17152, hpr⟩
  obtain ⟨aux_sym_3143, aux_sym_2075, h_step_33471⟩ := h_step_44809 L K (n + 1) (Y.aux_sym_7565 b) aux_sym_9897 hT c1 h_step_13691
  have h_step_32425 : (aux_sym_3143 : Set K) = Y.aux_sym_5398 b c1 := h_step_33471
  have h_step_50983 : ∀ q : PrimeSpectrum (Y.aux_sym_7565 b), q.asIdeal ≤ c.asIdeal → ∀ i,
      z i ∈ Y.aux_sym_5398 b q := by
    intro q hq i
    obtain ⟨g, hg, k, hk, hkv, hzi⟩ := hz i
    have aux_sym_6142 : k ≠ 0 := by
      intro aux_sym_6142; rw [aux_sym_6142, map_zero] at hkv; exact zero_ne_one hkv
    refine ⟨⟨k, hk⟩, fun hm => ?_, ?_⟩
    · have : O.valuation k < 1 := hq hm
      rw [hkv] at this; exact lt_irrefl _ this
    · show k * z i ∈ Y.aux_sym_7565 b
      rwa [hzi, mul_div_cancel₀ _ aux_sym_6142]
  have h_step_39000 : c.asIdeal ≤ h_step_17152 := by
    intro a ha
    by_cases h_step_27332 : a = 0
    · rw [h_step_27332]; exact zero_mem _
    have hy : ∀ i, (Fin.cons (a : K) z : Fin (n + 1) → K) i ∈ aux_sym_3143 := by
      refine Fin.cases ?_ (fun j => ?_)
      · rw [Fin.cons_zero, ← SetLike.mem_coe, h_step_32425]; exact aux_mem_lem_2205 c1 a.2
      · rw [Fin.cons_succ, ← SetLike.mem_coe, h_step_32425]; exact h_step_50983 c1 hle j
    obtain ⟨P, i, hlt, aux_sym_2511⟩ := h_step_29959 L K (n + 1) aux_sym_3143 _ hT aux_sym_2075.2.1 aux_sym_2075.1 hy
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at aux_sym_2511
      exact zero_ne_one aux_sym_2511
    exact AuxNs1713.mem_of_mvpoly_aeval_lem_3 h (c1 := c1) hle h_step_32425 z h_step_31574 (h_step_50983 c le_rfl) P hP a ha hlt
  have h_step_12045 : c1 = c := PrimeSpectrum.ext (le_antisymm hle h_step_39000)
  rw [h_step_12045] at h_step_32425
  refine ⟨hO, b, c, Set.ext fun x =>
    ⟨fun hx => ?_, fun hx => aux_subset_lem_157 O h hx⟩⟩
  rw [← h_step_32425]
  by_contra hx1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (zero_mem aux_sym_3143)
  have hinv : x⁻¹ ∈ aux_sym_3143 := (aux_sym_3143.mem_or_inv_mem x).resolve_left hx1
  have h_step_13577 : aux_sym_3143.valuation x⁻¹ < 1 := by
    refine lt_of_le_of_ne ((aux_sym_3143.valuation_le_one_iff _).2 hinv) fun he => hx1 ?_
    rw [map_inv₀, inv_eq_one] at he
    exact (aux_sym_3143.valuation_le_one_iff _).1 he.le
  have hxl : x⁻¹ ∈ Y.aux_sym_5398 b c := by rw [← h_step_32425]; exact hinv
  have hlt := AuxNs1713.aux_lt_lem_228 h le_rfl h_step_32425 hxl h_step_13577
  have h_step_30374 : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 hx
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have := (mul_le_of_le_one_left' h_step_30374).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

end aux_sym_5167.AuxNs4562
