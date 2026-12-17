import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.Cone

private lemma comap_iff_of_ring_hom_lem_11 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔ O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      simp only [map_zero, mul_zero] at hb ⊢
      exact ((map_eq_zero φ).1 hb.symm).symm
    · refine ⟨⟨x / y, ?_⟩, div_mul_cancel₀ x hy⟩
      rw [ValuationSubring.mem_comap, map_div₀, ← hb, mul_div_assoc, div_self ((map_ne_zero φ).2 hy), mul_one]
      exact b.2

private lemma comap_iff_of_ring_hom_lem_29 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x : K) : (O.comap φ).valuation x = 1 ↔ O.valuation (φ x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, ← map_one (O.comap φ).valuation, ← map_one O.valuation, ← map_one φ,
    comap_iff_of_ring_hom_lem_11, comap_iff_of_ring_hom_lem_11]

private lemma intermediate_field_lem_14 (Q : System) (hQ : Q.AuxNs263) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.aux_decl_954 x) (hgen : gen x = ⊤) {r : ℕ} (w : Fin r → K)
    (hw : insert 0 (Set.range w) = insert 0 (Set.range (Q.pow x))) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range w)) K := by
  set F := IntermediateField.adjoin ℚ (Set.range w)
  obtain ⟨-, hwt, -, -⟩ := hQ.point K x hx
  have hint : ∀ y ∈ Set.range x, IsIntegral F y := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : 0 < Q.wt p
    · have hmem : Q.pow x p ∈ F := by
        have h : Q.pow x p ∈ insert 0 (Set.range w) := hw ▸ Set.mem_insert_of_mem _ ⟨p, rfl⟩
        rcases h with h | ⟨q, hq⟩
        · rw [h]
          exact F.zero_mem
        · rw [← hq]
          exact IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩
      have hd : 0 < Q.W / (Q.wt p).toNat := by
        have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by exact_mod_cast hQ.weights.1) (hQ.weights.2.1 p hp.ne')
        exact Nat.div_pos (by omega) (by omega)
      refine IsIntegral.of_pow hd ?_
      have aux_sym_5406 : x p ^ (Q.W / (Q.wt p).toNat) = Q.pow x p := by simp [System.pow, hp]
      rw [aux_sym_5406]
      exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : F))
    · rcases hwt p (not_lt.1 hp) with h | ⟨-, h⟩ <;> rw [h]
      · exact isIntegral_zero
      · exact isIntegral_one
  have hfd := IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin F (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (IntermediateField.adjoin F (Set.range x)).restrictScalars ℚ := by
      rw [IntermediateField.restrictScalars_adjoin]
      have hle : gen x ≤ IntermediateField.adjoin ℚ ((F : Set K) ∪ Set.range x) :=
        IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
      exact hle (hgen ▸ IntermediateField.mem_top)
    exact hy
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma aux_le_lem_1909 {G : Type} [LinearOrderedCommGroupWithZero G] {α s s' t u v b B g : G}
    {m i d M : ℕ} (h₁ : α ^ m * s ≤ t) (h₂ : t ^ i * u * v ≤ s' ^ i * b ^ d * g ^ M) (h₃ : s' ≤ s) (h₄ : b ≤ B)
    (hs : s ≠ 0) : α ^ (m * i) * (u * v) ≤ B ^ d * g ^ M := by
  have hp : 0 < s ^ i := pow_pos (zero_lt_iff.2 hs) _
  rw [← mul_le_mul_iff_right₀ hp]
  calc s ^ i * (α ^ (m * i) * (u * v)) = (α ^ m * s) ^ i * u * v := by
        rw [pow_mul, mul_pow]
        simp only [mul_assoc, mul_left_comm]
    _ ≤ t ^ i * u * v := mul_le_mul' (mul_le_mul' (pow_le_pow_left' h₁ i) le_rfl) le_rfl
    _ ≤ s' ^ i * b ^ d * g ^ M := h₂
    _ ≤ s ^ i * (B ^ d * g ^ M) := by
        rw [← mul_assoc]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h₃ i) (pow_le_pow_left' h₄ d)) le_rfl


theorem aux_lem_15828 : auxDef_1076 := by
  intro hT Q hQ hW K L _ _ _ _ n c j e x D hn hx hgen hsplit hc
  obtain ⟨P, ⟨t, ht⟩, hP, hrange, aux_sym_1515⟩ := hW K L c x hx hgen hsplit hc
  have hfin := intermediate_field_lem_14 Q hQ x hx hgen (P.w 4) hrange
  obtain ⟨f, aux_sym_706, hf⟩ := hT ℚ K n Q.E (j * t) e P D hn hfin hP
  refine ⟨f, aux_sym_706, fun O hO => ?_⟩
  set φ := algebraMap K L with hφ
  have h_step_27837 : ∀ q : ℚ, algebraMap ℚ K q ∈ O.comap φ := fun q => by
    rw [ValuationSubring.mem_comap]
    simpa using hO q
  obtain ⟨u, hu, hbound⟩ := hf (O.comap φ) h_step_27837
  refine ⟨u, fun hg i => ?_, fun a ha B hB aux_sym_5406 p => ?_⟩
  · obtain ⟨l', hl'⟩ := (aux_sym_1515 O hO).2 hg
    exact (comap_iff_of_ring_hom_lem_29 φ O _).1
      (hu ⟨l', fun l => (comap_iff_of_ring_hom_lem_11 φ O _ _).2 (hl' l)⟩ i)
  obtain ⟨l₀, hl₀⟩ := hP.2.1 1
  haveI : Nonempty (Fin P.len) := ⟨l₀⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun l => O.valuation (φ (P.w 1 l))
  obtain ⟨q, hq⟩ := Finite.exists_max fun l => O.valuation (φ (P.w 4 l))
  set b : K := if O.valuation (φ (P.w 4 q)) ≤ 1 then 1 else P.w 4 q with hb
  have hb₁ : O.valuation (φ 1) ≤ O.valuation (φ b) := by
    rw [hb]
    split_ifs with h
    · exact le_rfl
    · rw [map_one, map_one]
      exact (not_le.1 h).le
  have h_step_11590 : ∀ l, O.valuation (φ (P.w 4 l)) ≤ O.valuation (φ b) := by
    intro l
    rw [hb]
    split_ifs with h
    · rw [map_one, map_one]
      exact (hq l).trans h
    · exact hq l
  have h_step_12549 : O.valuation (φ b) ≤ B := by
    rw [hb]
    split_ifs with h
    · rw [map_one, map_one]
      exact hB
    · have hmem : P.w 4 q ∈ insert 0 (Set.range (Q.pow x)) := hrange ▸ Set.mem_insert_of_mem _ ⟨q, rfl⟩
      rcases hmem with h0 | ⟨p', hp'⟩
      · rw [h0, map_zero, map_zero]
        exact zero_le
      · rw [← hp']
        exact aux_sym_5406 p'
  have hs₀ : O.valuation (φ (P.w 1 s)) ≠ 0 := by
    intro h
    have h' := hs l₀
    rw [h] at h'
    exact hl₀ ((map_eq_zero φ).1 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le)))
  obtain ⟨l, hl⟩ := (aux_sym_1515 O hO).1 a ha s
  have hmem : Q.pow x p ∈ insert 0 (Set.range (P.w 4)) := hrange ▸ Set.mem_insert_of_mem _ ⟨p, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', Q.pow x p ^ e * f = P.w 4 p' ^ e * f ∨ Q.pow x p ^ e = 0 := by
    rcases hmem with h0 | ⟨p', hp'⟩
    · rcases Nat.eq_zero_or_pos e with he | he
      · exact ⟨s, Or.inl (by simp [he])⟩
      · exact ⟨s, Or.inr (by rw [h0]; exact zero_pow he.ne')⟩
    · exact ⟨p', Or.inl (by rw [hp'])⟩
  rcases hp' with hp' | hp'
  swap
  · rw [hp', zero_mul, map_zero, mul_zero, map_zero]
    exact zero_le
  have hB' : 1 ≤ (O.comap φ).valuation b := by
    rw [← map_one (O.comap φ).valuation]
    exact (comap_iff_of_ring_hom_lem_11 φ O 1 b).2 hb₁
  obtain ⟨l', hl'⟩ := hbound _ hB' (fun r => (comap_iff_of_ring_hom_lem_11 φ O _ _).2 (h_step_11590 r)) l p'
  rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, comap_iff_of_ring_hom_lem_11] at hl'
  rw [hp', ht, show j * (P.m * t) = P.m * (j * t) by ring]
  rw [show j * t * P.m = P.m * (j * t) by ring] at hl'
  simp only [map_mul, map_pow] at hl' hl ⊢
  exact aux_le_lem_1909 hl hl' (hs l') h_step_12549 hs₀

end aux_sym_5167.aux_sym_7962.Cone
