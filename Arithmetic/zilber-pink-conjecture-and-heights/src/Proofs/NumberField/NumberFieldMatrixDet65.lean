import Proofs.IntermediateField.IntermediateFieldNumberFieldPadic
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix NumberField
open E (AuxStruct297 AuxNs5436)
open aux_sym_2639 (aux_sym_10136 AuxNs104 AuxNs21 AuxNs3239 complexDef_399 auxDef_5201)
open W (auxDef_194)
theorem aux_lem_32749 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_1382] (aux_sym_775 : aux_sym_6671.aux_sym_6929.T.auxDef_4762) (h_step_43879 : auxDef_3310) (hF : auxDef_7921) : aux_sym_6671.aux_sym_6929.T.auxDef_773 := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := aux_sym_775 D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  have h_step_15227 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hT'.le
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.aux_sym_638.1.pt.2.1
  have hN : IsLeast {N | complexDef_399 i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have aux_sym_6804 : i.N ≠ 0 := hN.1.1.ne'
  have h_step_34942 : FiniteDimensional ℚ s.L := s.aux_sym_638.1.pt.2.2.1
  have h_step_31897 : FiniteDimensional ℚ s.L' := s.aux_sym_638.2.1.pt.2.2.1
  have aux_sym_8921 : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.aux_sym_638.2.2
  have h_step_12703 : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨h_step_17212, -, h_step_45536, h_step_23756, -⟩ := s.aux_sym_5284.1.mu
  let aux_sym_6058 : Finset aux_sym_7730 := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : aux_sym_7730, ∃ (v : aux_sym_360 l) (h x E F hw : aux_sym_3583 D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ aux_sym_6058 →
      (aux_sym_9261 D.L ℂ).det ≠ 0 ∧ aux_sym_4952 s.R (aux_sym_13 i.h_step_6848) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        aux_sym_6738 D.L v.toVal (aux_sym_13 i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ aux_sym_6058
    swap
    · exact ⟨(h_step_43879 l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨aux_sym_2961, aux_sym_7560⟩ := Finset.mem_filter.1 hl
    have h_step_8977 : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 aux_sym_2961)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => of_matrix_prime_lem hN l.2 h h_step_8977
    obtain ⟨m, j, k, hm, hint, h_step_34022⟩ := complex_exists_of_matrix_prime_lem hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (h_step_12703 j k)
    obtain ⟨v, aux_sym_6589⟩ := (h_step_43879 l).2.2 c (i.N.factorization l - 1) _ (poly_le_of_finrank_complex_lem h_step_34942 h_step_31897 aux_sym_8921 hz) hint h_step_34022
    rw [map_mul, complex_eq_of_prime_lem_10 v hm, one_mul, Nat.sub_add_cancel hA] at aux_sym_6589
    have hpd := s.pd v.toVal (by have := complex_eq_of_prime_lem_10 v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := complex_eq_of_prime_lem_6 v hq.ne'
    have aux_sym_6395 : (aux_sym_9261 D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have h_step_47822 : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have aux_sym_7858 : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have h_step_34892 : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ h_step_47822 (not_lt.1 hh) _
      rw [aux_sym_7858] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 aux_sym_7560
      linarith
    have hP := hC D.L D'.L ℂ (aux_sym_13 i.𝔱) (aux_sym_13 i.h_step_6848) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ h_step_17212 h_step_45536 h_step_23756 j k h_step_34892
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have aux_sym_4352 : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have aux_sym_755 : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) h_step_47822) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have aux_sym_10106 : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [aux_sym_755, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left aux_sym_6589 aux_sym_4352
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [aux_sym_7858, one_mul]
      exact le_of_mul_le_mul_right aux_sym_10106 hpos
    obtain ⟨c1, aux_sym_10146, a0, aux_sym_1197, aux_sym_5702⟩ := aux_le_lem_5029 l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨aux_sym_6395, htp, ⟨hcop, a0, ?_, hr0, c1, aux_sym_10146, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (aux_sym_1197.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : aux_sym_7730 → aux_sym_3583 D.n ℂ × aux_sym_3583 D.n ℂ × aux_sym_3583 D.n ℂ × aux_sym_3583 D.n ℂ × aux_sym_3583 D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have aux_sym_7917 : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ aux_sym_6058, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine prod_le_of_finset_lem_18 aux_sym_6804 hq.ne' aux_sym_6058 a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have aux_sym_2961 : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, aux_sym_6804⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨aux_sym_2961, not_le.1 hh⟩)
  rcases aux_sym_6058.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at aux_sym_7917
    exact aux_sym_7917.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, h_step_26346⟩ := card_prod_le_of_finset_lem_10 aux_sym_6058 ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have aux_sym_6395 := (hs l₀ hl₀).1
  have hsub : aux_sym_6058.image ty ⊆ aux_sym_6058.image h ×ˢ (aux_sym_6058.image x ×ˢ (aux_sym_6058.image E ×ˢ (aux_sym_6058.image F ×ˢ
      (aux_sym_6058.image hw ×ˢ aux_sym_6058.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have h_step_1316 : (aux_sym_6058.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(aux_sym_6058.image h)) aux_sym_6395 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.aux_sym_1289.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.aux_sym_7358 _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_step_36299 : (aux_sym_6058.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(aux_sym_6058.image x)) aux_sym_6395 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨aux_lem_29594 c2 (hs l hl).2.1.ty.aux_sym_1289.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.aux_sym_7358 _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_step_9403 : (aux_sym_6058.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(aux_sym_6058.image hw)) aux_sym_6395 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.aux_sym_7358 _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_step_51115 : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using le_of_submodule_lem_33 s.R)
  have hFE : (aux_sym_6058.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_step_51115
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have h_step_36822 : (aux_sym_6058.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_step_51115
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (aux_sym_6058.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul h_step_1316 (Nat.mul_le_mul h_step_36299 (Nat.mul_le_mul hFE (Nat.mul_le_mul h_step_36822
      (Nat.mul_le_mul h_step_9403 (card_le_of_finset_lem_32 _)))))
  have hmem : ∀ l ∈ aux_sym_6058.filter (fun l => ty l = ty l₀), l ∈ aux_sym_6058 ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨aux_sym_2961, aux_sym_7560⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at aux_sym_7560
    exact ⟨aux_sym_2961, aux_sym_7560.1, aux_sym_7560.2.2.2.2.1⟩
  let τ : aux_sym_5232 s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, aux_sym_6058.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨h_step_50404, hh, h_step_21191⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, aux_sym_9678⟩, -⟩ := hs l h_step_50404
      refine ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, ?_⟩
      rw [← hh, ← h_step_21191]
      exact aux_sym_9678⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ aux_sym_6058.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ aux_sym_6058.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ aux_sym_6058, l.1 ^ a l) ^ (8 * c ^ 2) := aux_sym_7917
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ aux_sym_6058.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact h_step_26346.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))
end aux_sym_6671.aux_sym_6929
