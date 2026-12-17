module
public import Proofs.Polynomial.PolyPowerSeriesMatrixMem3

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace AuxNs3512.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ} [Fact (1 < N)]

theorem aux_sym_5446 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans Fact.out).ne'
theorem mem_of_complex_lem_105 {z : ℂ} (h : z ∈ AuxNs345.aux_sym_540 N) : z ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ h
  rintro _ rfl
  refine aux_sym_1474 (n := N) (zero_lt_one.trans Fact.out).ne' ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp
theorem complex_mem_lem_6 (h : (6 * N : ℂ)⁻¹ ∈ O) : (2 : ℂ)⁻¹ ∈ O ∧ (3 : ℂ)⁻¹ ∈ O ∧ (N : ℂ)⁻¹ ∈ O := by
  have := aux_sym_5446 (N := N)
  refine ⟨?_, ?_, ?_⟩
  · convert mul_mem (natCast_mem O (3 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O (2 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O 6) h using 1; push_cast; field_simp
theorem of_zmod_complex_lem_2 (h : (6 * N : ℂ)⁻¹ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : Hom O N 1 (·.x N a) := by
  have := aux_sym_5446 (N := N)
  have : (π : ℂ) ≠ 0 := by simp
  refine ⟨_, mem_of_power_series_complex_lem ((AuxNs345.power_series_complex_of_zmod_lem N a ha).aux_lem_188 ((2 * π) ^ 2)⁻¹) fun n => ?_, funext fun P => ?_⟩
  · convert neg_mem (mul_mem (mul_mem (complex_mem_lem_6 h).1 h) (mem_of_complex_lem_105 (AuxNs345.power_series_complex_mem_of_zmod_lem_2 N a ha n))) using 1
    simp only [PowerSeries.coeff_C_mul]; field_simp; ring
  · simp only [aux_sym_2504.x, Pi.mul_apply, pow_one, aux_decl_88]; field_simp

theorem aux_decl_327 {β : Type} (Φ : SL(2, ℤ) → β) (h : ∀ g g', aux_sym_2829 (N := N) g = aux_sym_2829 g' → Φ g = Φ g')
    (T : SL(2, ℤ) → β → β) (e : ∀ g k, T k (Φ g) = Φ (g * k)) :
    ∃ s : Finset β, (∀ x, x ∈ s ↔ ∃ g, Φ g = x) ∧ ∀ k, Set.BijOn (T k) s s := by
  have f : (Set.range Φ).Finite := (Set.finite_range (Φ ∘ Function.invFun (aux_sym_2829 (N := N)))).subset (by
    rintro _ ⟨g, rfl⟩; exact ⟨aux_sym_2829 g, h _ _ (Function.invFun_eq ⟨g, rfl⟩)⟩)
  refine ⟨f.toFinset, fun x => f.mem_toFinset, fun k => ?_⟩
  rw [f.coe_toFinset]
  refine (f.surjOn_iff_bijOn_of_mapsTo (by rintro _ ⟨g, rfl⟩; exact ⟨_, (e g k).symm⟩)).1 ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g * k⁻¹, rfl⟩, by rw [e, inv_mul_cancel_right]⟩
theorem prod_eq_lem_50 {ι : Type} (s : Finset ι) (F : ι → aux_sym_2504 → ℂ) (P : aux_sym_2504) (n : ℕ) :
    (∏ i ∈ s, (X + C (F i))).coeff n P = (∏ i ∈ s, (X + C (F i P))).coeff n := by
  have := coeff_map (p := ∏ i ∈ s, (X + C (F i))) (Pi.evalRingHom (fun _ => ℂ) P) n
  simpa [Polynomial.map_prod] using this.symm
theorem mem_of_complex_lem_92 (Φ : SL(2, ℤ) → aux_sym_2504 → ℂ) (h : ∀ g g', aux_sym_2829 (N := N) g = aux_sym_2829 g' → Φ g = Φ g')
    (e : ∀ g k P, Φ g (aux_sym_47 k P) = Φ (g * k) P) (m : ∀ g, Φ g ∈ AuxNs4335 O N) {P : aux_sym_2504} (c : P.c₄ ∈ O) : Φ 1 P ∈ O := by
  obtain ⟨s, s1, s2⟩ := aux_decl_327 Φ h (fun k F => F ∘ aux_sym_47 k) fun g k => funext (e g k)
  refine neg_mem_iff.1 (mem_of_poly_complex_lem (q := ∏ F ∈ s, (X + C (F P))) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    (fun n => ?_) (by rw [eval_prod]; exact Finset.prod_eq_zero ((s1 _).2 ⟨1, rfl⟩) (by simp)))
  obtain ⟨H, hH⟩ := poly_aeval_eq_of_complex_lem_8 (Hom.aux_sym_5695 (O := O) (N := N) (k := 0) (by
    simpa using Hom.coeff (k := 0) (s := s) (F := fun F => F) (fun F hF => ⟨F, by
      obtain ⟨g, rfl⟩ := (s1 F).1 hF; exact m g, by simp⟩) n)) fun k P => by
    rw [prod_eq_lem_50, prod_eq_lem_50]
    exact congrArg (coeff · n) (Finset.prod_nbij _ (s2 k).1 (s2 k).2.1 (s2 k).2.2 fun _ _ => rfl)
  rw [← prod_eq_lem_50 s fun F => F, hH, aux_sym_3718, show P.c₄ ^ 3 = algebraMap O ℂ (⟨_, c⟩ ^ 3) from rfl, aeval_algebraMap_apply]
  exact Subtype.prop _
theorem aux_sym_4521 (h : (6 * N : ℂ)⁻¹ ∈ O) {P : aux_sym_2504} (c : P.c₄ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : P.x N a ∈ O := by
  have := mem_of_complex_lem_92 (N := N) (fun g P => P.x N (aux_sym_2829 g a) ^ 6) (fun g g' e => by rw [e])
    (fun g k P => by rw [eq_of_zmod_lem_252, eq_of_zmod_lem_192]) (fun g => Hom.aux_sym_5695 (k := 1) ((of_zmod_complex_lem_2 h (ne_zero_of_zmod_lem_3 g ha)).pow 6)) c
  rw [eq_of_zmod_lem_67] at this
  exact aux_sym_1474 (by norm_num) this
theorem of_zmod_complex_lem_5 (h : (6 * N : ℂ)⁻¹ ∈ O) {P : aux_sym_2504} (c : P.c₄ ∈ O) {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ -b) : P.x N a - P.x N b ∉ O.nonunits := by
  have W := AuxNs345.aux_lem_30211 aux_lem_5317 aux_lem_26786.1 N
  have := mem_of_complex_lem_92 (N := N) (fun g P => (P.x N (aux_sym_2829 g a) - P.x N (aux_sym_2829 g b))⁻¹ ^ 12) (fun g g' e => by rw [e])
    (fun g k P => by rw [eq_of_zmod_lem_252, eq_of_zmod_lem_252, eq_of_zmod_lem_192, eq_of_zmod_lem_192]) (fun g => by
      obtain ⟨-, m, A, β, β', aux_sym_8407, -, aux_sym_6691⟩ := W _ _ (ne_zero_of_zmod_lem_3 g ha) (ne_zero_of_zmod_lem_3 g hb) ((aux_injective_lem_69 g).ne h1)
        fun e => h2 (aux_injective_lem_69 g (e.trans (mulVec_neg _ _).symm))
      convert mul_mem (mem_of_complex_lem_21 (pow_mem (complex_mem_lem_6 h).2.2 m)) (mem_of_complex_lem_152 aux_sym_6691 fun n => mem_of_complex_lem_105 (aux_sym_8407 n).2) using 1
      funext P
      have := aux_sym_5446 (N := N)
      simp only [Pi.mul_apply, zmodComplexDef_13, aux_sym_2504.x, ← P.aux_sym_8326, ← sub_div, inv_div, div_pow, inv_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this), ← pow_mul]) c
  simp only [eq_of_zmod_lem_67] at this
  rw [O.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨by rw [aux_sym_2504.x, aux_sym_2504.x, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 ((W a b ha hb h1 h2).1 _)) (aux_sym_8046 P),
    aux_sym_1474 (by norm_num) this⟩

theorem aux_decl_321 : AuxNs163 := fun O N P hN h c a ha => by
  have : Fact (1 < N) := ⟨hN⟩
  exact ⟨aux_sym_4521 h c ha, fun b hb k => not_not.1 fun n => of_zmod_complex_lem_5 h c ha hb (not_or.1 n).1 (not_or.1 n).2 k⟩

def AuxStruct77 (P : aux_sym_2504) : Prop := P.c₄ ≠ 0 ∧ P.c₆ ≠ 0
variable (O) in
def aux_sym_7723 (θ : aux_sym_2504 → ℂ) : Subring (aux_sym_2504 → ℂ) := Subring.closure {F | (∃ c ∈ O, F = fun _ => c) ∨ F = aux_sym_2504.c₄ ∨ F = aux_sym_2504.c₆ ∨ F = θ}
variable {θ : aux_sym_2504 → ℂ}
theorem aux_sym_8748 {c : ℂ} (h : c ∈ O) : (fun _ => c) ∈ aux_sym_7723 O θ := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem aux_sym_3285 : aux_sym_2504.c₄ ∈ aux_sym_7723 O θ := Subring.subset_closure (.inr (.inl rfl))
theorem aux_sym_9028 : aux_sym_2504.c₆ ∈ aux_sym_7723 O θ := Subring.subset_closure (.inr (.inr (.inl rfl)))
theorem aux_mem_lem_397 : θ ∈ aux_sym_7723 O θ := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem aux_le_lem_7698 : aux_sym_7723 O 0 ≤ aux_sym_7723 O θ := Subring.closure_le.2 (by
  rintro _ (⟨c, h, rfl⟩ | rfl | rfl | rfl); exacts [aux_sym_8748 h, aux_sym_3285, aux_sym_9028, zero_mem _])
theorem eq_of_complex_lem_412 {k : ℕ} {F : aux_sym_2504 → ℂ} (h : Hom O N k F) (inv : ∀ g P, F (aux_sym_47 g P) = F P) :
    ∃ R ∈ aux_sym_7723 O 0, ∀ P, AuxStruct77 P → F P = R P := by
  obtain ⟨a, a', b, b', n, e1, e2, e⟩ : ∃ a a' b b' n, a + a' = 2 ∧ b + b' = 1 ∧ k + 2 * (a + 1) + 3 * (b + 1) = 6 * n :=
    ⟨(k + 2) % 3, 2 - (k + 2) % 3, (k + 1) % 2, 1 - (k + 1) % 2,
      (k + 2 * ((k + 2) % 3 + 1) + 3 * ((k + 1) % 2 + 1)) / 6, by omega, by omega, by omega⟩
  obtain ⟨H, hH⟩ := poly_aeval_eq_of_complex_lem_8 (Hom.aux_sym_5695 (e ▸ (h.mul (aux_lem_29171.pow (a + 1))).mul (aux_lem_10268.pow (b + 1))))
    fun g P => by simp only [Pi.mul_apply, Pi.pow_apply, inv, aux_eq_lem_3782, aux_eq_lem_8089]
  simp only [Pi.mul_apply, Pi.pow_apply] at hH
  have aux_sym_638 : ∀ (H : O[X]) (r : O), aeval (r : ℂ) H = 0 → X - C r ∣ H := fun H r e => dvd_iff_isRoot.2
    (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r H).symm.trans e))
  have pt : ∀ z, ∃ P : aux_sym_2504, aux_sym_10519 P.τ = z := fun z =>
    let ⟨τ, h⟩ := aux_lem_26786.1.1 z; let ⟨P, e⟩ := aux_eq_lem_2406 τ; ⟨P, e ▸ h⟩
  obtain ⟨H, rfl⟩ := aux_sym_638 H 0 (by
    obtain ⟨P, e⟩ := pt 0
    have := hH P
    rw [e, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((aux_sym_3718 P).symm.trans e)] at this
    simpa using this.symm)
  obtain ⟨H, rfl⟩ := aux_sym_638 H 1728 (by
    obtain ⟨P, e⟩ := pt 1728
    have := hH P
    rw [e, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((aux_eq_lem_540 P).symm.trans (sub_eq_zero.2 e))] at this
    change aeval (1728 : ℂ) H = 0
    simpa using this.symm)
  refine ⟨aux_sym_2504.c₄ ^ a' * aux_sym_2504.c₆ ^ b' * ∑ i ∈ Finset.range (H.natDegree + 1), (fun _ => (H.coeff i : ℂ)) * (aux_sym_2504.c₄ ^ 3) ^ i,
    mul_mem (mul_mem (pow_mem aux_sym_3285 _) (pow_mem aux_sym_9028 _))
      (sum_mem fun i _ => mul_mem (aux_sym_8748 (H.coeff i).2) (pow_mem (pow_mem aux_sym_3285 _) _)), fun P g => ?_⟩
  have := hH P
  simp only [map_mul, map_sub, aeval_X, map_zero, sub_zero, map_ofNat] at this
  rw [aux_eq_lem_540, aux_sym_3718, aeval_eq_sum_range] at this
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a + 1) g.1) (pow_ne_zero (b + 1) g.2)) ?_
  rw [← mul_assoc, this]
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [show P.c₆ ^ 2 = P.c₆ ^ b' * P.c₆ ^ (b + 1) by rw [← pow_add]; congr 1; omega]
  nth_rw 1 [show P.c₄ ^ 3 = P.c₄ ^ a' * P.c₄ ^ (a + 1) by rw [← pow_add]; congr 1; omega]
  simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply]
  ring

theorem aux_decl_125 {β : Type} [DecidableEq β] {s : Finset β} {T : SL(2, ℤ) → β → β} (hT : ∀ k, Set.BijOn (T k) s s) (t : β → aux_sym_2504 → ℂ)
    (t1 : ∀ x ∈ s, Hom O N 1 (t x)) (t2 : ∀ k x P, t x (aux_sym_47 k P) = t (T k x) P) {x₀ : β} (h0 : x₀ ∈ s) :
    (∃ (n : ℕ) (R : ℕ → aux_sym_2504 → ℂ), (∀ i, R i ∈ aux_sym_7723 O 0) ∧ ∀ P, AuxStruct77 P → ∀ z,
      ∏ x ∈ s, (z + t x P) = ∑ i ∈ Finset.range n, R i P * z ^ i) ∧
    ∀ r : β → aux_sym_2504 → ℂ, (∀ x ∈ s, r x ∈ AuxNs4335 O N) → (∀ k x P, r x (aux_sym_47 k P) = r (T k x) P) →
      ∃ S ∈ aux_sym_7723 O (t x₀), ∀ P, AuxStruct77 P → S P = r x₀ P * ∏ x ∈ s.erase x₀, (-t x₀ P + t x P) := by
  have key : ∀ q : (aux_sym_2504 → ℂ)[X], (∀ i, ∃ R ∈ aux_sym_7723 O 0, ∀ P, AuxStruct77 P → q.coeff i P = R P) →
      ∃ (n : ℕ) (R : ℕ → aux_sym_2504 → ℂ), (∀ i, R i ∈ aux_sym_7723 O 0) ∧ ∀ P, AuxStruct77 P → ∀ z,
        (q.map (Pi.evalRingHom (fun _ => ℂ) P)).eval z = ∑ i ∈ Finset.range n, R i P * z ^ i := fun q h => by
    choose R a b using h
    exact ⟨_, R, a, fun P g z => by
      rw [eval_map, eval₂_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [← b i P g]; rfl⟩
  constructor
  · simpa [Polynomial.map_prod, eval_prod] using key _ fun i => eq_of_complex_lem_412 (Hom.coeff t1 i) fun k P => by
      rw [prod_eq_lem_50, prod_eq_lem_50]
      exact congrArg (coeff · i) (Finset.prod_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun _ _ => by rw [t2])
  intro r r1 r2
  obtain ⟨n, R, a, b⟩ := key (∑ x ∈ s, C (r x) * ∏ y ∈ s.erase x, (X + C (t y))) fun i => by
    simp only [finsetSum_coeff, coeff_C_mul]
    refine eq_of_complex_lem_412 (k := 0 + 1 * (s.card - 1 - i)) (Hom.aux_sym_39 fun x hx => Hom.mul ⟨_, r1 x hx, by simp⟩
      (Finset.card_erase_of_mem hx ▸ Hom.coeff (fun y hy => t1 y (Finset.mem_of_mem_erase hy)) i)) fun k P => ?_
    simp only [Finset.sum_apply, Pi.mul_apply, prod_eq_lem_50, r2, t2]
    refine Finset.sum_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun x hx => ?_
    rw [← Finset.prod_image (f := fun y => X + C (t y P)) ((hT k).2.1.mono (Finset.erase_subset x s))]
    congr 4
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_erase, Finset.coe_erase,
      (hT k).2.1.image_sdiff_subset (Set.singleton_subset_iff.2 hx), (hT k).image_eq, Set.image_singleton]
  refine ⟨∑ i ∈ Finset.range n, R i * (-t x₀) ^ i, sum_mem fun i _ => mul_mem (aux_le_lem_7698 (a i))
    (pow_mem (neg_mem aux_mem_lem_397) _), fun P g => ?_⟩
  have := b P g (-t x₀ P)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, map_X, map_C,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C, Pi.evalRingHom_apply] at this
  rw [Finset.sum_eq_single_of_mem x₀ h0 fun x _ ne => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h0⟩) (neg_add_cancel _))] at this
  simpa using this.symm
end
end AuxNs3512.A
