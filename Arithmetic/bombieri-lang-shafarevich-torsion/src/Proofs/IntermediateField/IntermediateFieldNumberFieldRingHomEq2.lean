import Proofs.Scheme.SchemeNumberFieldMvpoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2
import Proofs.MvPolynomial.MvpolyMatrixSumIff
import Proofs.MvPolynomial.MvpolyMatrixNormLe
import Proofs.Galois.GaloisIntermediateFieldNumberField
import Proofs.MvPolynomial.MvpolyMatrixCoprimeExists
import Proofs.Matrix.MatrixRingHomComplexEq7
import Proofs.Matrix.MatrixLinearMapRingHomEq5
import Proofs.Matrix.MatrixRingHomComplexEq4
import Proofs.MvPolynomial.MvpolyRingHomSubfieldEq

namespace AuxNs4304

open SchemeGaloisNs AuxNs2092.K aux_sym_1701

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem norm_eq_of_number_field_ring_hom_lem {p : ℕ} [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) {e : aux_sym_4014 →+* ℂ} (L : AuxStruct297)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : AuxNs181 L), (∀ z, σ (e z) = e (s.1 z)) → ringHomPrimeNormDef_7 ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ := aux_mem_lem_2754 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by simp
  rw [one_pow, pow_one] at hy
  have := aux_sym_2950.T.aux_lem_20802
  refine ⟨y, hy, AuxNs1944.AuxNs5077.aux_decl_929 L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := aux_eq_lem_4319 e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem AuxNs3983.aux_eq_lem_10483 (X : AuxNs3983 g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : aux_sym_9092 (Fin g)} (ha : m • a ∈ AuxStruct291 _)
    (hb : m • b ∈ AuxStruct291 _) : σ.1 (aux_sym_4578 X.Ω (aux_sym_152 a) / aux_sym_4578 X.Ω (aux_sym_152 b)) = aux_sym_4578 X.Ω (aux_sym_152 a) / aux_sym_4578 X.Ω (aux_sym_152 b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : auxDef_12758 X.lattice 2 0 := fun _ _ => ⟨0, by simp [aux_sym_4960]⟩
  obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_31 (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : aux_sym_9092 (Fin g)} (ha : m • a ∈ AuxStruct291 _) : σ.1 (aux_sym_4578 X.Ω (aux_sym_152 a)) = d * aux_sym_4578 X.Ω (aux_sym_152 a) := by
    obtain ⟨c, rfl⟩ := aux_sym_9917.aux_eq_lem_9315 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := aux_mem_lem_2785 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [aux_sym_167, aux_sym_79, sym, aux_eq_zero_lem_1114, aux_sym_6445.aux_eq_lem_5043, aux_eq_lem_14763, -nsmul_eq_mul] using aux_eq_lem_2603 (a' := c)
      ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem d (aux_lem_9695 even_two dual)) (hd 0 dual) n₀ mem (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          aux_eq_lem_4417 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem aux_eq_lem_15881 {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := aux_sym_2950.T.MvpolyMatrixNs24.aux_decl_365 (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem aux_lem_23498 (hr : 2 ≤ r) : numberFieldRingHomPrimeDef_6 r := fun K _ e g k X p _ ι nd aux_sym_4978 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ := not_forall.1 (mt (aux_eq_zero_lem_960 X.aux_sym_5808 X.aux_sym_5808.aux_sym_5811) fun z =>
    aux_ne_zero_lem_674 X.aux_sym_5808 one_ne_zero 0 (funext fun a => by simp [aux_sym_167, aux_sym_79, z]))
  obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_80 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) : ∃ (L : AuxStruct297) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ AuxStruct291 _ →
      ∃ y, e y = aux_sym_4578 X.Ω (aux_sym_152 a) / aux_sym_4578 X.Ω (aux_sym_152 a₀) ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set aux_sym_4014)) := IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : AuxStruct297) := ⟨⟩
    refine ⟨_, this, fun a j ha => norm_eq_of_number_field_ring_hom_lem ι _ fun σ s h f => X.aux_eq_lem_10483 (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by positivity)
      (fun y hy => aux_eq_lem_15881 A₀ (fix _ fun z hz => ?_) (aux_sym_4978 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (aux_mem_lem_2785 ha (dvd_mul_left _ _)) (aux_mem_lem_2785 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = aux_sym_4578 X.Ω (aux_sym_152 a) / aux_sym_4578 X.Ω (aux_sym_152 a₀) by
    obtain ⟨N, N₀, hN⟩ := aux_ne_zero_lem_80 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : aux_sym_4578 X.Ω (aux_sym_152 a) = aux_sym_4578 X.Ω (aux_sym_152 a₀) * e (θ a) := by rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  have aux_sym_2332 : AuxNs5024 r (fun t => ι (E t)) fun a => ι (θ a) :=
    AuxNs5024.aux_lem_51 e.injective ι c₀ (by simpa only [hE, ← value] using aux_lem_20576 X.aux_sym_5808 r₀)
  obtain ⟨a₁, z₁, top⟩ := aux_sym_2332.aux_decl_429 hr (aux_sym_9917.norm_eq_of_prime_lem_11 nd) (of_ring_hom_complex_lem_10 X.aux_sym_5808 hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (AuxNs4764.aux_sym_8326 ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) : (aux_sym_4578 X.Ω (aux_sym_152 a₁))⁻¹ * aux_sym_4578 X.Ω (aux_sym_152 a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(aux_sym_4578 X.Ω (aux_sym_152 a₁))⁻¹, ⟨(r : aux_sym_4014)⁻¹, aux_lem_19938.2 (by simp [aux_sym_9917.norm_eq_of_prime_lem_11 nd]), by simp⟩,
    fun t => ⟨E t, aux_lem_19938.2 (MvpolyMatrixNs8.norm_eq_lem_112 aux_sym_2332 t).le, hE t⟩, fun a => ⟨one_ne_zero, fun b => ⟨_, aux_lem_19938.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 r₀ hb
  have := congrArg norm (aux_sym_2332.aux_sym_5201 (a + aux_sym_9366 c) _ hc)
  rw [add_add_sub_cancel, norm_mul, MvpolyMatrixNs8.norm_eq_lem_112 aux_sym_2332, one_mul, eq] at this
  have one : ‖ι (θ (a + aux_sym_9366 c) / θ a₁)‖ = 1 := by rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + aux_sym_9366 c) / θ a₁)⁻¹, aux_lem_19938.2 ?_, by simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end AuxNs4304
