import Proofs.CoreArithmetic.CoreArithmeticNs2796CoreArithmeticPrime
import Proofs.CoreArithmetic.KCoreArithmeticEq

namespace CoreArithmeticNs2522

open Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790 PolynomialRingsNs410.PolynomialRingsNs458 Polynomial CoreArithmeticNs1650 CoreArithmeticNs1650.K CoreArithmeticNs1650.K.CoreArithmeticNs4008

theorem core_arithmetic_exists_of_prime_lem_12 {L : AlgClosureLoc10} [NumberField L] {e E g} (X : Ab L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_dvd_hyp_208 : 8 ∣ r) (u : ArtinGaloisNs636 ε fun b : MatrixLinearNs1568 (Fin g) r => X.θ (polynomialRingsDef_1072 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : PolynomialRingsStruct384 (Fin g) → F), CombinatoricsGraphNs470 E' θ' ∧
      CombinatoricsGraphNs422 2 θ' ∧ MatrixLinearGenNs E' ∧ ∀ τ q, q ≠ 0 → IsNormAbsPrimeLePred ε q τ.1 → core_arithmetic_prop_lem_394 X.Φ τ 32 → ∀ a a' : PolynomialRingsStruct384 (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, polynomialRingsDef_1212 4 E' θ' a b ^ q = c * polynomialRingsDef_1212 4 E' θ' a' b := by
  have h := core_arithmetic_prop_of_matrix_lem_116 X.finrankDef_12
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := CoreArithmeticNs2794.norm_iff_lem ε
  obtain ⟨m, ϑ, m0, hθ, core_arithmetic_ne_zero_lem_632⟩ := core_arithmetic_ne_zero_lem_60 hR hρ t h h_dvd_hyp_208 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_146 h s).le⟩
  have k := core_arithmetic_eq_lem_6714 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := norm_exists_lem_34 (F := F) t
  have s := k.coreArithmeticDef_62 t' h_dvd_hyp_208 r₀ core_arithmetic_ne_zero_lem_632
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : CombinatoricsGraphNs470 (fun s => ε (E s)) fun a => ε (ϑ a) := core_arithmetic_eq_lem_6714 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : MatrixLinearNs1568 (Fin g) 4, ε (ϑ (a + polynomialRingsDef_1072 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (X.finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) four_ne_zero (linear_recurrence_eq_of_computable_lem ((4 : ℚ)⁻¹ • a)))
    rw [CoreArithmeticNs896.core_arithmetic_eq_lem_1276 X.finrankDef_12, polynomialRingsDef_1212, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := core_arithmetic_prop_lem_1272 k t' s fun a => by
    obtain ⟨b, o⟩ := norm_eq_lem_352 k' two (norm_eq_lem_146 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.finrankDef_12.ex, CoreArithmeticNs1168.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : PolynomialRingsStruct384 (Fin g) → MatrixLinearNs1568 (Fin g) 4 → R,
      (∀ a b, polynomialRingsDef_1212 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, polynomialRingsDef_1212 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (4 • a)) * ϑ (4 • a + polynomialRingsDef_1072 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [polynomialRingsDef_1212, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := CoreArithmeticNs2796.core_arithmetic_eq_lem_2910 X fx u
  simp only [v]
  refine (core_arithmetic_exists_lem_558 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by simpa only [v] using core_arithmetic_exists_lem_62 k s' a)
    (by simpa only [v] using core_arithmetic_exists_lem_62 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : AlgClosureLoc10} [NumberField L] {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {g p : ℕ} (X : Ab L e E (Fin g)) [Fact p.Prime]
  {ε : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_dvd_hyp_208 : 8 ∣ r)
include t r₀ h_dvd_hyp_208

theorem core_arithmetic_prop_lem_1860 (u : ArtinGaloisNs636 ε fun b : MatrixLinearNs1568 (Fin g) r => X.θ (polynomialRingsDef_1072 b)) {τ} (f : IsNormAbsPrimeLePred ε 1 τ.1)
    (fx : core_arithmetic_prop_lem_394 X.Φ τ 32) {N} (n : ¬ p ∣ N) : core_arithmetic_prop_lem_394 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := core_arithmetic_exists_of_prime_lem_12 X t r₀ h_dvd_hyp_208 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (CoreArithmeticNs4008.inj h (norm_exists_lem_34 t) s prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b => (pow_one _).symm.trans (w b))).symm

theorem core_arithmetic_eq_lem_11822 (u : ∀ τ : CoreArithmeticNs92 L, IsNormAbsPrimeLePred ε 1 τ.1 → ∀ j, core_arithmetic_prop_lem_394 X.Φ τ (2 ^ j)) :
    ArtinGaloisNs636 ε fun b : MatrixLinearNs1568 (Fin g) r => X.θ (polynomialRingsDef_1072 b) := fun c => by
  obtain ⟨a, -, z, m⟩ := norm_exists_of_prime_lem_10 X.IsIntegralExistsPred X.finrankDef_12 (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (polynomialRingsDef_1072 c)).2
  obtain ⟨d, hd⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 r₀ (c := polynomialRingsDef_1072 c + b) (by
    rw [smul_add]
    exact add_mem (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 r₀ c) (artin_galois_ne_zero_lem_182 (.trans (by decide) h_dvd_hyp_208) hb))
  have := (core_arithmetic_prop_of_matrix_lem_116 X.finrankDef_12).matrixDef_210.convex_measure_exists_lem_240 (polynomialRingsDef_1072 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul, norm_eq_lem_146 (core_arithmetic_prop_of_matrix_lem_116 X.finrankDef_12), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (artin_galois_ne_zero_lem_182 (by decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end CoreArithmeticNs2522
