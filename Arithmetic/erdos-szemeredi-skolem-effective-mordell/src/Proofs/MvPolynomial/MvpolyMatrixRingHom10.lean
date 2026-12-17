import Proofs.MvPolynomial.MvpolyMatrixCoprime
import Proofs.Measure.MeasureNumberFieldMvpolyIff

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private def aux_decl_96 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) := (l.1, (n : ℤ) • l.2)

private theorem aux_eq_lem_7094 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : aux_decl_96 n (l + m) = aux_decl_96 n l + aux_decl_96 n m :=
  Prod.ext rfl (smul_add _ _ _)

private theorem aux_eq_lem_8933 (e : ℤ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : aux_decl_96 n (e • l) = e • aux_decl_96 n l :=
  Prod.ext rfl (smul_comm (n : ℤ) e l.2)

private theorem eq_of_complex_lem_910 (z : Fin g → ℂ) (c : aux_sym_10374 g M) :
    matrixComplexDef_127 M n Ω z c = matrixComplexDef_56 M Ω z (aux_decl_96 n (aux_sym_6445.up c)) :=
  congrArg (matrixComplexDef_56 M Ω z) (Prod.ext rfl (funext fun j => Nat.cast_mul n (c.2 j)))

private theorem eq_of_complex_lem_678 (hM : M ≠ 0) (h : aux_sym_4990 Ω) (z : Fin g → ℂ) (m : Fin g → ℤ)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixComplexDef_56 M Ω (z + aux_sym_5201 Ω (aux_decl_185 M ((M : ℤ) • (0, (M : ℤ) • m)))) l = matrixComplexDef_56 M Ω z l := by
  have e : aux_sym_822 (aux_decl_185 M ((M : ℤ) • ((0 : Fin g → ℤ), (M : ℤ) • m))).1 = 0 := by
    funext j
    simp [aux_sym_822, aux_decl_185, aux_sym_5846]
  rw [of_complex_lem_581 h, eq_of_complex_lem_622 hM, e, dotProduct_smul, smul_eq_mul, ← mul_assoc (M : ℤ), ← sq,
    _root_.zpow_mul _ _ (l.1 ⬝ᵥ m), ← Nat.cast_pow (α := ℤ), (aux_lem_15304 hM).zpow_eq_one]
  simp [aux_sym_6445.aux_eq_lem_5043]

private theorem eval_eq_zero_of_mvpoly_coprime_lem (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (hn : n.Coprime (M * k)) (h : aux_sym_4990 Ω)
    {G : MvPolynomial (aux_sym_10374 g M) ℂ} (hG : G.IsHomogeneous k)
    (e : ∀ a, eval (matrixComplexDef_127 M n Ω (aux_sym_5201 Ω (aux_decl_185 (M * k) (aux_decl_96 n a)))) G = 0) (z : Fin g → ℂ) :
    eval (matrixComplexDef_127 M n Ω z) G = 0 := by
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)
  have hn' := hn.coprime_mul_right_right
  obtain ⟨σ, ε, -, -, -, hσ⟩ := aux_lem_25526 (g := g) hM h₄ hn'
  have key (a) : ∃ d : ℂ, d ≠ 0 ∧ eval (matrixComplexDef_127 M n Ω (aux_sym_5201 Ω a)) G =
      d * eval (fun c => ε c * complexDef_561 (σ c) * aux_sym_296 M Ω a (σ c)) G := by
    obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_57 (M := M) h a
    refine ⟨_, pow_ne_zero k d₀, Eq.trans (congrArg (eval · G) (funext fun c => ?_))
      (eval_eq_lem_43 hG d _)⟩
    rw [hσ _ _ _ h, hd, Pi.smul_apply, smul_eq_mul]
    ring
  have zero : (fun a => eval (fun c => ε c * complexDef_561 (σ c) * aux_sym_296 M Ω a (σ c)) G) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (AuxNs6166.eval (w := 1) (fun c => (AuxNs6166.const (ε c * complexDef_561 (σ c))).mul
      (aux_lem_24613 h h₂ (σ c))) hG).aux_ne_zero_lem_225 h h₂ (mul_ne_zero hM hk) dvd_rfl o
    obtain ⟨d, d₀, hd⟩ := key (aux_decl_185 (M * k) l)
    refine mul_ne_zero d₀ hl (hd.symm.trans ?_)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (hn.mul_right hn')
    have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e₁ : aux_decl_185 (M * k) l =
        aux_decl_185 (M * k) (aux_decl_96 n (l.1, u • l.2)) + aux_decl_185 M ((M : ℤ) • (0, (M : ℤ) • v • l.2)) := by
      have e₂ : (u : ℝ) * n + v * (M * k * M) = 1 := by exact_mod_cast huv
      ext j
      · simp [aux_decl_185, aux_sym_5846, aux_decl_96]
      · simp only [aux_decl_185, aux_sym_5846, aux_decl_96, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        linear_combination -(l.2 j : ℝ) * e₂
    rw [e₁, aux_eq_lem_8190, ← e (l.1, u • l.2)]
    exact congrArg (eval · G) (funext fun c => eq_of_complex_lem_678 hM h _ _ _)
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, -, hd⟩ := key a
  rw [hP, hd, congrFun zero a, Pi.zero_apply, mul_zero]

theorem mvpoly_ring_hom_iff_lem_4 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (ζ : K) (y : aux_sym_10374 g (M * k) → K) :
    ∃ x : (Fin g → ℤ) × (Fin g → ℤ) → aux_sym_10374 g M → K, ∀ (s : K →+* ℂ) (n : ℕ) Ω, n.Coprime (M * k) →
      s ζ = ex (2 / (M * k : ℕ) ^ 2) ^ n → aux_sym_4990 Ω → AuxNs352 s y (matrixComplexDef_127 (M * k) n Ω 0) →
        AuxNs352 s (x 0) (matrixComplexDef_127 M n Ω 0) ∧ ∀ G : MvPolynomial (aux_sym_10374 g M) ℂ, G.IsHomogeneous k →
          ((∀ z, eval (matrixComplexDef_127 M n Ω z) G = 0) ↔ ∀ a, eval (s ∘ x a) G = 0) := by
  have N₀ := mul_ne_zero hM hk
  have := NeZero.mk N₀
  choose r hr using aux_sym_6445.aux_sym_27 (n := Fin g) (m := M * k)
  choose m hm using fun l => hr l 0
  replace hm (l) : l = aux_sym_6445.up (r l) + ((M * k : ℕ) : ℤ) • m l := by
    simpa only [show aux_sym_6445.up (0 : aux_sym_6119 (Fin g) (M * k)) = 0 from rfl, zero_add] using hm l
  let Y (l) : K := ζ ^ (((M * k : ℕ) : ℤ) * ((aux_sym_6445.up (r l)).1 ⬝ᵥ (m l).2)) * y (r l)
  refine ⟨fun a c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (aux_sym_6445.up c).2)) * Y ((k : ℤ) • aux_sym_6445.up c + a), ?_⟩
  rintro s n Ω hn hζ h ⟨κ, aux_sym_6518, hκ⟩
  have hz (e : ℤ) : s (ζ ^ e) = ex (2 / (M * k : ℕ) ^ 2) ^ (n * e) := by
    rw [map_zpow₀, hζ, _root_.zpow_mul, zpow_natCast]
  have hY (l) : matrixComplexDef_56 (M * k) Ω 0 (aux_decl_96 n l) = κ * s (Y l) := by
    rw [hm l, aux_eq_lem_7094, aux_eq_lem_8933, eq_of_complex_lem_622 N₀, ← eq_of_complex_lem_910, hκ, ← hm l, map_mul, hz,
      mul_left_comm κ]
    simp only [aux_decl_96, dotProduct_smul, smul_eq_mul, mul_left_comm (n : ℤ), Pi.smul_apply, Function.comp_apply]
  have hx (a) : AuxNs352 s (fun c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (aux_sym_6445.up c).2)) * Y ((k : ℤ) • aux_sym_6445.up c + a))
      (matrixComplexDef_127 M n Ω (aux_sym_5201 Ω (aux_decl_185 (M * k) (aux_decl_96 n a)))) := by
    obtain ⟨u, hu⟩ : ∃ u, u = aux_decl_185 (M * k) (aux_decl_96 n a) := ⟨_, rfl⟩
    refine ⟨_, mul_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 (-(aux_sym_822 u.1 ⬝ᵥ (Ω *ᵥ aux_sym_822 u.1 + 2 • (0 + aux_sym_822 u.2))))) aux_sym_6518, funext fun c => ?_⟩
    rw [eq_of_complex_lem_910, ← eq_of_complex_lem_832 hk, ← zero_add (aux_sym_5201 Ω _), of_complex_lem_581 h, ← aux_eq_lem_8933,
      ← aux_eq_lem_7094, hY, Pi.smul_apply, Function.comp_apply, map_mul s (ζ ^ _) (Y _), hz, ← hu]
    simp only [aux_decl_96, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_neg]
    ring
  refine ⟨?_, fun G hG => ⟨fun e a => ?_, fun e => eval_eq_zero_of_mvpoly_coprime_lem hM h₄ hk hn h hG fun a => ?_⟩⟩
  · simpa [aux_decl_96, aux_decl_185, Prod.mk_zero_zero, aux_sym_6445.aux_eq_zero_lem_1117, aux_sym_5201,
      show aux_sym_822 (0 : Fin g → ℝ) = 0 from funext fun _ => Complex.ofReal_zero] using hx 0
  · obtain ⟨d, d₀, hd⟩ := hx a
    have := e (aux_sym_5201 Ω (aux_decl_185 (M * k) (aux_decl_96 n a)))
    rwa [hd, eval_eq_lem_43 hG, mul_eq_zero_iff_left (pow_ne_zero _ d₀)] at this
  · obtain ⟨d, -, hd⟩ := hx a
    rw [hd, eval_eq_lem_43 hG, e, mul_zero]

end AuxNs4304
