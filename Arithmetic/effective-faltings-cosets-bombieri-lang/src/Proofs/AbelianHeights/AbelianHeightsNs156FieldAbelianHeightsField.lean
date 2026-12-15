module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff
public import Proofs.WittSubspace.CorollariesInfPlaceProd
public import Proofs.ArtinGalois.CorollariesDefsPrimeSpectrumIdeal

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

def AbelianHeightsFieldNs6 (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def AbelianHeightsFieldNs8 (g : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ g ∧ ∀ i, |f.coeff i| ≤ (g : ℤ)

def AbelianHeightsFieldNs2 (g : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ g ∧ (discr F).natAbs ≤ g

def AbelianHeightsFieldNs {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, AbelianHeightsFieldNs6 g t ∧ dist p q = t

section Field

variable {F : Type} [Field F] [NumberField F]

def MatrixLinearNs1500 (g : ℕ) (P : F[X]) : Prop := P.natDegree ≤ g ∧ ∀ k, ht (P.coeff k) ≤ g

def AbelianHeightsFieldNs4 (g : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  P.totalDegree ≤ g ∧ ∀ m, ht (P.coeff m) ≤ g

def IsPrimeSpectrumIdealNormIdealLtPred6 (P : F[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsPrimeSpectrumIdealNormIdealExistsPred44 (R : Finset F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

theorem MatrixLinearNs1500.mono {g g' : ℕ} {P : F[X]} (h : MatrixLinearNs1500 g P) (hg : g ≤ g') :
    MatrixLinearNs1500 g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem AbelianHeightsFieldNs4.mono {g g' : ℕ} {P : MvPolynomial (Fin 2) F} (h : AbelianHeightsFieldNs4 g P)
    (hg : g ≤ g') : AbelianHeightsFieldNs4 g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem AbelianHeightsFieldNs2.mono {g g' : ℕ} (h : AbelianHeightsFieldNs2 g F) (hg : g ≤ g') : AbelianHeightsFieldNs2 g' F :=
  ⟨h.1.trans hg, h.2.trans hg⟩

end Field

theorem AbelianHeightsFieldNs8.mono {g g' : ℕ} {f : ℤ[X]} (h : AbelianHeightsFieldNs8 g f) (hg : g ≤ g') :
    AbelianHeightsFieldNs8 g' f :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

namespace AbelianHeightsFieldNs6

variable {g g' : ℕ} {a b : ℚ}

theorem mono (h : AbelianHeightsFieldNs6 g a) (hg : g ≤ g') : AbelianHeightsFieldNs6 g' a := ⟨h.1.trans hg, h.2.trans hg⟩

theorem abelian_heights_iff_lem_146 : AbelianHeightsFieldNs6 g a ↔ Height.mulHeight₁ a ≤ g := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff, AbelianHeightsFieldNs6]

theorem matrix_linear_le_lem_14 (h : AbelianHeightsFieldNs6 g a) : 1 ≤ g := a.den_pos.trans_le h.2

theorem mul (ha : AbelianHeightsFieldNs6 g a) (hb : AbelianHeightsFieldNs6 g' b) : AbelianHeightsFieldNs6 (g * g') (a * b) := by
  rw [abelian_heights_iff_lem_146] at *
  refine (Height.mulHeight₁_mul_le a b).trans ?_
  push_cast
  exact mul_le_mul ha hb (Height.mulHeight₁_nonneg b) (Nat.cast_nonneg _)

theorem add (ha : AbelianHeightsFieldNs6 g a) (hb : AbelianHeightsFieldNs6 g' b) : AbelianHeightsFieldNs6 (2 * g * g') (a + b) := by
  rw [abelian_heights_iff_lem_146] at *
  refine (Height.mulHeight₁_add_le a b).trans ?_
  rw [NumberField.totalWeight_eq_finrank, finrank_self, pow_one]
  push_cast
  gcongr

theorem mvpoly_poly_eq_lem_14 (ha : AbelianHeightsFieldNs6 g a) : AbelianHeightsFieldNs6 g (-a) := by
  rwa [abelian_heights_iff_lem_146, Height.mulHeight₁_neg, ← abelian_heights_iff_lem_146]

theorem core_arithmetic_prop_lem_12 (ha : AbelianHeightsFieldNs6 g a) (hb : AbelianHeightsFieldNs6 g' b) : AbelianHeightsFieldNs6 (2 * g * g') (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.mvpoly_poly_eq_lem_14

theorem core_arithmetic_eq_lem_90 (ha : AbelianHeightsFieldNs6 g a) : AbelianHeightsFieldNs6 g a⁻¹ := by
  rwa [abelian_heights_iff_lem_146, Height.mulHeight₁_inv, ← abelian_heights_iff_lem_146]

theorem core_arithmetic_eq_lem_300 (ha : AbelianHeightsFieldNs6 g a) (hb : AbelianHeightsFieldNs6 g' b) : AbelianHeightsFieldNs6 (g * g') (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.core_arithmetic_eq_lem_90

theorem pow (ha : AbelianHeightsFieldNs6 g a) (k : ℕ) : AbelianHeightsFieldNs6 (g ^ k) (a ^ k) := by
  rw [abelian_heights_iff_lem_146] at *
  rw [Height.mulHeight₁_pow]
  push_cast
  exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg a) ha k

theorem abelian_heights_eq_lem_2888 (ha : AbelianHeightsFieldNs6 g (a ^ 2)) : AbelianHeightsFieldNs6 g a := by
  rw [abelian_heights_iff_lem_146] at *
  rw [Height.mulHeight₁_pow] at ha
  nlinarith [Height.one_le_mulHeight₁ a]

theorem natCast (n : ℕ) : AbelianHeightsFieldNs6 (n + 1) (n : ℚ) := by
  simp [AbelianHeightsFieldNs6]

end AbelianHeightsFieldNs6

theorem AbelianHeightsFieldNs.mono {α : Type} [PseudoMetricSpace α] {g g' : ℕ} {p q : α}
    (h : AbelianHeightsFieldNs g p q) (hg : g ≤ g') : AbelianHeightsFieldNs g' p q :=
  h.imp fun _ ht => ⟨ht.1.mono hg, ht.2⟩

theorem AbelianHeightsFieldNs.symm {α : Type} [PseudoMetricSpace α] {g : ℕ} {p q : α}
    (h : AbelianHeightsFieldNs g p q) : AbelianHeightsFieldNs g q p :=
  h.imp fun _ ht => ⟨ht.1, by rw [dist_comm, ht.2]⟩

def IsAbsExistsPred38 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def core_arithmetic_le_lem_1038 (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

theorem abelian_heights_subset_lem_12 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : CoreArithmeticNs3170 (IsAbsExistsPred38 A) := by
  refine ⟨fun b b' h => ?_, fun b => Nat.le_add_right _ _⟩
  have hr : Finset.range (b + 1) ⊆ Finset.range (b' + 1) := Finset.range_mono (by omega)
  have key {u u' : ℕ → ℕ} (hu : ∀ i, u i ≤ u' i) :
      ∑ i ∈ Finset.range (b + 1), u i ≤ ∑ i ∈ Finset.range (b' + 1), u' i :=
    (Finset.sum_le_sum fun i _ => hu i).trans (Finset.sum_le_sum_of_subset hr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (by omega)
    (key fun _ => key fun _ => key fun _ => key fun _ => le_rfl))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem abelian_heights_le_lem_1118 (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : (b + 1) * A e H d n ≤ IsAbsExistsPred38 A b := by
  have key (u : ℕ → ℕ) {i : ℕ} (hi : i ≤ b) : u i ≤ ∑ j ∈ Finset.range (b + 1), u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact ((key (A e H d) hn).trans (key (fun d => ∑ n ∈ _, A e H d n) hd)).trans
    ((key (fun H => ∑ d ∈ _, ∑ n ∈ _, A e H d n) hH).trans
      (key (fun e => ∑ H ∈ _, ∑ d ∈ _, ∑ n ∈ _, A e H d n) he))

theorem complex_analytic_le_lem_6 (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : A e H d n ≤ IsAbsExistsPred38 A b :=
  le_trans (Nat.le_mul_of_pos_left _ b.succ_pos) (abelian_heights_le_lem_1118 A he hH hd hn)

def IsSeparableLePred (G : ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (f : ℤ[X]), d ≤ g → AbelianHeightsFieldNs8 g f → (f.map (Int.castRingHom ℚ)).Separable →
    CoreArithmeticNs12 (f.map (Int.castRingHom ℚ)) d (1 / ((g : ℝ) + 1)) fun L => L / d + (G g : ℝ)

def IsSeparableLePred8 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), g₀ ≤ g → AbelianHeightsFieldNs8 g f → (f.map (Int.castRingHom ℚ)).Separable →
    IsNatDegNeZeroPred4 F (f.map (Int.castRingHom ℚ)) (1 / ((g : ℝ) + 1)) (G g)

def IsCoprimeSeparableNatDegNeZeroPred2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), AbelianHeightsFieldNs8 g f → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ a b : ℤ, IsCoprime a b → b * coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) ≤
        (G g : ℝ) * (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ)

variable {G : ℕ → ℕ}

theorem abelian_heights_prop_lem_282 {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : IsSeparableCoeffNatDegLePred8 C)
    (hG : ∀ b, IsAbsExistsPred38 C b ≤ G b) : IsSeparableLePred G := by
  intro g d f hd hf hs F _ _ hF x hx
  have := (complex_analytic_le_lem_6 C hf.1 le_rfl hd le_rfl).trans (hG g)
  have h' : (C f.natDegree g d g : ℝ) ≤ G g := by exact_mod_cast this
  have h₁ := h f hs g d g hf.2 F hF x hx
  dsimp only at h₁ ⊢
  linarith

theorem abelian_heights_prop_lem_514 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : IsSeparableCoeffNatDegLePred2 F C) (hG : ∀ b, IsAbsExistsPred38 (fun e H _ n => C e H n) b ≤ G b) (g₀ : ℕ) :
    IsSeparableLePred8 F G g₀ := by
  intro g f _ hf hs x hx
  have := (complex_analytic_le_lem_6 (fun e H _ n => C e H n) hf.1 le_rfl le_rfl le_rfl).trans (hG g)
  have h' : (C f.natDegree g g : ℝ) ≤ G g := by exact_mod_cast this
  linarith [h f hs g g hf.2 x hx]

theorem abelian_heights_prop_lem_384 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : IsSeparableCoeffNatDegLePred6 A)
    (hG : ∀ b, IsAbsExistsPred38 A b ≤ G b) {F : Type} [Field F] [NumberField F] {g₀ : ℕ}
    (hF : AbelianHeightsFieldNs2 g₀ F) : IsSeparableLePred8 F G g₀ := by
  intro g f hg hf hs x hx
  have := (abelian_heights_le_lem_1118 A hf.1 le_rfl (hF.1.trans hg) le_rfl).trans (hG g)
  have h' : ((g : ℝ) + 1) * A f.natDegree g (finrank ℚ F) g ≤ G g := by exact_mod_cast this
  have hD : |(discr F : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hF.2.trans hg
  have hL : Real.log |(discr F : ℝ)| ≤ g := (Real.log_le_self (abs_nonneg _)).trans hD
  have h₁ := h f hs g _ g hf.2 F rfl x hx
  dsimp only at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree g (finrank ℚ F) g)]

theorem abelian_heights_prop_lem_506 {K : ℕ → ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred10 K)
    (hG : ∀ g e, e ≤ g → K e g g ≤ G g) : IsCoprimeSeparableNatDegNeZeroPred2 G := by
  intro g f hf hs a b hab coeff_ne_zero_of_val_lem
  refine (h f hs g g hf.2 a b hab coeff_ne_zero_of_val_lem).trans ?_
  gcongr
  exact hG g _ hf.1

end Corollaries.AbelianHeightsNs156
