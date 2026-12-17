module
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPolyCoeff2
public import Proofs.NumberField.NumberFieldPlacePolyEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

def AuxNs4904 (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def AuxNs4962 (g : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ g ∧ ∀ i, |f.coeff i| ≤ (g : ℤ)

def AuxNs3331 (g : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ g ∧ (discr F).natAbs ≤ g

def AuxNs654 {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, AuxNs4904 g t ∧ dist p q = t

section Field

variable {F : Type} [Field F] [NumberField F]

def AuxNs3725 (g : ℕ) (P : F[X]) : Prop := P.natDegree ≤ g ∧ ∀ k, ht (P.coeff k) ≤ g

def AuxNs4359 (g : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  P.totalDegree ≤ g ∧ ∀ m, ht (P.coeff m) ≤ g

def polyFinrankIdealDef_3 (P : F[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def finrankIdealLogDef_9 (R : Finset F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

theorem AuxNs3725.mono {g g' : ℕ} {P : F[X]} (h : AuxNs3725 g P) (hg : g ≤ g') :
    AuxNs3725 g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem AuxNs4359.mono {g g' : ℕ} {P : MvPolynomial (Fin 2) F} (h : AuxNs4359 g P)
    (hg : g ≤ g') : AuxNs4359 g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem AuxNs3331.mono {g g' : ℕ} (h : AuxNs3331 g F) (hg : g ≤ g') : AuxNs3331 g' F :=
  ⟨h.1.trans hg, h.2.trans hg⟩

end Field

theorem AuxNs4962.mono {g g' : ℕ} {f : ℤ[X]} (h : AuxNs4962 g f) (hg : g ≤ g') :
    AuxNs4962 g' f :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

namespace AuxNs4904

variable {g g' : ℕ} {a b : ℚ}

theorem mono (h : AuxNs4904 g a) (hg : g ≤ g') : AuxNs4904 g' a := ⟨h.1.trans hg, h.2.trans hg⟩

theorem aux_iff_lem_1679 : AuxNs4904 g a ↔ Height.mulHeight₁ a ≤ g := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff, AuxNs4904]

theorem aux_sym_95 (h : AuxNs4904 g a) : 1 ≤ g := a.den_pos.trans_le h.2

theorem mul (ha : AuxNs4904 g a) (hb : AuxNs4904 g' b) : AuxNs4904 (g * g') (a * b) := by
  rw [aux_iff_lem_1679] at *
  refine (Height.mulHeight₁_mul_le a b).trans ?_
  push_cast
  exact mul_le_mul ha hb (Height.mulHeight₁_nonneg b) (Nat.cast_nonneg _)

theorem add (ha : AuxNs4904 g a) (hb : AuxNs4904 g' b) : AuxNs4904 (2 * g * g') (a + b) := by
  rw [aux_iff_lem_1679] at *
  refine (Height.mulHeight₁_add_le a b).trans ?_
  rw [NumberField.totalWeight_eq_finrank, finrank_self, pow_one]
  push_cast
  gcongr

theorem aux_sym_191 (ha : AuxNs4904 g a) : AuxNs4904 g (-a) := by
  rwa [aux_iff_lem_1679, Height.mulHeight₁_neg, ← aux_iff_lem_1679]

theorem aux_sym_60 (ha : AuxNs4904 g a) (hb : AuxNs4904 g' b) : AuxNs4904 (2 * g * g') (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.aux_sym_191

theorem aux_decl_130 (ha : AuxNs4904 g a) : AuxNs4904 g a⁻¹ := by
  rwa [aux_iff_lem_1679, Height.mulHeight₁_inv, ← aux_iff_lem_1679]

theorem aux_decl_448 (ha : AuxNs4904 g a) (hb : AuxNs4904 g' b) : AuxNs4904 (g * g') (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.aux_decl_130

theorem pow (ha : AuxNs4904 g a) (k : ℕ) : AuxNs4904 (g ^ k) (a ^ k) := by
  rw [aux_iff_lem_1679] at *
  rw [Height.mulHeight₁_pow]
  push_cast
  exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg a) ha k

theorem aux_lem_29694 (ha : AuxNs4904 g (a ^ 2)) : AuxNs4904 g a := by
  rw [aux_iff_lem_1679] at *
  rw [Height.mulHeight₁_pow] at ha
  nlinarith [Height.one_le_mulHeight₁ a]

theorem natCast (n : ℕ) : AuxNs4904 (n + 1) (n : ℚ) := by
  simp [AuxNs4904]

end AuxNs4904

theorem AuxNs654.mono {α : Type} [PseudoMetricSpace α] {g g' : ℕ} {p q : α}
    (h : AuxNs654 g p q) (hg : g ≤ g') : AuxNs654 g' p q :=
  h.imp fun _ ht => ⟨ht.1.mono hg, ht.2⟩

theorem AuxNs654.symm {α : Type} [PseudoMetricSpace α] {g : ℕ} {p q : α}
    (h : AuxNs654 g p q) : AuxNs654 g q p :=
  h.imp fun _ ht => ⟨ht.1, by rw [dist_comm, ht.2]⟩

def auxDef_780 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def aux_sym_1745 (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

theorem aux_lem_23927 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : aux_sym_8606 (auxDef_780 A) := by
  refine ⟨fun b b' h => ?_, fun b => Nat.le_add_right _ _⟩
  have hr : Finset.range (b + 1) ⊆ Finset.range (b' + 1) := Finset.range_mono (by omega)
  have key {u u' : ℕ → ℕ} (hu : ∀ i, u i ≤ u' i) :
      ∑ i ∈ Finset.range (b + 1), u i ≤ ∑ i ∈ Finset.range (b' + 1), u' i :=
    (Finset.sum_le_sum fun i _ => hu i).trans (Finset.sum_le_sum_of_subset hr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (by omega)
    (key fun _ => key fun _ => key fun _ => key fun _ => le_rfl))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem aux_le_lem_10054 (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : (b + 1) * A e H d n ≤ auxDef_780 A b := by
  have key (u : ℕ → ℕ) {i : ℕ} (hi : i ≤ b) : u i ≤ ∑ j ∈ Finset.range (b + 1), u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact ((key (A e H d) hn).trans (key (fun d => ∑ n ∈ _, A e H d n) hd)).trans
    ((key (fun H => ∑ d ∈ _, ∑ n ∈ _, A e H d n) hH).trans
      (key (fun e => ∑ H ∈ _, ∑ d ∈ _, ∑ n ∈ _, A e H d n) he))

theorem aux_le_lem_1401 (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : A e H d n ≤ auxDef_780 A b :=
  le_trans (Nat.le_mul_of_pos_left _ b.succ_pos) (aux_le_lem_10054 A he hH hd hn)

def polyDef_9 (G : ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (f : ℤ[X]), d ≤ g → AuxNs4962 g f → (f.map (Int.castRingHom ℚ)).Separable →
    AuxNs36 (f.map (Int.castRingHom ℚ)) d (1 / ((g : ℝ) + 1)) fun L => L / d + (G g : ℝ)

def numberFieldPolyDef_16 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), g₀ ≤ g → AuxNs4962 g f → (f.map (Int.castRingHom ℚ)).Separable →
    numberFieldDef_225 F (f.map (Int.castRingHom ℚ)) (1 / ((g : ℝ) + 1)) (G g)

def polyDef_137 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), AuxNs4962 g f → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ a b : ℤ, IsCoprime a b → b * aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) ≤
        (G g : ℝ) * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)

variable {G : ℕ → ℕ}

theorem aux_lem_12468 {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polyCoeffDef_19 C)
    (hG : ∀ b, auxDef_780 C b ≤ G b) : polyDef_9 G := by
  intro g d f hd hf hs F _ _ hF x hx
  have := (aux_le_lem_1401 C hf.1 le_rfl hd le_rfl).trans (hG g)
  have h' : (C f.natDegree g d g : ℝ) ≤ G g := by exact_mod_cast this
  have h₁ := h f hs g d g hf.2 F hF x hx
  dsimp only at h₁ ⊢
  linarith

theorem of_number_field_lem_60 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : numberFieldPolyCoeffDef F C) (hG : ∀ b, auxDef_780 (fun e H _ n => C e H n) b ≤ G b) (g₀ : ℕ) :
    numberFieldPolyDef_16 F G g₀ := by
  intro g f _ hf hs x hx
  have := (aux_le_lem_1401 (fun e H _ n => C e H n) hf.1 le_rfl le_rfl le_rfl).trans (hG g)
  have h' : (C f.natDegree g g : ℝ) ≤ G g := by exact_mod_cast this
  linarith [h f hs g g hf.2 x hx]

theorem of_number_field_lem_49 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polyCoeffDef_18 A)
    (hG : ∀ b, auxDef_780 A b ≤ G b) {F : Type} [Field F] [NumberField F] {g₀ : ℕ}
    (hF : AuxNs3331 g₀ F) : numberFieldPolyDef_16 F G g₀ := by
  intro g f hg hf hs x hx
  have := (aux_le_lem_10054 A hf.1 le_rfl (hF.1.trans hg) le_rfl).trans (hG g)
  have h' : ((g : ℝ) + 1) * A f.natDegree g (finrank ℚ F) g ≤ G g := by exact_mod_cast this
  have hD : |(discr F : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hF.2.trans hg
  have hL : Real.log |(discr F : ℝ)| ≤ g := (Real.log_le_self (abs_nonneg _)).trans hD
  have h₁ := h f hs g _ g hf.2 F rfl x hx
  dsimp only at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree g (finrank ℚ F) g)]

theorem aux_lem_22434 {K : ℕ → ℕ → ℕ → ℕ} (h : polyCoeffDef_47 K)
    (hG : ∀ g e, e ≤ g → K e g g ≤ G g) : polyDef_137 G := by
  intro g f hf hs a b hab aux_sym_8036
  refine (h f hs g g hf.2 a b hab aux_sym_8036).trans ?_
  gcongr
  exact hG g _ hf.1

end AuxNs3019.AuxNs1893
