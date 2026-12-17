module
public import Proofs.NumberField.NumberFieldMvpolyRingHom14

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167 aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs239 MvPolynomial NumberField

namespace GaloisNumberFieldNs67

theorem aux_le_lem_744 {x : ℤ} {X b : ℕ} (hX : 1 ≤ X) (h : x.natAbs ≤ X ^ b) : aux_sym_17 x ≤ b * Real.log X := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (Nat.one_le_cast.2 hX)) ?_)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

theorem of_galois_number_field_lem_14 (hT : numberFieldDef_43) {γ Φ B : Type} {s : ℕ} {𝓖 : AuxNs400 γ s Φ B} {c : γ → ℤ}
    {𝓜 : AuxNs400 Empty s Φ B} (hs : AuxNs3351 𝓖 c 𝓜) {X b κ m J₀ Q N : ℕ} (hc : ∀ g, (c g).natAbs ≤ X ^ b) (hX : 2 ≤ X)
    (hV : galoisNumberFieldRingHomDef_4 𝓖 b κ m J₀ Q) (hN : 2 * (J₀ + Q * b ^ 2) ≤ N) {J : ℝ} (aux_sym_5952 : N * Real.log X ≤ J) {t : Fin s → ℚ}
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {ϑ : L} {w : Nat.Primes → aux_sym_7730 L} {β : Nat.Primes → B}
    {τ : L →+* ℂ} {βi : B} (hat : NumberFieldAlgHomCardStruct 𝓜 b t L ϑ) (ht : ∀ i, Height.logHeight₁ (t i) ≤ b * J)
    (hw : ∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, AuxNs4222 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i))))
    (hsum : J / b ≤ (∑ᶠ q : Nat.Primes, (aux_sym_7136 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.aux_sym_4184 (β q))) -
        𝓜.aux_decl_401 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) - Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.aux_sym_4184 βi))‖) :
    AuxNs297 κ m J t := by
  obtain ⟨hH, hP, aux_sym_1515⟩ := hT 𝓖 c 𝓜 hs
  obtain ⟨-, hfr, -, -, -, -, -, hph⟩ := hs.tree
  have aux_sym_1247 : 1 / 2 ≤ Real.log X :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
  have aux_sym_7933 : 0 ≤ Real.log X := by linarith
  have hN' : (2 * (J₀ + Q * b ^ 2) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) aux_sym_7933).trans aux_sym_5952
  have a1 : (J₀ : ℝ) * (1 / 2) ≤ J₀ * Real.log X := mul_le_mul_of_nonneg_left aux_sym_1247 (Nat.cast_nonneg _)
  have a2 : (Q * b ^ 2 : ℝ) * (1 / 2) ≤ Q * b ^ 2 * Real.log X := mul_le_mul_of_nonneg_left aux_sym_1247 (by positivity)
  have a3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have aux_sym_6438 : (0 : ℝ) ≤ Q * b ^ 2 := by positivity
  have aux_sym_9284 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have aux_sym_1749 : (b : ℝ) ≤ b ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero b
  have root : aux_sym_7206 c (fun i => (t i : L)) ϑ 𝓖.W = 0 := by
    have := hat.root
    rwa [aux_sym_7206, Polynomial.eval₂_eq_eval_map, ← (hP L _).2.1, ← Polynomial.eval₂_eq_eval_map] at this
  refine hV J c t b.factorial (by linarith) (fun g => ?_) (hH hat.aux_sym_8590) ht ((hP ℚ t).1 ▸ hat.ne)
    (fun f => (hP ℚ t).2.2 f ▸ hat.sep f) (Int.natCast_ne_zero.2 b.factorial_ne_zero) ?_ L ϑ w β τ βi hat.card
    ((hP L _).2.1 ▸ hat.split.1) (fun f => (hP L _).2.2 f ▸ hat.split.2 f) root (fun q => ⟨(hw q).1, fun h i => ?_⟩) ?_
  · have := mul_le_mul_of_nonneg_left ((aux_le_lem_744 (by omega) (hc g)).trans (mul_le_mul_of_nonneg_right aux_sym_1749 aux_sym_7933)) aux_sym_9284
    linarith
  · have h₁ : aux_sym_17 (b.factorial : ℤ) ≤ b * Real.log (b + 1 : ℕ) :=
      aux_le_lem_744 (Nat.succ_pos b) (b.factorial_le_pow.trans (Nat.pow_le_pow_left b.le_succ b))
    have h₂ : Real.log (b + 1 : ℕ) ≤ b := by
      simpa using Real.log_le_sub_one_of_pos (x := (b + 1 : ℕ)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b))) aux_sym_9284
    linarith
  · rw [aux_sym_1515, hfr]
    exact (hw q).2 (not_le.1 fun hq => h (Int.natCast_dvd_natCast.2 (q.2.dvd_factorial.2 hq))) i
  · simpa only [AuxNs400.aux_decl_401, aux_sym_1515, hfr, hph] using hsum

theorem aux_sym_385 {I : Type} [Finite I] (f : I → ℕ) : ∃ N, ∀ i, f i ≤ N :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

end GaloisNumberFieldNs67
open GaloisNumberFieldNs67

theorem aux_lem_29908 : auxDef_3970 := by
  intro hT hG hV d
  choose 𝒢 fin _ cover using fun (b s : ℕ) (S : Finset (Frame d s)) => hG (finsetDef_344 d s S) S s b
  have : ∀ b s S, Finite (𝒢 b s S) := fun b s S => (fin b s S).to_subtype
  choose κ J₀ Q hQ using fun (b : ℕ) (i : Σ (s : Fin d) (S : Finset (Frame d (s + 1))), 𝒢 (b + 1) (s + 1) S) =>
    hV _ _ _ _ i.2.2.1 (b + 1) (Nat.succ_pos _) b.succ_pos
  choose aux_sym_10288 h_step_29808 using fun b => aux_sym_385 (κ b)
  choose aux_sym_7575 h_step_16030 using fun b m => aux_sym_385 fun i => 2 * (J₀ b i m + Q b i m * (b + 1) ^ 2)
  refine ⟨fun b => aux_sym_10288 (b - 1), fun b => aux_sym_7575 (b - 1), fun G h_step_515 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs aux_sym_4289 hdb hX aux_sym_4595 aux_sym_5952 hat
    ht hw hsum => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨𝓖, h_step_50167, c, aux_sym_2720, hc⟩ := cover _ _ S X 𝓜 aux_sym_4595
  obtain ⟨H, H0, aux_sym_4240, aux_sym_9913⟩ := of_galois_number_field_lem_14 hT aux_sym_2720 hc hX (hQ b ⟨⟨s, aux_sym_4289⟩, S, 𝓖, h_step_50167⟩ m)
    (h_step_16030 b m ⟨⟨s, aux_sym_4289⟩, S, 𝓖, h_step_50167⟩) aux_sym_5952 hat ht hw hsum
  exact ⟨H, H0, ⟨aux_sym_4240.1.trans ((h_step_29808 b _).trans (h_step_515 (b + 1))), aux_sym_4240.2⟩, aux_sym_9913⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
