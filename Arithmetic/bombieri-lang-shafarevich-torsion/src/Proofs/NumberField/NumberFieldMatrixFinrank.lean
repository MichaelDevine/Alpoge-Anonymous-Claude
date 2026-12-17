import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe4
import Proofs.NumberField.NumberFieldMvpolyMatrix42

namespace AuxNs5712

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField

def auxDef_743 (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

theorem number_field_finrank_le_of_matrix_lem_3 {K M : AuxStruct297} [NumberField K] [NumberField M] {A : SchemeGaloisNs.AuxNs4256 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : SchemeGaloisNs.dim A ≤ n) (hR : R ≠ 0) (h_step_11261 : R ≤ n) (h_step_19046 : 8 ∣ R)
    {S : Finset (SchemeGaloisNs.AuxNs5604 K)} (good : ∀ w ∉ S, SchemeGaloisNs.AuxNs6688 A w) {e ε} {X : Ab M e ε (Fin (SchemeGaloisNs.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : aux_sym_3254 (A := aux_sym_3836 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : AuxNs181 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AuxNs372.AuxStruct92 (aux_sym_3836 A), (8 * m) • P = 0 → γ • P = P) → aux_sym_10258 ε π φ γ) :
    ∃ (L : AuxStruct297) (_ : NumberField L) (y : AuxNs4304.AuxNs4635 g R L), y.Ω = W ∧ finrank ℚ L ≤ auxDef_743 n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ SchemeGaloisNs.aux_sym_4569 w (auxDef_743 n).factorial → ∀ γ, SchemeGaloisNs.auxDef_11916 w γ → ∀ x ∈ L, γ.1 x = x := by
  have hε := X.aux_sym_5355.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have aux_sym_3753 : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_div_charZero h_step_19046]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_step_45970 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, h_step_46062⟩ := number_field_finrank_le_lem_18 (K := K) hN aux_sym_3753
  have h_step_21241 : 8 * m ≠ 0 := by omega
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_3836 A) h_step_21241
  obtain ⟨K₂, _, le₂, aux_sym_5474, h_step_37264⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 (aux_sym_3836 A))).comp (AuxNs1944.aux_sym_81 le₁)) fin
    ((aux_sym_1701.aux_sym_199 _ (aux_sym_3836 A) _ h_step_21241).2.le.trans ((Nat.pow_le_pow_right h_step_21241.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := aux_lem_5303 z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_step_37264 (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_step_29018, h_step_55231, h_step_14713⟩ := number_field_finrank_iff_of_finset_lem Y.Φ (aux_eq_zero_lem_1411 hN).1 (((aux_eq_zero_lem_1411 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_step_45970 _)) (Y.aux_sym_7835.cont _ hN)
  have mem (b : aux_sym_6119 (Fin g) R) : Y.θ (aux_sym_9366 b) ∈ L := aux_mem_lem_2754 fun γ =>
    aux_eq_lem_5400 Y.aux_sym_7835 (g := AuxNs1944.aux_sym_81 h_step_29018 γ) hR ((h_step_14713 _).1 γ.2) (MvpolyMatrixNs52.aux_mem_lem_1292 hR b)
  have deg : finrank ℚ L ≤ auxDef_743 n := (h_step_55231.trans (Nat.mul_le_mul_left _ (aux_sym_5474.trans
    (Nat.mul_le_mul_left _ (aux_sym_3360.trans (Nat.mul_le_mul hK h_step_45970)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ auxDef_743 n := Nat.le_add_left n _
  generalize auxDef_743 n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_step_29018 (le₂ hζ)⟩, (hε _).trans (by simp)⟩, Y.c, (aux_ne_zero_lem_413 Y.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_step_29018, fun w hw hf γ h => ?_⟩
  · rw [AuxNs4304.aux_sym_1156, show aux_sym_283 b = aux_sym_152 (aux_sym_9366 b) by ext <;> simp [aux_sym_283, aux_sym_152, aux_sym_9366], Y.aux_sym_5355.aux_sym_5344]
    rfl
  obtain ⟨F, h⟩ := h
  let E : AuxNs79 w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_step_34892 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.aux_iff_lem_249 _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_step_40546 := h_step_34892 hR h_step_11261
  have h_step_13302 : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_step_40546 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) h_step_19046)) hp.dvd_of_dvd_pow)
  have h_step_37899 {a : ℕ} (c : aux_sym_4569 w a) : E.p ∣ a := Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 c)
  have aux_sym_6437 (a : ℕ) (P : AuxNs372.AuxStruct92 (aux_sym_3836 A)) (c : ¬ E.p ∣ a) : a • P = 0 → (⟨γ.1, γ.2⟩ : AuxNs181 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_step_37899 c)
  have h₁ := h_step_46062 γ (AuxNs119.aux_eq_lem_4481 E (mt h_step_37899 h_step_13302) h aux_sym_3753)
  have h₂ := (h_step_37264 ⟨γ.1, h₁⟩).2 fun P => aux_sym_6437 _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_step_40546 (c.trans h_step_19046)) (h_step_34892 hm hmn)
  exact (h_step_14713 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp aux_sym_6437 _ h_step_13302)

theorem number_field_finrank_le_of_matrix_lem_2 {K M : AuxStruct297} [NumberField K] [NumberField M] {A : SchemeGaloisNs.AuxNs4256 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : SchemeGaloisNs.dim A ≤ n) (hR : R ≠ 0) (h_step_11261 : R ≤ n) (h_step_19046 : 8 ∣ R)
    {S : Finset (SchemeGaloisNs.AuxNs5604 K)} (good : ∀ w ∉ S, SchemeGaloisNs.AuxNs6688 A w) {e ε} {X : Ab M e ε (Fin (SchemeGaloisNs.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : aux_sym_3254 (A := aux_sym_3836 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : AuxNs181 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AuxNs372.AuxStruct92 (aux_sym_3836 A), (8 * m) • P = 0 → γ • P = P) → aux_sym_10258 ε π φ γ) :
    ∃ (L : AuxStruct297) (_ : NumberField L) (y : AuxNs4304.AuxNs4635 g R L), y.Ω = W ∧ finrank ℚ L ≤ auxDef_743 n ∧
      Real.log |(discr L : ℝ)| ≤ auxDef_5311 (auxDef_743 n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ := number_field_finrank_le_of_matrix_lem_3 hK hA hR h_step_11261 h_step_19046 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, ideal_log_le_of_finrank_lem h₂ S h₃⟩

end AuxNs5712
