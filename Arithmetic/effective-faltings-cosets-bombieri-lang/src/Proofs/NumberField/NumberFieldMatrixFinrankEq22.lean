import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe7
import Proofs.NumberField.NumberFieldMvpolyMatrix73

section

open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ}
  {ε : ℚ → auxDef_6726} {g l : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)}

theorem AuxNs6550.aux_decl_200 (z : AuxNs6550 X π W φ l) (le : K ≤ L) (f : ∀ γ : auxDef_8156 L,
    linearMapDef_119 ε π φ (aux_decl_105 le γ)) :
    ∃ Y : MatrixRingHomComplexStruct2 L e ε n, Y.Ω = W ∧ (∀ γ (a a' : auxDef_12653 n),
      (∀ i, aux_decl_105 le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, ringHomPrimeDef_8 (fun (γ : auxDef_8156 K) (P : auxDef_4766 A) => γ • P) m →
        ringHomPrimeDef_8 (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, aux_sym_5355, law⟩ := z.aux_ne_zero_lem_549
  let w : auxDef_8156 L →* AddMonoid.End (auxDef_4766 A) :=
    (DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 A)).comp (aux_decl_105 le)
  let ρ : ι → auxDef_12653 n →+ auxDef_4766 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := aux_ne_zero_lem_182 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N aux_sym_3759
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ auxDef_6338 n := z.low
  have up : ∀ a ∈ auxDef_6338 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_9824 w ρ (auxDef_6338 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, aux_sym_3308⟩ := coprime_exists_lem (r := 2) l z.iso.ne
  have fx : ∀ γ : auxDef_8156 L, (∀ (j : ℕ) (P : auxDef_4766 A), 2 ^ j • P = 0 →
    aux_decl_105 le γ • P = P) →
      ∀ j, auxDef_13098 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem_3 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := aux_sym_3308
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have aux_sym_7835 : LinearMapRingHomComplexStruct ε θ Φ := by
    refine of_complex_lem_744 aux_sym_5355 ⟨fun γ N aux_sym_3759 => ?_, fun N aux_sym_3759 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N aux_sym_3759
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : auxDef_246 n N × ι =>
        finset_eq_lem_153 (ρ x.2 (auxDef_8180 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := aux_mem_lem_1571 aux_sym_3759 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (aux_decl_105 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.aux_sym_8675.eq_zero_of_number_field_lem_12.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, aux_sym_7835, aux_sym_5355⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : auxDef_12653 n ⧸ auxDef_6338 n) = x • (p ^ s • a : auxDef_12653 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (aux_decl_105 le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs5712

open Matrix Module NumberField

theorem number_field_finrank_le_of_matrix_lem_3 {K M : intermediateFieldDef_80} [NumberField K] [NumberField M]
    {A : SchemeStruct7 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : auxDef_10826 A ≤ n) (hR : R ≠ 0) (h_step_11261 : R ≤ n) (h_step_19046 : 8 ∣ R)
    {S : Finset (auxDef_10727 K)} (good : ∀ w ∉ S, auxDef_2373 A w) {e ε} {X : MatrixRingHomComplexStruct2 M e ε
      (Fin (auxDef_10826 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : AuxNs4048.AuxNs6550 (A := AuxNs4048.auxDef_3296 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : auxDef_8156 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : auxDef_4766 (AuxNs4048.auxDef_3296 A), (8 * m) • P = 0 → γ • P = P) →
        AuxNs4048.linearMapDef_119 ε π φ γ) :
    ∃ (L : intermediateFieldDef_80) (_ : NumberField L) (y : AuxNs4304.AuxNs4635 g R L), y.Ω = W ∧
      finrank ℚ L ≤ auxDef_743 n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ auxDef_4115 w (auxDef_743 n).factorial → ∀ γ, auxDef_1375 w γ → ∀ x ∈ L,
        γ.1 x = x := by
  have hε := X.aux_sym_5355.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have aux_sym_3753 : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, complexExpDef_7, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, complexExpDef_7, complexExpDef_7, ← Complex.exp_nat_mul, Nat.cast_mul,
      Nat.cast_div_charZero h_step_19046]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_step_45970 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, h_step_46062⟩ := number_field_finrank_le_lem_18 (K := K) hN aux_sym_3753
  have h_step_21241 : 8 * m ≠ 0 := by omega
  have fin := aux_lem_23560 aux_lem_20477
    (AuxNs4048.auxDef_3296 A) h_step_21241
  obtain ⟨K₂, _, le₂, aux_sym_5474, h_step_37264⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 (AuxNs4048.auxDef_3296 A))).comp
      (aux_decl_105 le₁)) fin
    ((aux_lem_20477 _ (AuxNs4048.auxDef_3296 A) _ h_step_21241).2.le.trans
      ((Nat.pow_le_pow_right h_step_21241.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((finset_eq_lem_53 fin).imp fun S k γ => k (aux_decl_105 le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := prime_eq_zero_lem_2 z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_step_37264 (aux_decl_105 le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_step_29018, h_step_55231, h_step_14713⟩ :=
    number_field_finrank_iff_of_finset_lem Y.Φ (aux_eq_zero_lem_1995 hN).1
    (((aux_eq_zero_lem_1995 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_step_45970 _)) (Y.aux_sym_7835.cont _ hN)
  have mem (b : auxDef_246 (Fin g) R) : Y.θ (auxDef_8180 b) ∈ L :=
    mem_of_number_field_lem_2 fun γ =>
    aux_eq_lem_10291 Y.aux_sym_7835 (g := aux_decl_105 h_step_29018 γ) hR ((h_step_14713 _).1 γ.2)
      (aux_mem_lem_1873 hR b)
  have deg : finrank ℚ L ≤ auxDef_743 n := (h_step_55231.trans (Nat.mul_le_mul_left _ (aux_sym_5474.trans
    (Nat.mul_le_mul_left _ (aux_sym_3360.trans (Nat.mul_le_mul hK h_step_45970)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ auxDef_743 n := Nat.le_add_left n _
  generalize auxDef_743 n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_step_29018 (le₂ hζ)⟩, (hε _).trans (by
      simp)⟩, Y.c, (aux_ne_zero_lem_279 Y.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_step_29018, fun w hw hf γ h => ?_⟩
  · rw [AuxNs4304.aux_sym_1156, show auxDef_9866 b = aux_sym_10426 (auxDef_8180 b) by
      ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180], Y.aux_sym_5355.aux_sym_5344]
    rfl
  obtain ⟨F, h⟩ := h
  let E : AuxNs6421 w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_step_34892 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.aux_iff_lem_1166 _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_step_40546 := h_step_34892 hR h_step_11261
  have h_step_13302 : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_step_40546 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) h_step_19046)) hp.dvd_of_dvd_pow)
  have h_step_37899 {a : ℕ} (c : auxDef_12889 w a) : E.p ∣ a :=
    Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_1166 _).1 c)
  have aux_sym_6437 (a : ℕ) (P : auxDef_4766 (AuxNs4048.auxDef_3296 A)) (c : ¬ E.p ∣ a) :
    a • P = 0 → (⟨γ.1, γ.2⟩ : auxDef_8156 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_step_37899 c)
  have h₁ := h_step_46062 γ (aux_eq_lem_976 E (mt h_step_37899 h_step_13302) h aux_sym_3753)
  have h₂ := (h_step_37264 ⟨γ.1, h₁⟩).2 fun P => aux_sym_6437 _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_step_40546 (c.trans h_step_19046)) (h_step_34892 hm hmn)
  exact (h_step_14713 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp aux_sym_6437 _ h_step_13302)

theorem number_field_finrank_le_of_matrix_lem_4 {K M : intermediateFieldDef_80} [NumberField K] [NumberField M]
    {A : SchemeStruct7 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : auxDef_10826 A ≤ n) (hR : R ≠ 0) (h_step_11261 : R ≤ n) (h_step_19046 : 8 ∣ R)
    {S : Finset (auxDef_10727 K)} (good : ∀ w ∉ S, auxDef_2373 A w) {e ε} {X : MatrixRingHomComplexStruct2 M e ε
      (Fin (auxDef_10826 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : AuxNs4048.AuxNs6550 (A := AuxNs4048.auxDef_3296 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : auxDef_8156 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : auxDef_4766 (AuxNs4048.auxDef_3296 A), (8 * m) • P = 0 → γ • P = P) →
        AuxNs4048.linearMapDef_119 ε π φ γ) :
    ∃ (L : intermediateFieldDef_80) (_ : NumberField L) (y : AuxNs4304.AuxNs4635 g R L), y.Ω = W ∧
      finrank ℚ L ≤ auxDef_743 n ∧
      Real.log |(discr L : ℝ)| ≤ auxDef_5311 (auxDef_743 n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ :=
    number_field_finrank_le_of_matrix_lem_3 hK hA hR h_step_11261 h_step_19046 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, ideal_log_le_of_finrank_lem_2 h₂ S h₃⟩

end aux_sym_4781.AuxNs5712

end
