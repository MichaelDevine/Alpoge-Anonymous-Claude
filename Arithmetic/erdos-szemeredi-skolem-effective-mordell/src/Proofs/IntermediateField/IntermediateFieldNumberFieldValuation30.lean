module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation58
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96
import Proofs.Derivation.DerivationMatrixDetEq9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs5539
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255 Finset

def auxDef_3738 (I : ℕ) : ℕ := (I + 10) ^ 10

theorem mvpoly_le_lem_77 (hB : AuxNs3435) {σ τ : Type} :
    (∀ {g g' : ℕ} {p : MvPolynomial σ ℤ}, g ≤ g' → aux_sym_388 g p → aux_sym_388 g' p) ∧
    (∀ {g : ℕ}, aux_sym_388 g (0 : MvPolynomial σ ℤ)) ∧ (∀ i : σ, aux_sym_388 1 (MvPolynomial.X i : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ}, 1 ≤ g → aux_sym_388 g (1 : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, aux_sym_388 g p → aux_sym_388 g (-p)) ∧
    (∀ {g : ℕ} {p q : MvPolynomial σ ℤ}, aux_sym_388 g p → aux_sym_388 g q → aux_sym_388 (g + 1) (p + q)) ∧
    (∀ {g g' : ℕ} {p q : MvPolynomial σ ℤ}, aux_sym_388 g p → aux_sym_388 g' q → aux_sym_388 (g + g') (p * q)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, aux_sym_388 g p → ∀ f : σ → τ, aux_sym_388 g (MvPolynomial.rename f p)) := by
  refine ⟨fun hg h => (hB σ τ _ _ _ 0).1 hg h, (hB σ τ _ 0 0 0).2.1, (hB σ τ 0 0 0 0).2.2.1,
    fun hg => ?_, fun h => (hB σ τ _ 0 _ 0).2.2.2.2.1 h, fun hp hq => (hB σ τ _ 0 _ _).2.2.2.2.2.1 hp hq,
    fun hp hq => (hB σ τ _ _ _ _).2.2.2.2.2.2.1 hp hq, fun h f => (hB σ τ _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 h f⟩
  rw [← MvPolynomial.C_1]
  exact (hB σ τ _ 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))

theorem of_mvpoly_aeval_lem_21 {τ L : Type} [CommRing L] {g : ℕ} (w : τ → L) {u : L}
    (a b : MvPolynomial τ ℤ) (ha : aux_sym_388 g a) (hb : aux_sym_388 g b) (aux_sym_989 : MvPolynomial.aeval w b ≠ 0)
    (hab : MvPolynomial.aeval w b * u = MvPolynomial.aeval w a) : AuxNs6360 g w u :=
  ⟨a, b, ha, hb, aux_sym_989, hab⟩

theorem aux_lem_14597 (hB : AuxNs3435) {τ τ' L : Type} [CommRing L] {g : ℕ} (w : τ → L)
    (w' : τ' → L) (f : τ' → τ) (hf : ∀ p, w' p = w (f p)) {u : L} (h : AuxNs6360 g w' u) : AuxNs6360 g w u := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := h
  have hw : w ∘ f = w' := funext fun p => (hf p).symm
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, (mvpoly_le_lem_77 hB (τ := τ)).2.2.2.2.2.2.2 ha f,
    (mvpoly_le_lem_77 hB (τ := τ)).2.2.2.2.2.2.2 hb f, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename, hw]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hw]

theorem aux_sym_3880 (hB : AuxNs3435) {τ L : Type} [CommRing L] {g g' : ℕ} (hg : g ≤ g') (w : τ → L)
    {u : L} (h : AuxNs6360 g w u) : AuxNs6360 g' w u := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := h
  exact ⟨a, b, (mvpoly_le_lem_77 hB (τ := τ)).1 hg ha, (mvpoly_le_lem_77 hB (τ := τ)).1 hg hb, aux_sym_989, hab⟩

theorem aux_lem_30668 (hB : AuxNs3435) {τ L : Type} [CommRing L] [Nontrivial L] (w : τ → L)
    (p p' : τ) : AuxNs6360 2 w (w p) ∧ AuxNs6360 2 w (w p - w p') ∧ AuxNs6360 2 w 1 := by
  obtain ⟨hmono, -, hX, h1, hneg, aux_sym_1264, -, -⟩ := mvpoly_le_lem_77 hB (σ := τ) (τ := τ)
  have h12 : aux_sym_388 2 (1 : MvPolynomial τ ℤ) := h1 (by norm_num)
  have aux_sym_989 : MvPolynomial.aeval w (1 : MvPolynomial τ ℤ) ≠ 0 := by simp
  refine ⟨⟨MvPolynomial.X p, 1, hmono (by norm_num) (hX p), h12, aux_sym_989, by simp⟩,
    ⟨MvPolynomial.X p + -MvPolynomial.X p', 1, aux_sym_1264 (hX p) (hneg (hX p')), h12, aux_sym_989, ?_⟩,
    ⟨1, 1, h12, h12, aux_sym_989, by simp⟩⟩
  simp [sub_eq_add_neg]

theorem matrix_det_lem_17 (hB : AuxNs3435) {k K : Type} [Field k] [Field K] [Algebra k K]
    {𝓑 : AuxNs143 k K} {M : Type} [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M)
    (a₀ a₁ : 𝓑.AuxNs73) {n : ℕ} (Φ : Fin n → K) (aux_sym_6112 h_step_28081 : 𝓑.AuxNs73 → Fin n) (hs : ∀ b, Φ (aux_sym_6112 b) = 𝓑.s b)
    (hd : ∀ b, Φ (h_step_28081 b) = 𝓑.D (𝓑.s b)) (ho : o ∉ Set.range j)
    (aux_sym_6395 : (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b).det ≠ 0)
    (h_step_37899 : ∀ a, ∀ i ∉ Set.range j, aux_sym_5765 P j a i ≠ 0) :
    AuxNs6360 (auxDef_3738 (Fintype.card 𝓑.AuxNs73)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
        (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b).det ∧
      (∀ a, ∀ i ∉ Set.range j, AuxNs6360 (auxDef_3738 (Fintype.card 𝓑.AuxNs73))
        (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) (aux_sym_5765 P j a i)) ∧
      ∀ i ∉ insert o (Set.range j),
        AuxNs6360 (auxDef_3738 (Fintype.card 𝓑.AuxNs73)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (aux_sym_177 P j o a₀ a₁ i) ∧
        AuxNs6360 (auxDef_3738 (Fintype.card 𝓑.AuxNs73)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i)) ∧
        AuxNs6360 (auxDef_3738 (Fintype.card 𝓑.AuxNs73)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (AuxNs336 P j o a₀ a₁ i) := by
  classical
  set w : M × Fin n → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hw
  obtain ⟨hmono, aux_sym_6647, hX, h1, hneg, aux_sym_1264, hmul, -⟩ := mvpoly_le_lem_77 hB (σ := M × Fin n) (τ := M × Fin n)
  set I := Fintype.card 𝓑.AuxNs73 with hI
  let MX : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 (MvPolynomial (M × Fin n) ℤ) :=
    Matrix.of fun b c => MvPolynomial.X (j c, aux_sym_6112 b)
  set aux_sym_8306 : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L := Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b with h_step_54861
  let f : MvPolynomial (M × Fin n) ℤ →+* P.L := (MvPolynomial.aeval w).toRingHom
  have hfe : ∀ q, MvPolynomial.aeval w q = f q := fun q => rfl
  have hfX : ∀ p, f (MvPolynomial.X p) = w p := fun p => by simp [f]
  have hf : f.mapMatrix MX = aux_sym_8306 := by
    ext b c
    simp [MX, aux_sym_8306, hfX, hw, hs, aux_sym_317]
  have h_step_7840 : f MX.det = aux_sym_8306.det := by rw [RingHom.map_det, hf]
  have h_step_1473 : ∀ a b, f (MX.adjugate a b) = aux_sym_8306.adjugate a b := fun a b => by
    rw [← hf, ← RingHom.map_adjugate]
    rfl
  set D := aux_sym_8306.det with hD
  have h_step_32482 : IsUnit D := isUnit_iff_ne_zero.2 aux_sym_6395
  have hdc : ∀ a b, D * matrixDef_7 P j a b = aux_sym_8306.adjugate a b := by
    intro a b
    change D * aux_sym_8306⁻¹ a b = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ h_step_32482, one_mul]
  let num : 𝓑.AuxNs73 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, aux_sym_6112 b)
  let h_step_3870 : 𝓑.AuxNs73 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, h_step_28081 b)
  have hnum : ∀ a i, f (num a i) = D * aux_sym_5765 P j a i := by
    intro a i
    simp only [num, map_sum, map_mul, h_step_1473, hfX, aux_sym_5765, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hs, aux_sym_317]
  have h_step_41575 : ∀ a, ∀ i ∉ Set.range j, f (h_step_3870 a i) = D * P.pd (.inr i) (aux_sym_5765 P j a i) := by
    intro a i hi
    rw [aux_sym_5167.aux_sym_9420.aux_sym_5258.DerivationMatrixNs7.sum_eq_lem_284 P j hi]
    simp only [h_step_3870, map_sum, map_mul, h_step_1473, hfX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hd]
  set A := I * (1 + I) with hA
  have hentry : ∀ b c, aux_sym_388 1 (MX b c) := fun b c => hX _
  have h_step_14064 : aux_sym_388 A MX.det := by
    have := (hB (M × Fin n) 𝓑.AuxNs73 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 MX hentry
    simpa [hA, hI, add_comm] using this
  have h_step_41091 : ∀ a b, aux_sym_388 A (MX.adjugate a b) := by
    intro a b
    rw [Matrix.adjugate_apply]
    have h_step_1308 : ∀ r c, aux_sym_388 1 ((MX.updateRow b (Pi.single a 1)) r c) := by
      intro r c
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h1 le_rfl
        · exact aux_sym_6647
      · exact hentry r c
    have := (hB (M × Fin n) 𝓑.AuxNs73 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h_step_1308
    simpa [hA, hI, add_comm] using this
  set B := A + 1 + I with h_step_18648
  have h_step_37358 : ∀ (t : 𝓑.AuxNs73 → MvPolynomial (M × Fin n) ℤ), (∀ b, aux_sym_388 (A + 1) (t b)) →
      aux_sym_388 B (∑ b, t b) := by
    intro t ht
    have := ((hB (M × Fin n) 𝓑.AuxNs73 (A + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ t
      fun b _ => ht b).1
    simpa [h_step_18648, hI] using this
  have h_step_37129 : ∀ a i, aux_sym_388 B (num a i) := fun a i => h_step_37358 _ fun b => hmul (h_step_41091 a b) (hX _)
  have h_step_2698 : ∀ a i, aux_sym_388 B (h_step_3870 a i) := fun a i => h_step_37358 _ fun b => hmul (h_step_41091 a b) (hX _)
  have h_step_45332 : aux_sym_388 B MX.det := hmono (by omega) h_step_14064
  have hQ : 4 * B + 1 ≤ auxDef_3738 I := by
    have h3 : 4 * B + 1 ≤ (I + 10) ^ 3 := by
      simp only [h_step_18648, hA]
      ring_nf
      nlinarith [Nat.zero_le I]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have aux_sym_10764 : ∀ {g : ℕ} {q : MvPolynomial (M × Fin n) ℤ}, g ≤ 4 * B + 1 → aux_sym_388 g q →
      aux_sym_388 (auxDef_3738 I) q := fun hg hq => hmono (hg.trans hQ) hq
  have h_step_25847 : ∀ a, ∀ i ∉ Set.range j, f (num a i) ≠ 0 := fun a i hi => by
    rw [hnum]; exact mul_ne_zero aux_sym_6395 (h_step_37899 a i hi)
  refine ⟨of_mvpoly_aeval_lem_21 w MX.det 1 (aux_sym_10764 (by omega) h_step_45332) (aux_sym_10764 (g := 1) (by omega) (h1 le_rfl))
      (by simp) (by simp only [hfe]; rw [h_step_7840, map_one, one_mul]), fun a i hi => ?_, fun i hi => ?_⟩
  · exact of_mvpoly_aeval_lem_21 w (num a i) MX.det (aux_sym_10764 (by omega) (h_step_37129 a i)) (aux_sym_10764 (by omega) h_step_45332)
      (by rw [hfe, h_step_7840]; exact aux_sym_6395) (by simp only [hfe]; rw [h_step_7840, hnum])
  have hij : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
  have h_step_8510 : o ≠ i := fun h => hi (h ▸ Set.mem_insert _ _)
  have h_step_26146 := h_step_37899 a₀ i hij
  have h_step_11292 := h_step_37899 a₁ i hij
  have h_step_23658 := h_step_37899 a₀ o ho
  have h_step_40042 := h_step_37899 a₁ o ho
  have aux_sym_8119 := aux_sym_5167.aux_sym_9420.aux_sym_5258.DerivationMatrixNs7.aux_eq_lem_14296 P j a₀ a₁ hij h_step_8510 h_step_26146 h_step_23658 h_step_40042
  have h_step_45578 : P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i) = AuxNs336 P j o a₀ a₁ i * aux_sym_5765 P j a₀ i := by
    unfold AuxNs3019.AuxNs6255.AuxNs336
    rw [div_mul_cancel₀ _ h_step_26146]
  set W := num a₀ i * h_step_3870 a₁ i + -(num a₁ i * h_step_3870 a₀ i) with hW
  have h_step_9734 : aux_sym_388 (B + B + 1) W := aux_sym_1264 (hmul (h_step_37129 _ _) (h_step_2698 _ _)) (hneg (hmul (h_step_37129 _ _) (h_step_2698 _ _)))
  have h_step_40416 : f W = D ^ 2 * (aux_sym_5765 P j a₀ i * P.pd (.inr i) (aux_sym_5765 P j a₁ i) -
      aux_sym_5765 P j a₁ i * P.pd (.inr i) (aux_sym_5765 P j a₀ i)) := by
    rw [hW, map_add, map_neg, map_mul, map_mul, hnum, hnum, h_step_41575 _ _ hij, h_step_41575 _ _ hij]
    ring
  have h_step_3047 := h_step_25847 a₀ i hij
  have h_step_34853 := h_step_25847 a₁ o ho
  have h_step_4421 := h_step_25847 a₁ i hij
  refine ⟨?_, ?_, ?_⟩
  · refine of_mvpoly_aeval_lem_21 w (num a₁ i * num a₀ o) (num a₁ o * num a₀ i)
      (aux_sym_10764 (by omega) (hmul (h_step_37129 _ _) (h_step_37129 _ _))) (aux_sym_10764 (by omega) (hmul (h_step_37129 _ _) (h_step_37129 _ _)))
      (by rw [hfe, map_mul]; exact mul_ne_zero h_step_34853 h_step_3047) ?_
    simp only [hfe, map_mul, hnum]
    unfold aux_sym_177
    field_simp
  · refine of_mvpoly_aeval_lem_21 w (num a₀ o * W) (num a₁ o * (num a₀ i * num a₀ i))
      (aux_sym_10764 (by omega) (hmul (h_step_37129 _ _) h_step_9734))
      (aux_sym_10764 (by omega) (hmul (h_step_37129 _ _) (hmul (h_step_37129 _ _) (h_step_37129 _ _))))
      (by rw [hfe, map_mul, map_mul]; exact mul_ne_zero h_step_34853 (mul_ne_zero h_step_3047 h_step_3047)) ?_
    simp only [hfe, map_mul, hnum, h_step_40416]
    rw [h_step_45578, aux_sym_8119]
    field_simp
  · refine of_mvpoly_aeval_lem_21 w (num a₀ o * W * MX.det) (num a₁ o * (num a₀ i * num a₀ i * num a₀ i))
      (aux_sym_10764 (by omega) (hmul (hmul (h_step_37129 _ _) h_step_9734) h_step_45332))
      (aux_sym_10764 (by omega) (hmul (h_step_37129 _ _) (hmul (hmul (h_step_37129 _ _) (h_step_37129 _ _)) (h_step_37129 _ _))))
      (by rw [hfe, map_mul, map_mul, map_mul]; exact mul_ne_zero h_step_34853 (mul_ne_zero (mul_ne_zero h_step_3047 h_step_3047) h_step_3047)) ?_
    simp only [hfe, map_mul, hnum, h_step_40416, h_step_7840]
    rw [aux_sym_8119]
    field_simp


theorem aux_le_lem_684 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_sym_5522 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  change Height.logHeight₁ (0 : F) / _ = 0
  rw [Height.logHeight₁_zero, zero_div]

theorem aux_sym_5873 {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  change Height.logHeight₁ (1 : F) / _ = 0
  rw [Height.logHeight₁_one, zero_div]

theorem le_of_number_field_poly_lem_7 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_684 _

theorem aux_eq_zero_lem_1500 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : aux_decl_252 F K) : aux_sym_42 O (0 : K) = 0 := by
  have h0 : (0 : K) ∈ O.1 := O.1.zero_mem
  unfold aux_sym_42
  split_ifs
  have hspec := (O.2.2 0 h0).choose_spec
  set c := (O.2.2 0 h0).choose
  by_contra aux_sym_8036
  rw [zero_sub, Valuation.map_neg] at hspec
  have h1 : O.1.valuation (algebraMap F K c⁻¹) ≤ 1 := (O.1.valuation_le_one_iff _).2 (O.2.1 c⁻¹)
  have aux_sym_8200 : O.1.valuation (algebraMap F K c) * O.1.valuation (algebraMap F K c⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ aux_sym_8036, map_one, Valuation.map_one]
  have := mul_le_of_le_one_right' (a := O.1.valuation (algebraMap F K c)) h1
  rw [aux_sym_8200] at this
  exact absurd (lt_of_le_of_lt this hspec) (lt_irrefl _)

theorem aux_le_lem_9859 (hbl : auxDef_9374) {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g k : ℕ) :
    (∀ i ≤ 105, ∀ b ≤ g + k, G^[i] b ≤ G^[110] (g + k)) ∧ (∀ i ≤ 105, ∀ b ≤ g, G^[i] b ≤ G^[110] g) ∧
      G^[110] g ≤ G^[110] (g + k) ∧ g + k + 1 ≤ G^[110] g + k ∧ g + k + 1 ≤ G^[110] (g + k) ∧
      10 ^ 6 * 2 ^ g ≤ G^[110] g ∧ 1000 * G^[110] (g + k) ^ 10 ≤ G' (g + k) ∧ 1000 * G^[110] g ^ 10 ≤ G' g := by
  obtain ⟨h_step_52168, hJ'⟩ := aux_sym_5952
  obtain ⟨hlt, -, -, hmono, h_step_14142, h_step_256, -, -, h_step_40805, -, -⟩ := hbl G h_step_52168
  have aux_sym_3753 : ∀ b, G b ≤ G^[110] b := fun b => by
    simpa using hmono 1 110 b b (by norm_num) le_rfl
  have key : ∀ b, 1000 * G^[110] b ^ 10 ≤ G' b := fun b => by
    set T := G^[110] b with hT
    have h2 : T * T ≤ G^[111] b := (h_step_14142 110 b _ _ le_rfl le_rfl).2.1
    have h4 : T * T * (T * T) ≤ G^[112] b := (h_step_14142 111 b _ _ h2 h2).2.1
    have h2' : T * T ≤ G^[112] b := h2.trans (hmono 111 112 b b (by norm_num) le_rfl)
    have h_step_21241 : T * T * (T * T) * (T * T * (T * T)) ≤ G^[113] b := (h_step_14142 112 b _ _ h4 h4).2.1
    have h_step_8682 : T * T ≤ G^[113] b := h2'.trans (hmono 112 113 b b (by norm_num) le_rfl)
    have h_step_42554 : T * T * (T * T) * (T * T * (T * T)) * (T * T) ≤ G^[114] b :=
      (h_step_14142 113 b _ _ h_step_21241 h_step_8682).2.1
    have hk : 1000 ≤ G^[114] b :=
      le_trans (by norm_num) ((h_step_256 b).trans (hmono 3 114 b b (by norm_num) le_rfl))
    have h5 : 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) ≤ G^[115] b :=
      (h_step_14142 114 b _ _ hk h_step_42554).2.1
    have aux_sym_10106 : G^[115] b ≤ G^[99 ^ 2] b := hmono 115 (99 ^ 2) b b (by norm_num) le_rfl
    have h7 : aux_sym_1727 G b ≤ G' b := by simpa using hJ' b
    calc 1000 * T ^ 10 = 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) := by ring
      _ ≤ G' b := h5.trans (aux_sym_10106.trans ((h_step_40805 2 (by norm_num) b).trans h7))
  refine ⟨fun i hi b hb => hmono i 110 b (g + k) (by omega) hb,
    fun i hi b hb => hmono i 110 b g (by omega) hb,
    hmono 110 110 g (g + k) le_rfl (by omega), ?_, ?_, ?_, key _, key _⟩
  · have := (hlt g).trans_le (aux_sym_3753 g)
    omega
  · have := (hlt (g + k)).trans_le (aux_sym_3753 (g + k))
    omega
  · have h2g : 2 ^ g ≤ G^[1] g := (h_step_14142 0 g g g le_rfl le_rfl).2.2.2.1
    have h_step_45149 : 2 ^ g ≤ G^[3] g := h2g.trans (hmono 1 3 g g (by norm_num) le_rfl)
    have aux_sym_10106 : 10 ^ 6 ≤ G^[3] g := le_trans (by norm_num) (h_step_256 g)
    exact ((h_step_14142 3 g _ _ aux_sym_10106 h_step_45149).2.1).trans (hmono 4 110 g g (by norm_num) le_rfl)

theorem aux_lem_21971 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_30459, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_30459 i j).trans hH,
    fun j => (hBc j).trans hH, he⟩

theorem le_of_number_field_poly_lem_9 {G : ℕ → ℕ} (hrep : auxDef_8623 G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {𝓑 : AuxNs143 F K} {P₀ : F[X][X]} {y : K} {g g' : ℕ} {H₀ H' : ℝ} (aux_sym_2965 : AuxNs302 𝓑 P₀ y g H₀)
    (hg : g ≤ g') (hH : H₀ ≤ H') {f : K} (hf : aux_sym_96 F 𝓑.t y g' H' f) :
    aux_sym_96 F 𝓑.t y (G g') (G g' * (1 + H')) (𝓑.D f) ∧ ∃ B : Set (aux_decl_252 F K), B.encard ≤ G g' ∧
      ∀ O ∉ B, ht (aux_sym_42 O f) ≤ G g' * (1 + H' + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) := by
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g' H' aux_sym_2965.model 𝓑.fld_969
    ⟨aux_sym_2965.degree.1.trans hg, fun i => (aux_sym_2965.degree.2 i).trans hg⟩ (aux_sym_2965.height_le.trans hH)
  obtain ⟨h_step_14142, aux_sym_6647, -⟩ := hab f f hf hf
  refine ⟨h_step_14142 _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  by_cases aux_sym_706 : f = 0
  · refine ⟨∅, by simp, fun O _ => ?_⟩
    rw [aux_sym_706, aux_eq_zero_lem_1500 O, aux_sym_5522]
    have h_step_47210 : 0 ≤ H' := (le_of_number_field_poly_lem_7 P₀).trans (aux_sym_2965.height_le.trans hH)
    have := aux_le_lem_684 (aux_sym_42 O 𝓑.t)
    have := aux_le_lem_684 (aux_sym_42 O y)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · refine ⟨_, aux_sym_6647 aux_sym_706, fun O hO => ?_⟩
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hO
    exact hO.2

theorem of_number_field_lem_70 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g : ℕ}
    {H₀ : ℝ} (h_step_265 : 0 ≤ H₀) {j : ℕ} (hj : j ≤ g) : aux_sym_96 F t y g H₀ (t ^ j) := by
  refine ⟨Polynomial.C (Polynomial.X ^ j), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp,
    fun i l => ?_,
    fun l => ?_, by rw [Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · simpa using hj
    · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [aux_sym_5873]; exact h_step_265
      · rw [aux_sym_5522]; exact h_step_265
    · rw [Polynomial.coeff_zero, aux_sym_5522]; exact h_step_265
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [aux_sym_5873]; exact h_step_265
    · rw [aux_sym_5522]; exact h_step_265

theorem of_poly_lem_126 {G : ℕ → ℕ} (hrep : auxDef_8623 G) (hG : ∀ b, b < G b) {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ : ℝ}
    (aux_sym_2965 : AuxNs302 𝓑 P₀ y g H₀) (hg : 2 ≤ g) :
    aux_sym_96 F 𝓑.t y g H₀ 𝓑.t ∧ ∀ a, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) ∧
      aux_sym_96 F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s a)) := by
  have h_step_265 : 0 ≤ H₀ := (le_of_number_field_poly_lem_7 P₀).trans aux_sym_2965.height_le
  have h_step_2695 : g ≤ G g := (hG g).le
  refine ⟨by simpa using of_number_field_lem_70 (t := 𝓑.t) (y := y) (F := F) h_step_265 (j := 1) (by omega),
    fun a => ?_⟩
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g H₀ aux_sym_2965.model 𝓑.fld_969 aux_sym_2965.degree aux_sym_2965.height_le
  have hj : (a.2 : ℕ) ≤ g := by
    have h1 := a.2.isLt
    have h2 := aux_sym_2965.aux_sym_1636 a.1
    omega
  have hs : aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) :=
    (hab _ _ (of_number_field_lem_70 h_step_265 hj) (aux_sym_2965.basis a.1).2).1 _ (Or.inr (Or.inl rfl))
  refine ⟨hs, ?_⟩
  have aux_sym_4939 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hG g; omega)
  have h_step_789 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  obtain ⟨-, hab'⟩ := hrep F K P₀ 𝓑.t y 𝓑.D (G g) (G g * (1 + H₀)) aux_sym_2965.model 𝓑.fld_969
    ⟨aux_sym_2965.degree.1.trans h_step_2695, fun i => (aux_sym_2965.degree.2 i).trans h_step_2695⟩ (aux_sym_2965.height_le.trans h_step_789)
  exact (hab' _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))

open Height in
theorem log_le_lem_111 {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have aux_sym_8248 : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [aux_sym_8248] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

theorem aux_le_lem_4975 {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => rw [Nat.cast_zero, aux_sym_5522, Nat.cast_zero]
  | succ c ih =>
    have h := log_le_lem_111 (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [aux_sym_5873] at h
    push_cast
    linarith

theorem aux_le_lem_7063 {X Y T H₀ H : ℝ} (hX : 0 ≤ X) (h_step_1663 : X ≤ T) (hY : 0 ≤ Y) (h_step_27748 : Y ≤ T)
    (h_step_265 : 0 ≤ H₀) (h_step_45267 : H₀ ≤ H) : X * (1 + Y * (1 + H₀)) ≤ T * (1 + T * (1 + H)) := by
  have h1 : Y * (1 + H₀) ≤ T * (1 + H) := mul_le_mul h_step_27748 (by linarith) (by linarith) (hY.trans h_step_27748)
  have h2 : 0 ≤ Y * (1 + H₀) := mul_nonneg hY (by linarith)
  exact mul_le_mul h_step_1663 (by linarith) (by linarith) (hX.trans h_step_1663)

theorem aux_le_lem_8022 {X T H₀ H : ℝ} (hX : 0 ≤ X) (h_step_1663 : X ≤ T) (hT : 1 ≤ T) (h_step_265 : 0 ≤ H₀)
    (h_step_45267 : H₀ ≤ H) : X * (1 + H₀) ≤ T * (1 + T * (1 + H)) := by
  refine le_trans ?_ (aux_le_lem_7063 hX h_step_1663 zero_le_one hT h_step_265 h_step_45267)
  nlinarith

theorem of_number_field_lem_12 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {a T G' : ℕ} {b H : ℝ} (h : aux_sym_96 F t y a b f) (ha : a ≤ T) (hb : b ≤ T * (1 + T * (1 + H)))
    (hT : 2 * T ^ 2 ≤ G') (hH : 0 ≤ H) : aux_sym_96 F t y G' (G' * (1 + H)) f := by
  have h_step_23329 : T ≤ T ^ 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) T
  refine aux_lem_21971 h (by omega) (hb.trans ?_)
  have h1 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast h_step_23329
  have h2 : 2 * (T : ℝ) ^ 2 ≤ G' := by exact_mod_cast hT
  have h3 : 0 ≤ (T : ℝ) ^ 2 * H := by positivity
  have h4 : 2 * (T : ℝ) ^ 2 * (1 + H) ≤ G' * (1 + H) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

end AuxNs3019.AuxNs6255.AuxNs5539
