module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly39
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly9

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 NumberField Polynomial IntermediateField AuxNs6183
open scoped NNReal ENNReal
theorem AuxNs6183.aux_le_lem_2183 (hk : AuxStruct341) (h_step_10585 : AuxNs4363) (h_step_9502 : AuxNs5180) (aux_sym_5794 : AuxNs1781)
    (h_step_50015 : subfieldComplexDef_6) (h_step_49761 : complexOptionDef_2) (h_step_10666 : intermediateFieldValuationAlgHomDef_3) (hAdd : valuationDerivationComplexDef) [Algebra aux_sym_7787 ℂ]
    {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {L : aux_decl_563} [NumberField L] {W ι : Type} [AddCommGroup W]
    [Fintype ι] {G δ n : ℕ} (𝒞 : aux_sym_280 A L W ι G δ n) {g : ℕ} {φ : A.auxDef_212} {x : Fin g → A.auxDef_212}
    {F : Type} [Field F] [Algebra aux_sym_7787 F] {ψ : A.auxDef_212 →+* F} {s : aux_sym_3292}
    (hψ : AuxNs3603 (algebraMap K aux_sym_7787) ψ) (hx : AuxNs146 K x) (hT : intermediateFieldDerivationComplexDef_2 A φ x) (w : Valuation ℂ ℝ≥0)
    (b : W) (χ : A.auxDef_212 →+* ℂ) (E : Fin G → Derivation aux_sym_7787 ℂ ℂ) (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent aux_sym_7787 (aux_decl_202 𝒞.p 𝒞.f b)) (hχ : auxDef_6025 (𝒞.down b) χ)
    (hw : ∀ c, w (algebraMap aux_sym_7787 ℂ c) = s.v c)
    (hwu : ∀ y, auxDef_11208 (aux_decl_202 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c)
    (hn : ∀ i, s.v n * w (aux_sym_177 𝒞.p 𝒞.f b i) ≤ 1)
    (hE : ∀ i j, E i (aux_decl_202 𝒞.p 𝒞.f b j) = if i = j then 1 else 0)
    (v : Valuation F ℝ≥0) (t : ℝ≥0) (hN : valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 (ψ φ) (ψ ∘ x)) t) :
    s.v n ^ (4 * g) * t ≤ Finset.univ.sup fun I : Fin g → Fin G => w (aux_sym_42 φ x χ (E ∘ I)) := by
  classical
  set u := aux_decl_202 𝒞.p 𝒞.f b with h_step_24134
  obtain ⟨⟨T, ψ', h_step_13241, aux_sym_4336, h_step_6156⟩, -⟩ := (hk.aux_sym_2018 F s v g).2 _ t hN
  have hbase : ∀ (M : IntermediateField aux_sym_7787 ℂ) e, aux_sym_363 L e ∈ M := fun M e => M.algebraMap_mem _
  set aux_sym_9057 : IntermediateField aux_sym_7787 ℂ := adjoin aux_sym_7787 (Set.range fun e : ι × ι => 𝒞.p b e.1 / 𝒞.p b e.2) with h_step_16121
  have h_step_37158 : Countable aux_sym_9057 := of_complex_lem_677 _
  have h_step_43336 : ∀ y ∈ aux_sym_9057, auxDef_11208 u y := aux_lem_28704 𝒞 hb hu
  have h_step_1998 : ∀ i j, 𝒞.p b i / 𝒞.p b j ∈ aux_sym_9057 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have h_step_43847 : ∀ i, u i ∈ aux_sym_9057 := fun i => h_step_1998 _ _
  have h_step_17398 : ∀ y, χ y ∈ aux_sym_9057 := fun y =>
    ((h_step_50015 K A L W ι G δ n 𝒞).1 aux_sym_9057.toSubfield h_step_37158 (fun e => hbase aux_sym_9057 e)).1 b χ hχ (fun i j => h_step_1998 i j) y
  obtain ⟨a, w', h_step_22780, h_step_19140, h_step_38349⟩ := h_step_10666 F s v g T aux_sym_9057 w h_step_13241 h_step_37158 hw fun y hy => hwu y (h_step_43336 y hy)
  set h_step_32514 : A.auxDef_212 →+* ℂ := (a : F →+* ℂ).comp ψ with h_step_48452
  have h_step_31980 : h_step_32514.comp (algebraMap K A.auxDef_212) = aux_sym_363 K := by
    rw [h_step_48452, RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
  obtain ⟨aux_sym_6463, hPa, -⟩ := (hk.aux_sym_2087 K ℂ A (aux_sym_363 K)).1 h_step_32514 h_step_31980
  set c := b - 𝒞.up aux_sym_6463 with hc
  have hdc : 𝒞.down c = 𝒞.down b - aux_sym_6463 := by rw [hc, map_sub, 𝒞.down_up]
  set aux_sym_7990 : IntermediateField aux_sym_7787 ℂ := adjoin aux_sym_7787 (Set.range fun e : ι × ι => 𝒞.p c e.1 / 𝒞.p c e.2) with hBc
  have h_step_53839 : Countable aux_sym_7990 := of_complex_lem_677 _
  have h_step_27033 : ∀ i j, 𝒞.p c i / 𝒞.p c j ∈ aux_sym_7990 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have h_step_56073 : ∀ y, auxDef_11208 (a ∘ T) (h_step_32514 y) := fun y => of_alg_hom_complex_lem_14 h_step_13241.frame.basis a (ψ y)
  obtain ⟨h_step_12351, h_step_37833⟩ := of_ring_hom_alg_hom_lem_17 hx h_step_32514 h_step_31980
  have h_step_920 : AlgebraicIndependent aux_sym_7787 (Sum.elim u (a ∘ T)) := of_intermediate_field_complex_lem_2 hu aux_sym_9057 h_step_43847 h_step_22780
  have h_step_22282 : AlgebraicIndependent aux_sym_9057 (h_step_32514 ∘ x) :=
    (h_step_9502 (Fin G) (Fin g) u (a ∘ T) aux_sym_9057 h_step_920).1 h_step_43336 (Fin g) (h_step_32514 ∘ x) h_step_12351 fun j => h_step_56073 (x j)
  have h_step_785 : AlgebraicIndependent aux_sym_7787 (Sum.elim u (h_step_32514 ∘ x)) := of_intermediate_field_complex_lem_2 hu aux_sym_9057 h_step_43847 h_step_22282
  have aux_sym_8683 : ∀ (t : Fin g → ℂ), (∀ y, auxDef_11208 t (h_step_32514 y)) →
      ∀ i, IsAlgebraic (adjoin aux_sym_7990 (Set.range t)) (u i) := by
    intro t ht i
    have h_step_44407 := (h_step_50015 K A L W ι G δ n 𝒞).1 (intermediateFieldSubfieldComplexDef_3 aux_sym_7990 t) (of_intermediate_field_complex_lem_9 aux_sym_7990 t)
      fun e => mem_of_intermediate_field_complex_lem_3 t (hbase aux_sym_7990 e)
    have aux_sym_10764 : aux_sym_309 𝒞.p (intermediateFieldSubfieldComplexDef_3 aux_sym_7990 t) (𝒞.up aux_sym_6463) :=
      h_step_44407.2.1 aux_sym_6463 h_step_32514 hPa fun y => mem_of_intermediate_field_complex_lem_2 aux_sym_7990 (ht y)
    have hcM : aux_sym_309 𝒞.p (intermediateFieldSubfieldComplexDef_3 aux_sym_7990 t) c := fun i j => mem_of_intermediate_field_complex_lem_3 t (h_step_27033 i j)
    have h_step_43635 : aux_sym_309 𝒞.p (intermediateFieldSubfieldComplexDef_3 aux_sym_7990 t) b := by
      have h := h_step_44407.2.2 _ _ aux_sym_10764 (h_step_44407.2.2 _ _ (h_step_44407.2.2 _ _ hcM hcM) hcM)
      rwa [show 𝒞.up aux_sym_6463 - ((c - c) - c) = b by rw [hc]; abel] at h
    exact iff_of_intermediate_field_complex_lem.1 (h_step_43635 _ _)
  have hdim : ∀ z : Option (Fin G) → aux_sym_7990, ¬AlgebraicIndependent aux_sym_7787 z := h_step_49761 W ι 𝒞.p G c 𝒞.dependent
  have h_step_5892 : AlgebraicIndependent aux_sym_7990 (a ∘ T) := (h_step_9502 (Fin G) (Fin g) u (a ∘ T) aux_sym_7990 h_step_920).2 hdim (aux_sym_8683 _ h_step_56073)
  have h_step_49936 : AlgebraicIndependent aux_sym_7990 (h_step_32514 ∘ x) :=
    (h_step_9502 (Fin G) (Fin g) u (h_step_32514 ∘ x) aux_sym_7990 h_step_785).2 hdim (aux_sym_8683 _ h_step_37833)
  have hD : ∀ k : Fin g, ∃ D : Derivation aux_sym_7787 ℂ ℂ, (∀ y ∈ aux_sym_7990, D y = 0) ∧
      ∀ j, D ((a ∘ T) j) = if k = j then 1 else 0 := fun k => (h_step_10585 (Fin g) (a ∘ T)).1 aux_sym_7990 _ h_step_5892
  choose D h_step_3241 h_step_24382 using hD
  obtain ⟨h_step_6355, h_step_50931, h_step_35142⟩ := hT.1 aux_sym_6463 h_step_32514 hPa
  have h_step_20579 : h_step_6355.comp (algebraMap K A.auxDef_212) = aux_sym_363 K := ((hk.aux_sym_2087 K ℂ A (aux_sym_363 K)).2.1 _ _ h_step_50931).1
  have h_step_3068 : ∀ y, auxDef_11208 (a ∘ T) (h_step_6355 y) := fun y => aux_sym_4210.1 <|
    (adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact aux_sym_4210.2 (h_step_56073 z))) (h_step_35142 y)
  have h_step_54509 : AlgebraicIndependent aux_sym_9057 (h_step_6355 ∘ x) := (h_step_9502 (Fin G) (Fin g) u (a ∘ T) aux_sym_9057 h_step_920).1 h_step_43336 (Fin g) (h_step_6355 ∘ x)
    (of_ring_hom_alg_hom_lem_17 hx h_step_6355 h_step_20579).1 fun j => h_step_3068 (x j)
  obtain ⟨h_step_38300, h_step_42071, -, -⟩ := hT.2 (-aux_sym_6463) (𝒞.down b) h_step_6355 χ aux_sym_9057 h_step_50931 hχ h_step_17398 h_step_54509
  have h_step_48439 : auxDef_6025 (𝒞.down c) h_step_38300 := by rw [hdc, sub_eq_neg_add]; exact h_step_42071
  have h_step_3992 : ∀ y, h_step_38300 y ∈ aux_sym_7990 := fun y =>
    ((h_step_50015 K A L W ι G δ n 𝒞).1 aux_sym_7990.toSubfield h_step_53839 (fun e => hbase aux_sym_7990 e)).1 c h_step_38300 h_step_48439 (fun i j => h_step_27033 i j) y
  obtain ⟨ζ, hζ, -, h_step_41879⟩ := hT.2 aux_sym_6463 (𝒞.down c) h_step_32514 h_step_38300 aux_sym_7990 hPa h_step_48439 h_step_3992 h_step_49936
  have h_step_5435 : ζ = χ := by
    rw [show aux_sym_6463 + 𝒞.down c = 𝒞.down b by rw [hdc]; abel] at hζ
    exact ((hk.aux_sym_2087 K ℂ A (aux_sym_363 K)).2.1 _ _ hχ).2 ζ hζ
  have h_step_56076 := h_step_41879 D fun k y => h_step_3241 k _ (h_step_3992 y)
  rw [h_step_5435] at h_step_56076
  have h_step_32359 := ((aux_sym_5794 aux_sym_7787 F g (ψ φ) (ψ ∘ x) (a : F →+* ℂ) D w' 1).1 fun k e => by simp).1 ψ' T aux_sym_4336
  have aux_sym_6395 : aux_sym_42 ψ' T (a : F →+* ℂ) D = a ψ' := by
    have h1 : (Matrix.of fun k j => D k (a (T j))) = 1 := by
      ext k j
      simpa [Matrix.one_apply] using h_step_24382 k j
    simp [aux_sym_42, h1]
  have h_step_39939 : w' (aux_sym_42 φ x χ D) = t := by
    have h : aux_sym_42 φ x h_step_32514 D = a ψ' := h_step_32359.trans aux_sym_6395
    rcases h_step_56076 with h' | h' <;> rw [h', h] <;> simp [h_step_19140, h_step_6156]
  have aux_sym_4750 : s.v n ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 𝒞.ne)
  have h_step_41273 : w' (n : ℂ) = s.v n := by
    rw [← map_natCast (algebraMap aux_sym_7787 ℂ) n, h_step_38349 _ (aux_sym_9057.algebraMap_mem _), hw]
  have h3 : ∀ i, w' n * w' (𝒞.p b i) ≤ w' (𝒞.p b (𝒞.f none)) := by
    intro i
    have hr : 𝒞.p b i = aux_sym_177 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := (div_mul_cancel₀ _ hb).symm
    rw [hr, map_mul, ← mul_assoc, h_step_41273, h_step_38349 (aux_sym_177 𝒞.p 𝒞.f b i) (h_step_1998 i _)]
    calc s.v n * w (aux_sym_177 𝒞.p 𝒞.f b i) * w' (𝒞.p b (𝒞.f none)) ≤ 1 * w' (𝒞.p b (𝒞.f none)) := by
          gcongr; exact hn i
      _ = _ := one_mul _
  set aux_sym_7615 : Subfield ℂ := (a : F →+* ℂ).fieldRange ⊓ intermediateFieldSubfieldComplexDef_3 aux_sym_9057 (a ∘ T) with h_step_37978
  have h_step_48309 : Countable aux_sym_7615 := by
    have := of_intermediate_field_complex_lem_9 aux_sym_9057 (a ∘ T)
    exact Function.Injective.countable (f := fun z : aux_sym_7615 => (⟨z.1, (Subfield.mem_inf.1 z.2).2⟩ : intermediateFieldSubfieldComplexDef_3 aux_sym_9057 (a ∘ T)))
      fun z z' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have h_step_29407 := ((h_step_50015 K A L W ι G δ n 𝒞).1 aux_sym_7615 h_step_48309 fun e => Subfield.mem_inf.2
    ⟨⟨algebraMap aux_sym_7787 F (algebraMap L aux_sym_7787 e), by simp⟩, mem_of_intermediate_field_complex_lem_3 _ (hbase aux_sym_9057 e)⟩).2.1 aux_sym_6463 h_step_32514 hPa
    fun y => Subfield.mem_inf.2 ⟨⟨ψ y, rfl⟩, mem_of_intermediate_field_complex_lem_2 aux_sym_9057 (h_step_56073 y)⟩
  have hsum : 𝒞.up aux_sym_6463 + c = b := by rw [hc]; abel
  have aux_sym_1264 : ∀ k i, w' n ^ 4 * w' (D k (u i)) ≤ 1 := by
    intro k i
    have h := hAdd W ι 𝒞.p n (𝒞.up aux_sym_6463) c (𝒞.f none) w' (D k) 𝒞.aux_sym_9801 𝒞.ne (𝒞.aux_sym_6535 _) (𝒞.aux_sym_6535 _)
      (fun i j hij => by
        obtain ⟨y, hy⟩ := (Subfield.mem_inf.1 (h_step_29407 i j)).1
        rw [← hy] at hij ⊢
        refine le_of_valuation_derivation_lem_432 h_step_13241.frame a w' h_step_19140 (D k) (fun j => ?_) y (by simpa [h_step_19140] using hij)
        rw [show a (T j) = (a ∘ T) j from rfl, h_step_24382 k j]
        split_ifs <;> simp)
      (fun i j => h_step_3241 k _ (h_step_27033 i j)) (by rw [hsum]; exact h3) (𝒞.f (some i))
    rw [hsum] at h
    exact h
  set β : ℝ≥0 := (s.v n ^ 4)⁻¹ with hβ
  have hcc : ∀ k i, w' (D k (u i)) ≤ β := by
    intro k i
    have h := aux_sym_1264 k i
    rw [h_step_41273] at h
    rw [hβ, NNReal.le_inv_iff_mul_le (pow_ne_zero _ aux_sym_4750), mul_comm]
    exact h
  have hchain : ∀ k j, D k (χ (x j)) = ∑ i, D k (u i) * E i (χ (x j)) := by
    intro k j
    have h0 := ((h_step_10585 (Fin G) u).2 (D k - ∑ i, D k (u i) • E i) _ (h_step_43336 _ (h_step_17398 (x j)))).1 fun j' => by
      simp [hE, Finset.sum_ite_eq']
    simpa [sub_eq_zero] using h0
  have h_step_24508 := (aux_sym_5794 K A.auxDef_212 g φ x χ D w' β).2 G E (fun k i => D k (u i)) hcc hchain
  have h_step_5076 : ∀ i y, E i (χ y) ∈ aux_sym_9057 := fun i y =>
    ((h_step_10585 (Fin G) u).2 (E i) (χ y) (h_step_43336 _ (h_step_17398 y))).2 aux_sym_9057
      (fun j => ⟨h_step_43847 j, by rw [hE]; split_ifs; exacts [one_mem _, zero_mem _]⟩) (h_step_17398 y)
  have h_step_41270 : ∀ I : Fin g → Fin G, aux_sym_42 φ x χ (E ∘ I) ∈ aux_sym_9057 := by
    intro I
    refine mul_mem (h_step_17398 φ) ?_
    have h : (Matrix.of fun k j => (E ∘ I) k (χ (x j))) =
        (algebraMap aux_sym_9057 ℂ).mapMatrix (Matrix.of fun k j => (⟨_, h_step_5076 (I k) (x j)⟩ : aux_sym_9057)) := by
      ext; rfl
    rw [h, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have hsup : (Finset.univ.sup fun I : Fin g → Fin G => w' (aux_sym_42 φ x χ (E ∘ I))) =
      Finset.univ.sup fun I : Fin g → Fin G => w (aux_sym_42 φ x χ (E ∘ I)) :=
    Finset.sup_congr rfl fun I _ => h_step_38349 _ (h_step_41270 I)
  rw [h_step_39939, hsup] at h_step_24508
  calc s.v n ^ (4 * g) * t ≤ s.v n ^ (4 * g) * (β ^ g * _) := by gcongr
    _ = _ := by rw [← mul_assoc, hβ, inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ aux_sym_4750), one_mul]

theorem aux_lem_21565 : AuxStruct341 → AuxNs4363 → AuxNs5180 → AuxNs1781 → subfieldComplexDef_6 → complexOptionDef_2 → intermediateFieldValuationAlgHomDef_3 →
    valuationDerivationComplexDef → AuxNs332 := by
  intro hk h_step_10585 h_step_9502 aux_sym_5794 h_step_50015 h_step_49761 h_step_10666 hAdd
  unfold AuxNs332 numberFieldRingHomAlgHomDef_4 numberFieldComplexDef_3
  intro _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _ ψ s hψ hx hT w b χ E hb hu hχ hw hwu hn hE
  rw [valuationEnnrealNnrealDef, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hN => ?_
  exact_mod_cast AuxNs6183.aux_le_lem_2183 hk h_step_10585 h_step_9502 aux_sym_5794 h_step_50015 h_step_49761 h_step_10666 hAdd 𝒞 hψ hx hT w b χ E hb hu hχ hw hwu hn hE v t hN

end aux_sym_5167.aux_sym_6953.AuxNs108
