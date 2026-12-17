module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler22
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe42
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892
open IntermediateFieldNumberFieldNs31 IntermediateFieldNumberFieldNs47


private lemma poly_sum_eq_zero_of_number_field_lem (h_step_22745 : AuxNs1781) (h_step_49295 : kaehlerSubmoduleLinIndepDef_2) (h_step_45562 : aux_decl_755 aux_decl_521)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K) (y : K) (H : ℝ)
    (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M))
    (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73) (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F) (i₀ : M)
    (hK : AuxNs699 F K) (aux_sym_4595 : 𝓑.auxDef_101) (hi₀ : i₀ ∉ insert o (Set.range j))
    (aux_sym_7039 : ∀ i, AuxNs5089 𝓑 y H (x i)) (hz : DerivationAlgHomStruct2 P z (Sum.elim q x))
    (aux_sym_6395 : (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0)
    (h_step_12727 : ∀ a, z.val (aux_sym_5765 P j a o) ≠ 0)
    (h_step_52168 : ∀ i ∉ insert o (Set.range j),
      z.val (aux_sym_5765 P j a₀ i) ≠ 0 ∧ z.val (AuxNs336 P j o a₀ a₁ i) ≠ 0) :
    ∃ (aux_sym_4881 : F[X][X]) (aux_sym_7758 aux_sym_7479 : K) (e : ℕ) (eqv : Fin (aux_sym_2928 F K) ≃ 𝓑.AuxNs73),
      e ≤ aux_decl_521 (aux_sym_2928 F K) ∧
      AuxNs6188 aux_sym_4881 aux_sym_7758 aux_sym_7479 ∧ auxDef_682 aux_sym_4881 (aux_decl_521 (aux_sym_2928 F K)) ∧ aux_sym_4881.IsPrimitive ∧
      ∀ i ∉ insert o (Set.range j), aux_sym_4881.evalEval (z.val (aux_sym_177 P j o a₀ a₁ i))
        (∑ a : Fin (aux_sym_2928 F K), (e : F) ^ (a : ℕ) *
          (z.val (AuxNs336 P j o a₀ a₁ i₀) / z.val (AuxNs336 P j o a₀ a₁ i) *
            z.val (aux_sym_177 P j o a₀ (eqv a) i))) = 0 := by
  classical
  have hφ : ∀ i, ∃ φ : (x i).1 →+* F, (∀ f : (x i).1, φ f = aux_sym_42 (x i) f) ∧
      (∀ c : F, aux_sym_42 (x i) (algebraMap F K c) = c) ∧ ∀ f, aux_sym_42 (x i) f ≠ 0 → f⁻¹ ∈ (x i).1 :=
    fun i => (h_step_22745 F K).1 (x i)
  choose φ h_step_5731 hφc h_step_5317 using hφ
  obtain ⟨h_step_52664, -, -, hgen, hbij⟩ := h_step_49295 F K 𝓑
  have h_step_18697 : aux_sym_2928 F K = Fintype.card 𝓑.AuxNs73 := hgen aux_sym_4595
  have h_step_2278 : ∀ g : K, KaehlerDifferential.D F K g = 𝓑.D g • KaehlerDifferential.D F K 𝓑.t :=
      fun g => by
    obtain ⟨h, hh⟩ := hbij.2 (KaehlerDifferential.D F K g)
    have := congrArg 𝓑.D.liftKaehlerDifferential hh
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, 𝓑.fld_969, smul_eq_mul,
      mul_one] at this
    rw [← hh, this]
  have ht_mem : ∀ i, 𝓑.t ∈ (x i).1 := fun i => ((aux_sym_7039 i).2.2 𝓑.t (Or.inl rfl)).1
  have hs_mem : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem (ht_mem i) _) ((aux_sym_7039 i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have h_step_36005 : ∀ i b, 𝓑.D (𝓑.s b) ∈ (x i).1 := fun i b => (aux_sym_7039 i).1 _ (hs_mem i b)
  have h_step_18442 : ∀ i (c : F), algebraMap F K c ∈ (x i).1 := fun i c => (x i).2.1 c
  have aux_sym_7047 : ∀ i b, P.x (.inr i) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.s b)) = aux_sym_42 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) _ (hs_mem i b)
  have h_step_22178 : ∀ i b, P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) = aux_sym_42 (x i) (𝓑.D (𝓑.s b)) :=
    fun i b => hz.mem (.inr i) _ (h_step_36005 i b)
  set V : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 F := Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b) with hV
  have hγ : ∀ a b, matrixDef_7 P j a b ∈ z.A ∧ z.val (matrixDef_7 P j a b) = V⁻¹ a b := by
    intro a b
    let aux_sym_8669 : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 z.A := fun b' c => ⟨aux_sym_317 P (.inr (j c)) b', (aux_sym_7047 (j c) b').1⟩
    have h2 : z.φ.mapMatrix aux_sym_8669 = V := by
      ext b' c
      change z.φ ⟨_, (aux_sym_7047 (j c) b').1⟩ = aux_sym_42 (x (j c)) (𝓑.s b')
      rw [← aux_eq_lem_12348 z (aux_sym_7047 (j c) b').1]
      exact (aux_sym_7047 (j c) b').2
    have h_step_37899 : z.val (aux_sym_8669.det : P.L) = V.det := by
      rw [aux_eq_lem_12348 z aux_sym_8669.det.2, ← h2, ← RingHom.map_det]
    have hinv : (aux_sym_8669.det : P.L)⁻¹ ∈ z.A := hz.inv _ aux_sym_8669.det.2 (by rw [h_step_37899]; exact aux_sym_6395)
    have hdc : matrixDef_7 P j a b = (aux_sym_8669.det : P.L)⁻¹ * (aux_sym_8669.adjugate a b : P.L) := by
      have h1 : (Matrix.of fun b' c => aux_sym_317 P (.inr (j c)) b') = z.A.subtype.mapMatrix aux_sym_8669 := rfl
      simp only [matrixDef_7, h1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hdc]
    refine ⟨mul_mem hinv (aux_sym_8669.adjugate a b).2, ?_⟩
    rw [aux_eq_lem_13879 z hinv (aux_sym_8669.adjugate a b).2,
      aux_eq_lem_6476 z aux_sym_8669.det.2 hinv (by rw [h_step_37899]; exact aux_sym_6395), h_step_37899,
      aux_eq_lem_12348 z (aux_sym_8669.adjugate a b).2, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, ← h2, ← RingHom.map_adjugate]
    rfl
  have h_step_31238 : ∀ a i, aux_sym_5765 P j a i ∈ z.A ∧
      z.val (aux_sym_5765 P j a i) = ∑ b, V⁻¹ a b * aux_sym_42 (x i) (𝓑.s b) := by
    intro a i
    have h := sum_eq_of_finset_lem_134 z Finset.univ (fun b => matrixDef_7 P j a b * aux_sym_317 P (.inr i) b)
      (fun b _ => mul_mem (hγ a b).1 (aux_sym_7047 i b).1)
    refine ⟨h.1, ?_⟩
    rw [aux_sym_5765, h.2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aux_eq_lem_13879 z (b := aux_sym_317 P (.inr i) b) (hγ a b).1 (aux_sym_7047 i b).1, (hγ a b).2]
    exact congrArg (V⁻¹ a b * ·) (aux_sym_7047 i b).2
  have h_step_9619 : ∀ a, ∀ i ∉ Set.range j, P.pd (.inr i) (aux_sym_5765 P j a i) ∈ z.A ∧
      z.val (P.pd (.inr i) (aux_sym_5765 P j a i)) = ∑ b, V⁻¹ a b * aux_sym_42 (x i) (𝓑.D (𝓑.s b)) := by
    intro a i hi
    rw [IntermediateFieldDerivationNs48.sum_eq_lem_284 P j hi]
    have h := sum_eq_of_finset_lem_134 z Finset.univ (fun b => matrixDef_7 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)))
      (fun b _ => mul_mem (hγ a b).1 (h_step_22178 i b).1)
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    rw [aux_eq_lem_13879 z (hγ a b).1 (h_step_22178 i b).1, (hγ a b).2, (h_step_22178 i b).2]
  let l : 𝓑.AuxNs73 → K := fun a => ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.s b
  have hl : ∀ a i, l a ∈ (x i).1 ∧ aux_sym_42 (x i) (l a) = z.val (aux_sym_5765 P j a i) := by
    intro a i
    have h := sum_eq_of_finset_lem_62 (h_step_5731 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.s b)
      (fun b _ => mul_mem (h_step_18442 i _) (hs_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(h_step_31238 a i).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aux_eq_lem_8021 (h_step_5731 i) (h_step_18442 i _) (hs_mem i b), hφc]
  have h_step_30263 : ∀ a, 𝓑.D (l a) = ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b) := by
    intro a
    simp only [l, map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
      add_zero]
  have h_step_44293 : ∀ a, ∀ i ∉ Set.range j, 𝓑.D (l a) ∈ (x i).1 ∧
      aux_sym_42 (x i) (𝓑.D (l a)) = z.val (P.pd (.inr i) (aux_sym_5765 P j a i)) := by
    intro a i hi
    rw [h_step_30263]
    have h := sum_eq_of_finset_lem_62 (h_step_5731 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b))
      (fun b _ => mul_mem (h_step_18442 i _) (h_step_36005 i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(h_step_9619 a i hi).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aux_eq_lem_8021 (h_step_5731 i) (h_step_18442 i _) (h_step_36005 i b), hφc]
  have h_step_29675 : ∀ a i, z.val (aux_sym_5765 P j a i) ≠ 0 → (aux_sym_5765 P j a i)⁻¹ ∈ z.A ∧
      z.val (aux_sym_5765 P j a i)⁻¹ = (z.val (aux_sym_5765 P j a i))⁻¹ := fun a i h =>
    ⟨hz.inv _ (h_step_31238 a i).1 h, aux_eq_lem_6476 z (h_step_31238 a i).1 (hz.inv _ (h_step_31238 a i).1 h) h⟩
  have aux_sym_8683 : ∀ a i, z.val (aux_sym_5765 P j a₀ i) ≠ 0 → aux_sym_177 P j o a₀ a i ∈ z.A ∧
      z.val (aux_sym_177 P j o a₀ a i) = z.val (aux_sym_5765 P j a i) / z.val (aux_sym_5765 P j a o) /
        (z.val (aux_sym_5765 P j a₀ i) / z.val (aux_sym_5765 P j a₀ o)) := by
    intro a i hi
    obtain ⟨m1, v1⟩ := h_step_29675 a o (h_step_12727 a)
    obtain ⟨aux_sym_1112, v2⟩ := h_step_29675 a₀ o (h_step_12727 a₀)
    have aux_sym_9946 : aux_sym_5765 P j a₀ i * (aux_sym_5765 P j a₀ o)⁻¹ ∈ z.A := mul_mem (h_step_31238 a₀ i).1 aux_sym_1112
    have v3 : z.val (aux_sym_5765 P j a₀ i * (aux_sym_5765 P j a₀ o)⁻¹) ≠ 0 := by
      rw [aux_eq_lem_13879 z (h_step_31238 a₀ i).1 aux_sym_1112, v2]
      exact mul_ne_zero hi (inv_ne_zero (h_step_12727 a₀))
    have aux_sym_3185 := hz.inv _ aux_sym_9946 v3
    have e : aux_sym_177 P j o a₀ a i = aux_sym_5765 P j a i * (aux_sym_5765 P j a o)⁻¹ *
        (aux_sym_5765 P j a₀ i * (aux_sym_5765 P j a₀ o)⁻¹)⁻¹ := by
      simp only [aux_sym_177, div_eq_mul_inv]
    rw [e]
    refine ⟨mul_mem (mul_mem (h_step_31238 a i).1 m1) aux_sym_3185, ?_⟩
    rw [aux_eq_lem_13879 z (mul_mem (h_step_31238 a i).1 m1) aux_sym_3185, aux_eq_lem_13879 z (h_step_31238 a i).1 m1, aux_eq_lem_6476 z aux_sym_9946 aux_sym_3185 v3,
      aux_eq_lem_13879 z (h_step_31238 a₀ i).1 aux_sym_1112, v1, v2]
    simp only [div_eq_mul_inv]
  have h_step_42606 : ∀ i, i ≠ o → i ∉ Set.range j → aux_sym_5765 P j a₀ i ≠ 0 →
      aux_sym_5765 P j a₁ o ≠ 0 → aux_sym_5765 P j a₀ o ≠ 0 →
      AuxNs336 P j o a₀ a₁ i * aux_sym_5765 P j a₀ i ^ 3 * aux_sym_5765 P j a₁ o =
        aux_sym_5765 P j a₀ o * (P.pd (.inr i) (aux_sym_5765 P j a₁ i) * aux_sym_5765 P j a₀ i -
          aux_sym_5765 P j a₁ i * P.pd (.inr i) (aux_sym_5765 P j a₀ i)) := by
    intro i h_step_8510 hi h0 h1 h2
    have hr : aux_sym_177 P j o a₀ a₁ i =
        aux_sym_5765 P j a₀ o / aux_sym_5765 P j a₁ o * aux_sym_5765 P j a₁ i / aux_sym_5765 P j a₀ i := by
      simp only [aux_sym_177, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hκ : P.pd (.inr i) (aux_sym_5765 P j a₀ o / aux_sym_5765 P j a₁ o) = 0 := by
      simp [Derivation.leibniz_div, IntermediateFieldDerivationNs48.aux_eq_zero_lem_1951 P j hi h_step_8510]
    rw [AuxNs336, hr, Derivation.leibniz_div, Derivation.leibniz, hκ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h_step_50580 : ∀ i ∉ insert o (Set.range j), i ≠ o ∧ i ∉ Set.range j := fun i hi =>
    ⟨fun h => hi (h ▸ Set.mem_insert _ _), fun h => hi (Set.mem_insert_of_mem _ h)⟩
  have h_step_44231 : ∀ i ∉ insert o (Set.range j), AuxNs336 P j o a₀ a₁ i ∈ z.A ∧
      z.val (AuxNs336 P j o a₀ a₁ i) * z.val (aux_sym_5765 P j a₀ i) ^ 3 * z.val (aux_sym_5765 P j a₁ o) =
        z.val (aux_sym_5765 P j a₀ o) * (z.val (P.pd (.inr i) (aux_sym_5765 P j a₁ i)) *
          z.val (aux_sym_5765 P j a₀ i) - z.val (aux_sym_5765 P j a₁ i) *
            z.val (P.pd (.inr i) (aux_sym_5765 P j a₀ i))) := by
    intro i hi
    obtain ⟨h_step_8510, hij⟩ := h_step_50580 i hi
    have h0 := (h_step_52168 i hi).1
    have aux_sym_1372 := (aux_sym_8683 a₁ i h0).1
    have aux_sym_3 := (h_step_29675 a₀ i h0).1
    have ms : AuxNs336 P j o a₀ a₁ i ∈ z.A := by
      rw [AuxNs336, div_eq_mul_inv]
      exact mul_mem (hz.aux_sym_940 _ _ aux_sym_1372) aux_sym_3
    refine ⟨ms, ?_⟩
    have e := congrArg z.val (h_step_42606 i h_step_8510 hij (aux_ne_zero_lem_368 z h0)
      (aux_ne_zero_lem_368 z (h_step_12727 a₁))
      (aux_ne_zero_lem_368 z (h_step_12727 a₀)))
    have m0 := (h_step_31238 a₀ i).1
    have m1 := (h_step_31238 a₁ i).1
    have p0 := (h_step_9619 a₀ i hij).1
    have p1 := (h_step_9619 a₁ i hij).1
    rwa [aux_eq_lem_13879 z (mul_mem ms (pow_mem m0 3)) (h_step_31238 a₁ o).1, aux_eq_lem_13879 z ms (pow_mem m0 3),
      aux_eq_lem_11226 z m0, aux_eq_lem_13879 z (h_step_31238 a₀ o).1 (sub_mem (mul_mem p1 m0) (mul_mem m1 p0)),
      aux_eq_lem_9366 z (mul_mem p1 m0) (mul_mem m1 p0), aux_eq_lem_13879 z p1 m0, aux_eq_lem_13879 z m1 p0] at e
  set κ : F := z.val (aux_sym_5765 P j a₀ o) / z.val (aux_sym_5765 P j a₁ o) with hκ
  set aux_sym_7758 : K := algebraMap F K κ * l a₁ / l a₀ with aux_sym_1270
  have h_step_17229 : ∀ i ∉ insert o (Set.range j), aux_sym_42 (x i) (l a₀) ≠ 0 := fun i hi => by
    rw [(hl a₀ i).2]
    exact (h_step_52168 i hi).1
  have h_step_51346 : l a₀ ≠ 0 := aux_ne_zero_lem_751 (h_step_5731 i₀) (h_step_17229 i₀ hi₀)
  have h_step_12113 : ∀ i ∉ insert o (Set.range j), (l a₀)⁻¹ ∈ (x i).1 ∧
      aux_sym_42 (x i) (l a₀)⁻¹ = (aux_sym_42 (x i) (l a₀))⁻¹ := fun i hi =>
    ⟨h_step_5317 i _ (h_step_17229 i hi), aux_eq_lem_4629 (h_step_5731 i) (hl a₀ i).1 (h_step_5317 i _ (h_step_17229 i hi)) (h_step_17229 i hi)⟩
  have h_step_29024 : ∀ i ∉ insert o (Set.range j), aux_sym_7758 ∈ (x i).1 ∧
      aux_sym_42 (x i) aux_sym_7758 = z.val (aux_sym_177 P j o a₀ a₁ i) := by
    intro i hi
    have e : aux_sym_7758 = algebraMap F K κ * l a₁ * (l a₀)⁻¹ := by rw [aux_sym_1270, div_eq_mul_inv]
    rw [e]
    have m := mul_mem (h_step_18442 i κ) (hl a₁ i).1
    refine ⟨mul_mem m (h_step_12113 i hi).1, ?_⟩
    rw [aux_eq_lem_8021 (h_step_5731 i) m (h_step_12113 i hi).1, aux_eq_lem_8021 (h_step_5731 i) (h_step_18442 i κ) (hl a₁ i).1, hφc,
      (h_step_12113 i hi).2, (hl a₁ i).2, (hl a₀ i).2, (aux_sym_8683 a₁ i (h_step_52168 i hi).1).2, hκ]
    have := h_step_12727 a₀
    have := h_step_12727 a₁
    have := (h_step_52168 i hi).1
    field_simp
  have h_step_9473 : 𝓑.D aux_sym_7758 * l a₀ ^ 2 =
      algebraMap F K κ * (𝓑.D (l a₁) * l a₀ - l a₁ * 𝓑.D (l a₀)) := by
    rw [aux_sym_1270, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h_step_18908 : ∀ i ∉ insert o (Set.range j), 𝓑.D aux_sym_7758 ∈ (x i).1 ∧
      aux_sym_42 (x i) (𝓑.D aux_sym_7758) = z.val (AuxNs336 P j o a₀ a₁ i) * z.val (aux_sym_5765 P j a₀ i) := by
    intro i hi
    obtain ⟨h_step_8510, hij⟩ := h_step_50580 i hi
    have aux_sym_4757 := (aux_sym_7039 i).1 _ (h_step_29024 i hi).1
    refine ⟨aux_sym_4757, ?_⟩
    have e := congrArg (aux_sym_42 (x i)) h_step_9473
    obtain ⟨m0, v0⟩ := hl a₀ i
    obtain ⟨m1, v1⟩ := hl a₁ i
    obtain ⟨d0, aux_sym_6643⟩ := h_step_44293 a₀ i hij
    obtain ⟨d1, aux_sym_3055⟩ := h_step_44293 a₁ i hij
    rw [aux_eq_lem_8021 (h_step_5731 i) aux_sym_4757 (pow_mem m0 2), aux_eq_lem_15458 (h_step_5731 i) m0,
      aux_eq_lem_8021 (h_step_5731 i) (h_step_18442 i κ) (sub_mem (mul_mem d1 m0) (mul_mem m1 d0)), hφc,
      aux_eq_lem_15859 (h_step_5731 i) (mul_mem d1 m0) (mul_mem m1 d0), aux_eq_lem_8021 (h_step_5731 i) d1 m0,
      aux_eq_lem_8021 (h_step_5731 i) m1 d0, v0, v1, aux_sym_6643, aux_sym_3055] at e
    have hs := (h_step_44231 i hi).2
    have h0 := (h_step_52168 i hi).1
    have h1 := h_step_12727 a₁
    have h2 := h_step_12727 a₀
    rw [hκ] at e
    have key : (aux_sym_42 (x i) (𝓑.D aux_sym_7758) - z.val (AuxNs336 P j o a₀ a₁ i) * z.val (aux_sym_5765 P j a₀ i)) *
        (z.val (aux_sym_5765 P j a₀ i) ^ 2 * z.val (aux_sym_5765 P j a₁ o)) = 0 := by
      field_simp at e
      linear_combination e - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h1))
  have h_step_28737 : 𝓑.D aux_sym_7758 ≠ 0 := aux_ne_zero_lem_751 (h_step_5731 i₀) (by
    rw [(h_step_18908 i₀ hi₀).2]
    exact mul_ne_zero (h_step_52168 i₀ hi₀).2 (h_step_52168 i₀ hi₀).1)
  have aux_sym_6778 : Transcendental F aux_sym_7758 := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 _ halg
    exact h_step_28737 (by rw [← hc]; exact 𝓑.D.map_algebraMap c)
  have hreg : ∀ (c : F) (a : 𝓑.AuxNs73),
      (algebraMap F K c * l a) • KaehlerDifferential.D F K 𝓑.t ∈ aux_decl_512 F K := by
    intro c a
    simp only [l, Finset.mul_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_assoc, ← map_mul, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (aux_sym_4595 b)
  have h_step_20006 : ∀ (f : K) (c : F) (a : 𝓑.AuxNs73), f * 𝓑.D aux_sym_7758 = algebraMap F K c * l a →
      AuxNs19 F aux_sym_7758 f := fun f c a hf => by
    unfold AuxNs19
    rw [h_step_2278 aux_sym_7758, smul_smul, hf]
    exact hreg c a
  set s : K := l a₀ / 𝓑.D aux_sym_7758 with h_step_18713
  have hs0 : s ≠ 0 := div_ne_zero h_step_51346 h_step_28737
  have h_step_27461 : AuxNs19 F aux_sym_7758 s :=
    h_step_20006 s 1 a₀ (by rw [h_step_18713, div_mul_cancel₀ _ h_step_28737, map_one, one_mul])
  have h_step_47395 : AuxNs19 F aux_sym_7758 (aux_sym_7758 * s) := h_step_20006 _ κ a₁ (by
    rw [h_step_18713, mul_assoc, div_mul_cancel₀ _ h_step_28737, aux_sym_1270, div_mul_cancel₀ _ h_step_51346])
  set scale : 𝓑.AuxNs73 → F := fun a => z.val (AuxNs336 P j o a₀ a₁ i₀) * z.val (aux_sym_5765 P j a₀ o) /
    z.val (aux_sym_5765 P j a o) with h_step_184
  have aux_sym_3318 : ∀ a, scale a ≠ 0 := fun a =>
    div_ne_zero (mul_ne_zero (h_step_52168 i₀ hi₀).2 (h_step_12727 a₀)) (h_step_12727 a)
  set σ' : 𝓑.AuxNs73 → K := fun a => algebraMap F K (scale a) * l a / 𝓑.D aux_sym_7758 with h_step_55566
  have h_step_22351 : ∀ a, AuxNs19 F aux_sym_7758 (σ' a) := fun a => h_step_20006 _ (scale a) a (div_mul_cancel₀ _ h_step_28737)
  have h_step_3057 : LinearIndependent F σ' := by
    rw [Fintype.linearIndependent_iff] at h_step_52664 ⊢
    intro g hg a
    have h1 : ∀ a, g a • σ' a * 𝓑.D aux_sym_7758 = ∑ b, algebraMap F K (g a * scale a * V⁻¹ a b) * 𝓑.s b := by
      intro a
      rw [smul_mul_assoc, h_step_55566, div_mul_cancel₀ _ h_step_28737, Algebra.smul_def, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      ring
    have h2 : ∑ b, (∑ a, g a * scale a * V⁻¹ a b) • 𝓑.s b = 0 := by
      have h3 : (∑ a, g a • σ' a) * 𝓑.D aux_sym_7758 = 0 := by rw [hg, zero_mul]
      rw [Finset.sum_mul] at h3
      simp only [h1] at h3
      rw [Finset.sum_comm] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => Algebra.smul_def _ _
    have h3 := h_step_52664 _ h2
    have aux_sym_6589 : Matrix.vecMul (fun a => g a * scale a) V⁻¹ = 0 := funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using h3 b
    have h4 : Matrix.vecMul (Matrix.vecMul (fun a => g a * scale a) V⁻¹) V = Matrix.vecMul 0 V := by
      rw [aux_sym_6589]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr aux_sym_6395),
      Matrix.vecMul_one,
      Matrix.zero_vecMul] at h4
    exact (mul_eq_zero.mp (congrFun h4 a)).resolve_right (aux_sym_3318 a)
  let eqv : Fin (aux_sym_2928 F K) ≃ 𝓑.AuxNs73 := (finCongr h_step_18697).trans (Fintype.equivFin _).symm
  obtain ⟨e, aux_sym_4881, he, h_step_22058, aux_sym_8921, hprim⟩ := h_step_45562 F K hK aux_sym_7758 s aux_sym_6778 hs0 h_step_27461 h_step_47395 (σ' ∘ eqv)
    (h_step_3057.comp _ eqv.injective) (fun a => h_step_22351 (eqv a))
  refine ⟨aux_sym_4881, aux_sym_7758, _, e, eqv, he, h_step_22058, aux_sym_8921, hprim, fun i hi => ?_⟩
  obtain ⟨aux_sym_1716, h_step_17183⟩ := h_step_29024 i hi
  obtain ⟨aux_sym_4757, aux_sym_7406⟩ := h_step_18908 i hi
  have hD0 : aux_sym_42 (x i) (𝓑.D aux_sym_7758) ≠ 0 := by
    rw [aux_sym_7406]
    exact mul_ne_zero (h_step_52168 i hi).2 (h_step_52168 i hi).1
  have h_step_38822 : (𝓑.D aux_sym_7758)⁻¹ ∈ (x i).1 := h_step_5317 i _ hD0
  have h_step_47140 := aux_eq_lem_4629 (h_step_5731 i) aux_sym_4757 h_step_38822 hD0
  have h_step_19508 : ∀ a, σ' a ∈ (x i).1 ∧ aux_sym_42 (x i) (σ' a) =
      z.val (AuxNs336 P j o a₀ a₁ i₀) / z.val (AuxNs336 P j o a₀ a₁ i) * z.val (aux_sym_177 P j o a₀ a i) := by
    intro a
    have e1 : σ' a = algebraMap F K (scale a) * l a * (𝓑.D aux_sym_7758)⁻¹ := div_eq_mul_inv _ _
    have m := mul_mem (h_step_18442 i (scale a)) (hl a i).1
    rw [e1]
    refine ⟨mul_mem m h_step_38822, ?_⟩
    rw [aux_eq_lem_8021 (h_step_5731 i) m h_step_38822, aux_eq_lem_8021 (h_step_5731 i) (h_step_18442 i _) (hl a i).1, hφc, h_step_47140, aux_sym_7406,
      (hl a i).2, (aux_sym_8683 a i (h_step_52168 i hi).1).2, h_step_184]
    have := h_step_12727 a
    have := h_step_12727 a₀
    have := (h_step_52168 i hi).1
    have := (h_step_52168 i hi).2
    field_simp
  have aux_sym_5406 : ∀ m : ℕ, (e : K) ^ m ∈ (x i).1 ∧ aux_sym_42 (x i) ((e : K) ^ m) = (e : F) ^ m := by
    intro m
    have h : (e : K) ^ m = algebraMap F K ((e : F) ^ m) := by simp
    rw [h]
    exact ⟨h_step_18442 i _, hφc i _⟩
  have aux_sym_3988 := sum_eq_of_finset_lem_62 (h_step_5731 i) Finset.univ
    (fun a : Fin (aux_sym_2928 F K) => (σ' ∘ eqv) a * (e : K) ^ a.val)
    (fun a _ => mul_mem (h_step_19508 (eqv a)).1 (aux_sym_5406 a.val).1)
  have h_step_7688 := eq_zero_of_poly_alg_hom_lem_2 (h_step_5731 i) (hφc i) aux_sym_4881 aux_sym_1716 aux_sym_3988.1 h_step_22058.root
  rw [h_step_17183, aux_sym_3988.2] at h_step_7688
  convert h_step_7688 using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, aux_eq_lem_8021 (h_step_5731 i) (h_step_19508 (eqv a)).1 (aux_sym_5406 a.val).1, (aux_sym_5406 a.val).2,
    (h_step_19508 (eqv a)).2, mul_comm]

theorem aux_lem_23705 : auxDef_5221 := by
  intro h_step_22745 h_step_49295 h_step_45562 G G' hL F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hK aux_sym_4595 _ hcard aux_sym_7039 hz aux_sym_6395
    h_step_12727 h_step_52168
  classical
  obtain ⟨-, -, -, hgen, -⟩ := h_step_49295 F K 𝓑
  have h_step_13974 : aux_sym_2928 F K = Fintype.card 𝓑.AuxNs73 := hgen aux_sym_4595
  let good : Finset M := Finset.univ.filter fun i => i ∉ insert o (Set.range j)
  have h_step_10120 : 2 * aux_decl_521 (aux_sym_2928 F K) ^ 2 + 1 ≤ good.card := by
    have h1 : (insert o (Finset.univ.map j)).card ≤ Fintype.card 𝓑.AuxNs73 + 1 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_map, Finset.card_univ])
    have h2 : Finset.univ \ insert o (Finset.univ.map j) ⊆ good := fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        not_or, not_exists] at hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_range, not_or, not_exists]
      exact ⟨hi.1, fun x hx => hi.2 x (by simpa using hx)⟩
    have h3 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset M))
      (t := insert o (Finset.univ.map j))
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ] at h3
    generalize aux_decl_521 (aux_sym_2928 F K) ^ 2 = r at *
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  have hgd : ∀ {i}, i ∈ good → i ∉ insert o (Set.range j) := fun hi => (Finset.mem_filter.mp hi).2
  have hi₀' := hgd hi₀
  obtain ⟨aux_sym_4881, aux_sym_7758, aux_sym_7479, e, eqv, he, hM, hD, hP, h_step_2799⟩ :=
    poly_sum_eq_zero_of_number_field_lem h_step_22745 h_step_49295 h_step_45562 𝓑 y H q M P j o a₀ a₁ x z i₀ hK aux_sym_4595 hi₀' aux_sym_7039 hz aux_sym_6395 h_step_12727
      (fun i hi => ⟨(h_step_52168 i hi).1, (h_step_52168 i hi).2.1⟩)
  have hconst := aux_le_lem_5416 hL (aux_sym_2928 F K)
  generalize hn : aux_decl_521 (aux_sym_2928 F K) = n at he hD h_step_10120 hconst ⊢
  obtain ⟨pt⟩ : Nonempty (Fin (2 * n ^ 2 + 1) ↪ good) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h_step_10120)
  let p : Fin (2 * n ^ 2 + 1) → F × F := fun m =>
    (z.val (aux_sym_177 P j o a₀ a₁ (pt m)), ∑ a : Fin (aux_sym_2928 F K), (e : F) ^ (a : ℕ) *
      (z.val (AuxNs336 P j o a₀ a₁ i₀) / z.val (AuxNs336 P j o a₀ a₁ (pt m)) *
        z.val (aux_sym_177 P j o a₀ (eqv a) (pt m))))
  have hB : 0 ≤ B := (aux_le_lem_3525 _).trans ((h_step_52168 i₀ hi₀').2.2.1 a₀)
  have h_step_20859 : Function.Injective (Prod.fst ∘ p) := by
    intro m m' hmm
    by_contra aux_sym_8036
    have hne' : (pt m : M) ≠ pt m' := fun h => aux_sym_8036 (pt.injective (Subtype.ext h))
    exact ((h_step_52168 _ (hgd (pt m).2)).2.2.2 _ (hgd (pt m').2)).1 hne' hmm
  obtain ⟨aux_sym_1921, h_step_5525⟩ : ∃ aux_sym_1921 : ℕ, aux_sym_1921 = aux_sym_2928 F K ^ 2 * n + 2 * aux_sym_2928 F K + 1 := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ aux_sym_1921 := by
    rw [h_step_5525]
    exact_mod_cast Nat.le_add_left 1 _
  have hh : ∀ m, ht (p m).1 ≤ aux_sym_1921 * (1 + B) ∧ ht (p m).2 ≤ aux_sym_1921 * (1 + B) := by
    intro m
    have hi := hgd (pt m).2
    have hy := sum_le_lem_33 (aux_sym_2928 F K) n e he B hB
      (z.val (AuxNs336 P j o a₀ a₁ i₀) / z.val (AuxNs336 P j o a₀ a₁ (pt m)))
      (fun a => z.val (aux_sym_177 P j o a₀ (eqv a) (pt m))) ((h_step_52168 i₀ hi₀').2.2.2 _ hi).2
      (fun a => (h_step_52168 _ hi).2.2.1 _)
    rw [← h_step_5525] at hy
    refine ⟨?_, hy⟩
    calc ht (p m).1 ≤ B := (h_step_52168 _ hi).2.2.1 a₁
      _ ≤ aux_sym_1921 * (1 + B) := by nlinarith
  obtain ⟨c, N, hc0, hN, h_step_43670⟩ := ne_zero_of_poly_lem_14 aux_sym_4881 aux_sym_7758 aux_sym_7479 n hM hP hD p h_step_20859
    (fun m => h_step_2799 _ (hgd (pt m).2)) (aux_sym_1921 * (1 + B)) (by positivity) hh
  refine ⟨C (C c) * aux_sym_4881, aux_sym_7758, aux_sym_7479, IntermediateFieldDerivationNs48.of_poly_lem_298 hM hc0,
    IntermediateFieldDerivationNs48.of_poly_lem_32 hD c, ?_⟩
  have hconst' : ((N * N ^ N * (N * (2 * n * aux_sym_1921) + 1) : ℕ) : ℝ) ≤ G' (aux_sym_2928 F K) := by
    rw [h_step_5525]
    exact_mod_cast hconst N hN
  have hdiff : ((N * N ^ N * (N * (2 * n * aux_sym_1921) + 1) : ℕ) : ℝ) * (1 + B) -
      N * ((N : ℝ) ^ N * (N * (2 * n * (aux_sym_1921 * (1 + B))) + 1)) = N * (N : ℝ) ^ N * B := by
    push_cast
    ring
  have hpos : 0 ≤ (N : ℝ) * (N : ℝ) ^ N * B := by positivity
  calc aux_decl_136 (C (C c) * aux_sym_4881) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * (aux_sym_1921 * (1 + B))) + 1)) := h_step_43670
    _ ≤ ((N * N ^ N * (N * (2 * n * aux_sym_1921) + 1) : ℕ) : ℝ) * (1 + B) := by linarith
    _ ≤ G' (aux_sym_2928 F K) * (1 + B) := by gcongr

end AuxNs3019.AuxNs6255
