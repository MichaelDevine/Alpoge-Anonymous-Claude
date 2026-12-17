import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly101
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs6458
open Matrix Finset NumberField IntermediateField Polynomial AuxNs2578 AuxNs5426 AuxNs6250 AuxNs5499
open Module (finrank)
open E (AuxStruct297)
open aux_sym_2639 (aux_sym_10136)
open aux_sym_10278 (aux_sym_9701)
set_option maxHeartbeats 800000 in
theorem aux_lem_33383 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_1382] (aux_sym_676 : aux_sym_6671.aux_sym_6929.T.polyComplexDef_4) (aux_sym_578 : aux_sym_6671.aux_sym_6929.T.auxDef_4398) (psi : aux_sym_6671.aux_sym_6929.T.auxDef_8735) (aux_sym_3042 : aux_sym_6671.aux_sym_6929.T.aux_sym_10200) (aux_sym_6495 : aux_sym_6671.aux_sym_6929.T.auxDef_2625) (pl : auxDef_3310) : aux_sym_6671.aux_sym_6929.T.aux_sym_10523 := by
  intro D D' h_step_31792
  obtain ⟨c₁, aux_sym_676⟩ := aux_sym_676 D h_step_31792
  obtain ⟨c₂, aux_sym_578⟩ := aux_sym_578 D
  obtain ⟨c₃, H₀, F₀, g₀, f₀, t₀, psi⟩ := psi D D'
  have i₀ := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 g₀.1
  have i₁ := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 complex_lem_124.1
  obtain ⟨c₄, aux_sym_3042⟩ := aux_sym_3042
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  have h_step_51908 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hd.le
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  have h_step_38362 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hd'.le
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨H', F', g', f', hf, t', aux_sym_3042⟩ := aux_sym_3042 f
  have i₂ := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 g'.1
  have := adjoin.finiteDimensional (K := ℚ) complex_lem_190.tower_top
  obtain ⟨H, h_step_27446, -, hH⟩ : ∃ H, H ≤ 5 * (H₀ * H' + (H₀ + H')) + (5 + (H₀ * H' + (H₀ + H'))) ∧ aux_sym_9917 H _ :=
    ⟨_, le_rfl, complex_lem_124.aux_decl_213 (g₀.aux_decl_213 g')⟩
  replace h_step_27446 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h_step_27446
  obtain ⟨h_step_17870, aux_sym_6495⟩ := aux_sym_6495 (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have h_step_38078 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hk.le
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (aux_sym_9261 D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  have h_step_49019 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hk'.le
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * h_step_17870 := ⟨_, rfl⟩
  have h_step_17839 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₁.le
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  have h_step_36916 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₂.le
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := aux_sym_676 y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨aux_sym_6520, h_step_10668⟩ := aux_sym_10494 hP
  obtain ⟨L, hL⟩ : ∃ L : AuxStruct297, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have aux_sym_3178 : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ h_step_10668))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ aux_sym_152) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have h_step_9052 := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ aux_sym_3178)
  have h_step_31206 : L ⊓ aux_sym_152 ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have h_step_28072 : NumberField ↥(L ⊓ aux_sym_152 ⊔ F') := ⟨⟩
  have h_step_19951 : NumberField ↥(L ⊔ F') := ⟨⟩
  have aux_sym_7517 : NumberField ↥(L ⊔ (L ⊓ aux_sym_152 ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ aux_sym_152 ⊔ F', h_step_28072, ((finrank_le_of_le_right h_step_31206).trans h_step_9052).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ aux_sym_2418 tr => ?_⟩
  subst aux_sym_2418
  obtain ⟨R, q₁, b₁, aux_sym_638, -, hχ⟩ := aux_sym_676 y U t E x 𝔱 δ tr
  have aux_sym_8911 : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have aux_sym_7216 : ∀ (K : AuxStruct297) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (aux_sym_6495 _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ h_step_9052 (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 aux_sym_638.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((aux_sym_8911.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ aux_sym_32 ((add_assoc q₁ H 2).trans_le (aux_le_lem_4116 (W := E + 2) (by omega) b₁ (aux_sym_1813 (by omega) (H + 2)))) _)
  refine ⟨(aux_sym_7216 _ h_step_31206).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' h_step_6848 δ' N gp ex ⟨M', m', h_step_32349⟩
    aux_sym_8248 pp h_step_16599 aux_sym_10146 ⟨g, g1, aux_sym_6713, j, aux_sym_8744⟩ aux_sym_1141 ⟨g', aux_sym_5354, h_step_34184, j', h_step_44966⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, aux_sym_2547, aux_sym_1464, -⟩ := aux_sym_676 y U t E x' h_step_6848 δ' aux_sym_1141
  obtain ⟨sl, eL, aux_sym_4847, ε, μ, w, q₃, b₃, aux_sym_5284⟩ := aux_sym_578 y U t B E q₁ e x 𝔱 δ R _ gp aux_sym_8248.fac.1 tr aux_sym_638
  obtain ⟨sl', -, -, _, _, _, _, -, h_step_38052⟩ := aux_sym_578 y U t B E q₂ e x' h_step_6848 δ' R' _ gp aux_sym_8248.fac.1 aux_sym_1141 aux_sym_2547
  obtain ⟨M, m, aux_sym_9054⟩ := gp.aux_sym_3986.2
  obtain ⟨aux_sym_6886, h_step_18773, aux_sym_874⟩ := psi y y' U U' β e e' ψ M M' gp.aux_sym_3986.1.1 ex.1 aux_sym_8248 aux_sym_9054 h_step_32349
  obtain ⟨c0, aux_sym_10622, h_step_16041⟩ := aux_sym_874 _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ aux_sym_152 ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ aux_sym_152 ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have aux_sym_4428 : ∀ D : AuxStruct54, 0 < (2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => aux_sym_6671.L.det_ne_zero_lem_7 (R := ℚ) D.mem (by rw [← aux_sym_4990.aux_eq_lem_5615 (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := aux_sym_9054.1
    have := h_step_32349.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨aux_sym_638.pt.2.1, aux_sym_2547.pt.2.1, aux_sym_5284.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ aux_sym_4428 D, hk' ▸ aux_sym_4428 D', by omega,
      mul_pos pp.pos h_step_16599.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have aux_sym_3308 : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 aux_sym_3308
  simp only [hl, List.forall_mem_cons] at aux_sym_3308
  obtain ⟨v1, v2, v3, aux_sym_5719, aux_sym_3314, v6, h_step_35123, h_step_5270, h_step_12548, v10, aux_sym_3542, -⟩ := aux_sym_3308
  have aux_sym_9065 : Lie.aux_sym_3590 L := hL ▸ aux_lem_19780 (complex_lem_220 aux_sym_638.pt.2.2) ⟨f₀, t₀⟩
  have eK : matrixComplexDef_135 (L ⊓ aux_sym_152) e := fun a b => ⟨aux_sym_8911 (eL a b), congrFun₂ aux_sym_4847 a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, aux_sym_9214 F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      matrixComplexDef_135 (L ⊓ (L ⊓ aux_sym_152 ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ aux_sym_152 ≤ L ⊓ (L ⊓ aux_sym_152 ⊔ F')) (aux_sym_1778 fun σ aux_sym_4870 => congrFun₂ (h σ (fun z o => aux_sym_4870 z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => aux_sym_4870 _ (eK a b))) a b)
  have h_step_23969 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := aux_sym_5284.fa.2.2.2 _ (aux_sym_4990.aux_lem_18597 σ aux_sym_5284.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, aux_sym_5284.fa.2.1], aux_sym_5284.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => aux_sym_5284.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : AuxNs2394 D.L T) i, R.π i * R.π i = R.π i := fun T R i => aux_sym_4990.aux_eq_lem_4159 fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.aux_sym_3763 i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨h_step_31792, gp.aux_sym_3986.1.1, aux_sym_8248, pp, h_step_16599, aux_sym_10146, v10, ir, hN⟩,
    ⟨⟨⟨aux_sym_638.pt.1, q0, aux_sym_9065⟩, fun i => let ⟨a, b, c, d, e⟩ := aux_sym_638.pr i; ⟨a, aux_lem_16816 b v1, fun x y => aux_sym_8911 (c x y), fun x => aux_sym_8911 (d x), e⟩,
      fun c a m z => ⟨(aux_sym_638.aux_sym_8744 c a m z).1, fun j => aux_sym_8911 ((aux_sym_638.aux_sym_8744 c a m z).2 j)⟩⟩, ⟨⟨aux_sym_2547.pt.1, q0, aux_sym_2547.pt.2.2⟩, fun i =>
      ⟨(aux_sym_2547.pr i).1, aux_lem_16816 (aux_sym_2547.pr i).2.1 v2, (aux_sym_2547.pr i).2.2⟩, aux_sym_2547.aux_sym_8744⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul aux_sym_3178 (hd ▸ (aux_sym_10494 aux_sym_1464).2)).trans (by omega))⟩,
    ⟨⟨aux_sym_5284.fa, aux_sym_5284.mu, let ⟨a, b, c, _, e, f, g⟩ := aux_sym_5284.ww; ⟨a, b, c, q0, aux_lem_16816 e v3, aux_lem_16816 f v3, g⟩⟩, h_step_38052.mu.2.2.2.2.2, aux_sym_6886, sl, sl',
      aux_lem_16816 aux_sym_10622 aux_sym_5719⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨aux_lem_4063 (L := L ⊓ aux_sym_152) (σ := σ) (fun z m => ⟨(aux_sym_9065.2.2 σ z m.1).1,
        (aux_sym_9065.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := aux_sym_152) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ aux_sym_152 ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ h_step_18773, fun l v => ?_, h_step_28072, aux_sym_7517, Nat.le_of_dvd q0 aux_sym_3542⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => complex_ne_lem_5 o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have aux_sym_10278 : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have aux_sym_1326 : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have aux_sym_10939 : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (aux_sym_1813 aux_sym_10278 _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (aux_sym_1326 b₁) (by omega), up (aux_sym_1326 b₂) (by omega), up (b₃.trans (aux_sym_32 ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (aux_le_lem_4116 aux_sym_10278 (aux_sym_1326 b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ aux_sym_10939 (by omega) (by omega), aux_sym_10939 (by omega) (by omega),
      aux_sym_10939 (by omega) (by omega), up (aux_sym_1813 aux_sym_10278 _) (by omega), up (aux_sym_1813 aux_sym_10278 _) (by omega), up (aux_sym_1813 aux_sym_10278 _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (aux_le_lem_4116 aux_sym_10278 (aux_sym_1326 (aux_sym_7216 _ h_step_31206))
        (aux_sym_1326 (aux_sym_7216 _ (sup_le le_sup_left h_step_31206)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨of_det_complex_lem_2 pl v D q0 (by omega) (hk ▸ h_step_35123), of_det_complex_lem_2 pl v D' q0 (by omega) (hk' ▸ h_step_5270)⟩, ⟨aux_sym_6886, sl, sl'⟩,
      of_matrix_complex_lem_83 v pl q0 (.refl ℂ) (aux_lem_16816 aux_sym_10622 aux_sym_5719), of_matrix_complex_lem_83 v pl q0 (.refl ℂ) (aux_lem_16816 h_step_16041 ((dvd_mul_right _ _).trans aux_sym_3314)),
      fun i => of_matrix_complex_lem_83 v pl q0 (.refl ℂ) (aux_lem_16816 (aux_sym_638.pr i).2.1 v1), fun i => of_matrix_complex_lem_83 v pl q0 (.refl ℂ) (aux_lem_16816 (aux_sym_2547.pr i).2.1 v2),
      fun i => aux_sym_1573 pl v q0 aux_sym_3314 ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) aux_sym_6886.2.1.1 aux_sym_6886.2.2.2.1 h_step_16041
        (aux_sym_8744 _ (aux_sym_638.pr i).1 (pi _ R i)), fun i => aux_sym_1573 pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) aux_sym_6886.2.1.1 aux_sym_6886.2.2.2.1 h_step_16041 (h_step_44966 _ (aux_sym_2547.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (h_step_23969 σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, AuxNs1318.aux_eq_lem_11517 D.mem (aux_sym_4990.aux_lem_18597 σ aux_sym_5284.fa.2.2.1) aux_sym_5284.fa.2.2.1, h_step_23969 σ o]
  · obtain ⟨s, s1, s2⟩ := aux_sym_3750 L
    obtain ⟨s', s1', s2'⟩ := aux_sym_3042 l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => aux_sym_9214 L σ a.1 ∧ aux_sym_9214 F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans aux_sym_3178) s1').trans (by omega))), fun σ aux_sym_7769 => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ aux_sym_7769
    have := Classical.epsilon_spec (p := fun σ => aux_sym_9214 L σ τ ∧ aux_sym_9214 F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), aux_lem_1129 (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := h_step_12548
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul complex_lem_190)) using 1
    push_cast; ring
end aux_sym_6671.aux_sym_6929.AuxNs6458
