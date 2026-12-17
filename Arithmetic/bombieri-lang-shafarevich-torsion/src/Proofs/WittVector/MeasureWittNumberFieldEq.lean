import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

private theorem matrix_eq_lem_86 {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : AuxNs3403 φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have aux_sym_6589 : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [aux_sym_6589]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem aux_lem_26242 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : aux_sym_7624 φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [aux_sym_198, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem of_matrix_prime_lem_3 {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (AuxNs265 p)) (N : Matrix 𝒜 𝒜' (AuxNs265 p)) (h : AuxNs564 (M * N)) : AuxNs564 M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold AuxNs564 at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem aux_eq_lem_156 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have aux_sym_5060 := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at aux_sym_5060
  rw [← aux_sym_5060, h]
  simp

private def auxDef_3954 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem aux_surjective_lem_28 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (auxDef_3954 q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, aux_eq_lem_156 h, Matrix.one_mulVec]

private theorem aux_lem_17661 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    auxDef_3954 q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [auxDef_3954, Matrix.mulVec, dotProduct]

private theorem zmod_sum_eq_of_matrix_lem (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : auxDef_3954 q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [auxDef_3954, Matrix.mulVec, dotProduct]

private theorem matrix_lem_89 {A : AuxStruct6} (P : A.aux_sym_7730) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.AuxStruct4} {w' : σ → 𝒜' → A.AuxStruct4} (h : aux_sym_7624 φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → AuxNs265 P.1) := by
  ext α l'
  simp [Matrix.mul_apply, aux_lem_26242 h hL α l', map_sum]

theorem aux_lem_7051 : auxDef_4283 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_47826, -, -, -, -, -, -, aux_sym_5603, h_step_54861, h_step_40869, -, -, h_step_19486,
    h_step_34248, -, h_step_30786, -, -, -, -⟩ := aux_sym_5167.E.aux_lem_24737
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have h_step_23599 : ∀ (g : aux_sym_4202) (x : A.M.F), A.auxDef_6224 P (g • x) = g • A.auxDef_6224 P x :=
    fun g x => AuxStruct6.aux_lem_31005 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (h_step_30786 _ Z E p' p hE hp')
    have h2 : dist (A.auxDef_6224 P y') (A.auxDef_6224 P y) ≤ dist y' y := by
      simpa using (AuxStruct6.aux_lem_20003 P).dist_le_mul y' y
    linarith [dist_triangle (A.auxDef_6224 P y') (A.auxDef_6224 P y) (S.aux_sym_283 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.auxDef_6224 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.auxDef_6224 P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [AuxStruct6.eq_of_nnreal_lem_449, hc.aux_sym_5969.smul _ _ _ _ hE.1 hF, aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.auxDef_6224 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.auxDef_6224 P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.auxDef_6224 P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.aux_sym_5969.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := dist_lem_19 (A.auxDef_6224 P y) (A.auxDef_6224 P y') u v
    linarith [dist_triangle (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' aux_sym_5944 hoff aux_sym_3375
    obtain ⟨L, R, h_step_36402, hL⟩ := matrix_eq_lem_86 aux_sym_3375.1
    have hW := matrix_lem_89 P aux_sym_3375 hL
    have hF' : AuxNs6901 P w' := by
      refine of_matrix_prime_lem_3 _ (R.map (Int.cast : ℤ → AuxNs265 P.1)) ?_
      rw [hW, Matrix.mul_assoc, aux_eq_lem_156 h_step_36402, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' h_step_42058 => ?_⟩
    have hq : ∀ ω, auxDef_3954 _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (aux_sym_387 φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [aux_lem_17661]
      ext β
      simp [aux_sym_387, hL]
    have h1 := h_step_40869 _ Z' E' (p - p') (aux_sym_387 φ Z') (auxDef_3954 _ L) h_step_42058 (aux_surjective_lem_28 _ h_step_36402) hq
    have h2 := aux_sym_5603 _ _ _ _ _ _ h1 (h_step_34248 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := h_step_54861 _ _ _ _ h2 (fun α => (aux_sym_5944 α).aux_decl_574 g) g⁻¹
    have h_step_29256 : auxDef_1178 g⁻¹ (auxDef_1178 g Z) = Z := by
      rw [← h_step_47826, inv_mul_cancel]
      rfl
    rw [h_step_29256] at h3
    have h4 : dist (A.auxDef_6224 P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => auxDef_3954 _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact zmod_sum_eq_of_matrix_lem _ L _ α
    have h_step_14939 : (fun α => aux_sym_1256.aux_decl_574 g (aux_sym_1256.aux_decl_574 g⁻¹
        (fun ω => auxDef_3954 ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => auxDef_3954 _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => auxDef_3954 ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : aux_sym_1256.AuxNs2909 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [zmod_sum_eq_of_matrix_lem] using h1.1
    change dist (A.auxDef_6224 P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.aux_sym_5969.pull E' L _ a h_step_42058.1 hU hF, ← hΦ, ← h_step_14939, ← hc.aux_sym_5969.aux_sym_2144 _ _ a g h3.1 hF,
      h_step_23599, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' aux_sym_5944 ⟨E₀, h_step_35869⟩ hoff aux_sym_3375 hs
    obtain ⟨L, R, h_step_36402, hL⟩ := matrix_eq_lem_86 aux_sym_3375.1
    have hW := matrix_lem_89 P aux_sym_3375 hL
    have hF' : AuxNs6901 P w' := of_matrix_prime_lem_3 _ (L.map (Int.cast : ℤ → AuxNs265 P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' h_step_42058 => ?_⟩
    have hq : ∀ ω, auxDef_3954 _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (aux_sym_387 φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [aux_lem_17661]
      ext β
      simp [aux_sym_387, hL]
    have h1 := h_step_40869 _ Z E₀ p (aux_sym_387 φ Z) (auxDef_3954 _ L) h_step_35869 (aux_surjective_lem_28 _ h_step_36402) hq
    have h2 := h_step_54861 _ _ _ _ h1 (fun β => (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944).comp fun v => φ v β) g
    have h3 := aux_sym_5603 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => auxDef_3954 _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact zmod_sum_eq_of_matrix_lem _ L _ α
    have hU : aux_sym_1256.AuxNs2909 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [zmod_sum_eq_of_matrix_lem] using h1.1
    have h_step_35130 : dist (A.auxDef_6224 P (g • y))
        (S.ξ P.1 (fun α => aux_sym_1256.aux_decl_574 g fun ω => auxDef_3954 _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.aux_sym_5969.aux_sym_2144 _ _ a g h1.1 hF', hΦ, hc.aux_sym_5969.pull E₀ L _ a h_step_35869.1 hU hF', ← hW, h_step_23599,
        _root_.dist_smul]
      exact hR E₀ h_step_35869
    have aux_sym_3024 := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 h_step_42058.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg h_step_42058.2
    have aux_sym_5417 : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.aux_sym_8911 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(aux_sym_1256.H fun ω =>
        aux_sym_1256.aux_decl_574 g (fun ω => auxDef_3954 _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.aux_sym_8911)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := h_step_19486 _ Z' _ E' (p + p') p'' h3 h_step_42058 hs α
      have aux_sym_10106 := mul_le_mul_of_nonneg_left aux_sym_5417 (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have h_step_29447 := aux_sym_3024.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.auxDef_6224 P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h_step_35130 h_step_29447
      _ = _ := by
        rw [AuxNs218.aux_sym_2300]
        ring

end aux_sym_5167.aux_sym_10058.AuxNs4887
