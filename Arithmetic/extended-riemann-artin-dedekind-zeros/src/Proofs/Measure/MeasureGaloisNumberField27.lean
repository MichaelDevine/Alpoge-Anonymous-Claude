module
public import Proofs.Measure.MeasureGaloisNumberField100
public import Proofs.Measure.MeasureGaloisNumberFieldLe66
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldMatrixLe4
public import Proofs.Measure.MeasureIntegralIdealLe
public import Proofs.General.AuxLeLemmas179
public import Proofs.Galois.GaloisNumberFieldNnrealLe4
public import Proofs.Galois.GaloisNumberFieldAlgHom25
public import Proofs.Topology.PrimeFilterDistEqZero2
public import Proofs.Measure.MeasurableMeasureIntegrable129

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs202
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

def aux_decl_171 {c c₁ : ℕ} (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (h_step_45884 : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : AuxNs4655 w sc g c₁ σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014 :=
  { aux_sym_7877 with
    log_card_fld_3 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 hcc) (pow_nonneg hY _))
      (aux_sym_7877.log_card_fld_3 γ).1, (aux_sym_7877.log_card_fld_3 γ).2⟩
    log_card_fld_4 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) aux_sym_7877.log_card_fld_4.1,
      aux_sym_7877.log_card_fld_4.2⟩ }

def aux_decl_132 {c c₁ : ℕ} {aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {h_step_45884 : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (aux_sym_3096 : NumberFieldDistExpStruct (aux_decl_171 aux_sym_7877 hcc hY h_step_45884 hT) F) :
    NumberFieldDistExpStruct aux_sym_7877 F :=
  { aux_sym_3096 with }

end MeasureGaloisNs202

theorem aux_exists_lem_523 (hH : expNnrealDef_4 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (cp : FinsetStruct w.toExt) (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p), numberFieldDistLogDef c w S := by
  classical
  obtain ⟨c₁, hc₁⟩ := finset_card_le_lem_23 hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w cp p S
  unfold numberFieldDistLogDef
  intro sc g h_step_4520 hpT σ₀ σ₁ _ _ _ _ h_step_41925 h_step_39495 _ _ _ _ N _ aux_sym_4014 _ aux_sym_7877 lo hi h_step_38957 hlh h_step_44299 h_step_28292 h_step_3053 u u' hu hu'
    h_step_21538 h_step_17890 V₀ V₀' h_step_47763 h_step_15491 h_step_2013 h_step_52534 x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_54648 : sc.T ^ (max c₁ 1000) ≤ g.β := h_step_4520.1.2.2.2.1
  have h_step_20842 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_54648
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_54648
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_33655 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := AuxNs26.sum_eq_of_finset_lem_168 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.aux_sym_7862 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨h_step_14178⟩ := hc₁ w sc g (AuxNs1686.AuxNs3444.mono w (le_max_left _ _) h_step_4520) σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014
    (MeasureGaloisNs202.aux_decl_171 aux_sym_7877 (le_max_left _ _) h_step_33655 h_step_17974 aux_sym_9572) {aux_sym_7877.τ • u, aux_sym_7877.τ • u'} Finset.card_le_two
  let aux_sym_3096 : NumberFieldDistExpStruct aux_sym_7877 {aux_sym_7877.τ • u, aux_sym_7877.τ • u'} := MeasureGaloisNs202.aux_decl_132 h_step_14178
  clear hc₁ hH
  have h_step_3121 : sc.T ^ 60 ≤ (aux_sym_3096.k : ℝ) := by rw [aux_sym_3096.hk]; exact Nat.le_ceil _
  have aux_sym_969 : 2 ≤ aux_sym_3096.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have : (2 : ℝ) ≤ aux_sym_3096.k := by linarith
    exact_mod_cast this
  have h_step_11749 : ∀ v, aux_sym_7877.τ • u ≠ ((aux_sym_3096.cN v : ℤ) : 𝓞 L) := fun v h => aux_sym_3096.fld_2816 v (h ▸ by simp)
  have h_step_7340 : ∀ v, aux_sym_7877.τ • u' ≠ ((aux_sym_3096.cN v : ℤ) : 𝓞 L) := fun v h => aux_sym_3096.fld_2816 v (h ▸ by simp)
  have h_step_8625 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have aux_sym_1538 := aux_sym_3096.number_field_log_fld u h_step_11749 (h_step_21538.trans h_step_8625) V₀ h_step_47763 h_step_2013 x hx
  have aux_sym_5488 := aux_sym_3096.number_field_log_fld u' h_step_7340 (h_step_17890.trans h_step_8625) V₀' h_step_15491 h_step_52534 x' hx'
  have aux_sym_5603 : ∀ a : 𝓞 L, (∀ v, a ≠ ((aux_sym_3096.cN v : ℤ) : 𝓞 L)) → aux_sym_3096.D.aux_sym_10349 (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v aux_sym_6589 => ha v ?_⟩
    have h_step_44196 : aux_sym_3096.D.g v 0 0 = 1 := by rw [aux_sym_3096.hg]; simp [toF, auxDef_653]
    have aux_sym_3145 : aux_sym_3096.D.g v 0 1 = -algebraMap (𝓞 L) L ((aux_sym_3096.cN v : ℤ) : 𝓞 L) := by rw [aux_sym_3096.hg]; simp [toF, auxDef_653]
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378] at aux_sym_6589
    rw [h_step_44196, aux_sym_3145] at aux_sym_6589
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((aux_sym_3096.cN v : ℤ) : 𝓞 L) := by linear_combination aux_sym_6589
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have h_step_22072 : aux_sym_7877.τ • u - aux_sym_7877.τ • u' ∈ p.1.aux_decl_50 := by
    rw [Pair.aux_decl_50, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨aux_sym_10135, h_step_5629⟩ : ∃ aux_sym_10135 : ℕ, aux_sym_10135 = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_step_54443 : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) h_step_20842
  have h_step_4237 : g.β / sc.T ^ 10 ≤ aux_sym_10135 := h_step_5629 ▸ Nat.le_ceil _
  have h_step_52724 : (aux_sym_10135 : ℝ) ≤ g.β / sc.T ^ 10 + 1 := h_step_5629 ▸ (Nat.ceil_lt_add_one (by linarith only [h_step_54443])).le
  have h_step_8192 : 1 ≤ aux_sym_10135 := by
    have : (1 : ℝ) ≤ aux_sym_10135 := by linarith only [h_step_4237, h_step_54443]
    exact_mod_cast this
  have aux_sym_6822 := AuxNs281.dist_nnreal_le_lem_9 S.aux_sym_7739 S.res aux_sym_3096.D aux_sym_969 (R₀ := aux_sym_7877.R₀) (fun v => (aux_sym_3096.hR v).le) h_step_8192 h_step_22072
    (aux_sym_5603 _ h_step_11749) (aux_sym_5603 _ h_step_7340)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have h_step_27136 : ∀ n : ℤ, aux_sym_7877.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) aux_sym_7877.τ) n
  have h_step_24616 : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (aux_sym_7877.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [h_step_27136, h_step_27136, h_step_24616, h_step_24616] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (aux_sym_7243 p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (aux_sym_7243 p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (aux_sym_7243 p.1.P)).injective h'
  have h_step_39784 : ∀ v v', aux_sym_7877.τ • ul v ≠ ((aux_sym_3096.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [h_step_27136] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((aux_sym_3096.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = aux_sym_3096.cN v' := by exact_mod_cast h2
    have := (aux_sym_3096.fld_2414 v').2
    omega
  have h_step_18390 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ aux_sym_9572 (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have h_step_3873 : ∀ v, aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 aux_sym_7877.X (fun o => ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o)) o ≠
      w.algHomDef_175 1 aux_sym_7877.X o + ul v * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => AuxNs5876.aux_le_lem_6236 aux_sym_7877 (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have h_step_42872 : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact h_step_28292
  have h_step_12883 := le_of_number_field_card_lem aux_sym_3096 (le_max_right _ _) h_step_4520 S hC ul hul h_step_39784 h_step_18390 h_step_3873 h_step_38957 hlh h_step_44299 h_step_3053 h_step_42872 0 aux_sym_10135
  have aux_sym_2202 : (p.1.ι (aux_sym_7877.τ • ul 0) : OnePoint (aux_sym_7243 p.1.P)) = (p.1.ι (aux_sym_7877.τ • u) : OnePoint (aux_sym_7243 p.1.P)) := by
    rw [hu]; simp [ul, h_step_27136, h_step_24616]
  rw [aux_sym_2202] at h_step_12883
  have h_step_30779 : (aux_sym_7877.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have h_step_47831 : 0 ≤ aux_sym_7877.aux_sym_998 := le_trans (by linarith) aux_sym_7877.fld_529
    have h0 : 0 ≤ 2 * aux_sym_7877.aux_sym_998 * sc.T ^ 4 := by positivity
    have h1 : (aux_sym_7877.R₀ : ℝ) ≤ 2 * aux_sym_7877.aux_sym_998 * sc.T ^ 4 + 5 := by
      unfold AuxNs4655.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * aux_sym_7877.aux_sym_998 * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact aux_sym_7877.fld_901
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) h_step_10953
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := AuxNs5876.aux_le_lem_1596 hT h_step_20842 h_step_3121 h_step_4237 h_step_52724 (Nat.cast_nonneg _) h_step_30779
    (S.res.aux_le_lem_9833 _ _ _) h_step_12883
  have h_step_30763 : dist (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u : 𝓞 L) : L), 1)).aux_sym_2728))
      (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u' : 𝓞 L) : L), 1)).aux_sym_2728)) ≤
      √(4 * (8 * aux_sym_10135 * aux_sym_7877.R₀ + 4 * (aux_sym_7877.R₀ + 1) *
        S.res.aux_sym_83 aux_sym_3096.D.aux_sym_228 (p.1.ι (aux_sym_7877.τ • u) : OnePoint (aux_sym_7243 p.1.P)) aux_sym_10135 / (aux_sym_10135 * aux_sym_3096.k) + 20 * (aux_sym_7877.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt aux_sym_6822)
  have e1 : dist (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x))
      (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u : 𝓞 L) : L), 1)).aux_sym_2728)) ≤ g.β / sc.T ^ 9 :=
    (aux_sym_4249.aux_sym_9762.dist_le_lem_381 S.aux_sym_195 _ _).trans ((dist_comm _ _).le.trans aux_sym_1538)
  have e2 : dist (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u' : 𝓞 L) : L), 1)).aux_sym_2728))
      (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (aux_sym_4249.aux_sym_9762.dist_le_lem_381 S.aux_sym_195 _ _).trans aux_sym_5488
  calc dist (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x)) (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x'))
      ≤ dist (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x))
          (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u : 𝓞 L) : L), 1)).aux_sym_2728)) +
        dist (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u : 𝓞 L) : L), 1)).aux_sym_2728))
          (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u' : 𝓞 L) : L), 1)).aux_sym_2728)) +
        dist (S.aux_sym_344 ((aux_sym_3096.k : ℝ≥0)⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((aux_sym_7877.τ • u' : 𝓞 L) : L), 1)).aux_sym_2728))
          (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end aux_sym_10207.AuxNs316
