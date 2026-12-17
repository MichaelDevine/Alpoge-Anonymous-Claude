module
public import Proofs.Measure.MeasureGaloisNumberField284
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace MeasureGaloisNs147

theorem aux_bijective_lem_6 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0]
    [NeZero M] [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : aux_sym_8728 D q => (zmodDef_208 m0 M x, auxDef_7646 m0 M v x)) := by
  subst hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_54887 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => Nat.div_lt_of_lt_mul (Nat.mod_lt a h_step_54887)
  have hc : ∀ z : ZMod (m0 * M * v), z.val / (m0 * M) < v := fun z => Nat.div_lt_of_lt_mul (ZMod.val_lt z)
  have key : ∀ a : ℕ, a = m0 * M * (a / (m0 * M)) + (m0 * (a % (m0 * M) / m0) + a % m0) := by
    intro a
    have h1 := Nat.div_add_mod a (m0 * M)
    have h2 := Nat.div_add_mod (a % (m0 * M)) m0
    rw [Nat.mod_mul_right_mod] at h2
    linarith
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    have e1 := congrFun (congrArg Prod.fst h) j
    have e2 := congrFun (congrArg (fun r => r.2.1) h) j
    have aux_sym_7858 := congrFun (congrArg (fun r => r.2.2) h) j
    simp only [zmodDef_208, auxDef_7646] at e1 e2 aux_sym_7858
    rw [ZMod.natCast_eq_natCast_iff'] at e1 e2 aux_sym_7858
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    apply ZMod.val_injective
    rw [key (x j).val, key (y j).val, e1, e2, aux_sym_7858]
  · simp only [aux_sym_8728, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring

end MeasureGaloisNs147

namespace AuxNs4346

open Classical in
theorem log_lem_11 (h_step_17198 : galoisNumberFieldAlgHomDef_7 L) :
    ∃ aux_sym_6769 : ℕ, ∀ {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_3147 : κ → ℕ}
      [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] [NeZero w.m0] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753), aux_sym_6769 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : AuxStruct286, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.aux_sym_5316.T → w.AuxNs3444 aux_sym_6769 s D.g →
    ∀ (J : ∀ α, w.AuxNs3532 s (D.M α) (fun τ' => (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831)) (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753), AuxNs2909 (fun o i => X i o) →
    ∃ (aux_sym_2771 : Type) (_ : Fintype aux_sym_2771) (Z : aux_sym_1797 → aux_sym_2771) (aux_sym_4990 : w.W.M.F),
      AuxNs2909 (fun o => ((fun i => X i o), Z o)) ∧ AuxNs2909 (fun o i => (auxDef_14257 D X i o, D.auxDef_2719 X i o)) ∧
      Indep (fun o i => (auxDef_14257 D X i o, D.auxDef_2719 X i o)) Z ∧
      AuxNs3846 aux_sym_4990 ∧ aux_sym_4990.aux_sym_181 = 0 ∧ aux_sym_34 Z aux_sym_4990 ∧ aux_sym_2804 aux_sym_4990 ≤ D.aux_sym_5316.T ^ 4 ∧
      (∀ c', aux_sym_6769 ≤ c' → w.aux_sym_49 aux_sym_4990 (D.aux_sym_5316.T ^ c') (D.g.β * D.aux_sym_5316.T ^ c') (D.aux_sym_5316.T ^ 20)⁻¹) ∧
      ∀ p ∈ D.Ps, (w.aux_sym_195 p).b ((w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X) ⊞₂ aux_sym_4990) ⊞₂ aux_sym_9505 w.W (fun o i => D.auxDef_2719 X i o)) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.aux_sym_1782 i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.aux_sym_5316.T := by
  obtain ⟨cc, hcap⟩ := h_step_17198
  refine ⟨cc, ?_⟩
  intro w c c₁ k κ _ _ aux_sym_3147 _ aux_sym_9753 _ _ D h_step_43568 hk hc s hsn hsY h_step_53037 h_step_4520 J X hX
  have h_step_49552 : 100 ≤ D.sc.T := D.sc.aux_sym_5686
  have aux_sym_4786 : 0 ≤ D.sc.T := by linarith
  have aux_sym_9572 : 1 ≤ D.sc.T := by linarith
  have aux_sym_6142 : k ≠ 0 := by omega
  have h_step_16443 : s.T = D.sc.T ^ k := h_step_53037.trans D.fld_2165.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := by rw [h_step_16443]; exact le_self_pow₀ aux_sym_9572 aux_sym_6142
  have h_step_44820 : 1 ≤ s.T := aux_sym_9572.trans hTs
  have h_step_45916 : 0 < D.g.β := D.g.fld_2271
  have h_step_10953 : 1 ≤ D.g.β := (one_le_pow₀ aux_sym_9572).trans D.aux_sym_7415.1.2.2.2.1
  have hη : s.T⁻¹ ≤ D.g.η := (inv_anti₀ (by linarith) hTs).trans D.fld_2507
  have h_step_33655 : 0 ≤ D.sc.Y := by
    obtain ⟨P, hP⟩ : D.sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [D.sc.ω.aux_sym_7409]; norm_num)
    exact (by positivity : (0 : ℝ) ≤ (P : ℝ)).trans (D.sc.aux_sym_7862 P hP).2
  have hcard : ((Fintype.card (κ × Fin D.N) : ℕ) : ℝ) ≤ s.T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, h_step_16443]
    have h1 := D.card_le
    have h2 := D.aux_sym_9794
    rw [D.inner'.2.2.2.2.1, ← pow_mul] at h2
    have h3 : D.sc.T ^ (20 * c₁) + 1 ≤ D.sc.T * D.sc.T ^ (20 * c₁) := by
      have := one_le_pow₀ aux_sym_9572 (n := 20 * c₁)
      nlinarith
    calc (Fintype.card κ : ℝ) * D.N ≤ D.sc.T * (D.sc.T * D.sc.T ^ (20 * c₁)) :=
          mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) aux_sym_4786
      _ = D.sc.T ^ (20 * c₁ + 2) := by ring
      _ ≤ D.sc.T ^ k := pow_le_pow_right₀ aux_sym_9572 hk
  have h_step_52232 : ∀ a : κ × Fin D.N, D.iA a.1 ≤ D.aux_sym_6470 a.1 ∧ D.aux_sym_6470 a.1 ≤ D.g.K :=
    fun a => ⟨(D.tiles a.1).2.1, (D.tiles a.1).2.2⟩
  have hf : ∀ (a : κ × Fin D.N) i, ((D.aux_sym_8806 a.1).auxDef_13255 (D.iA a.1)).f i ≤ s.n := by
    intro a i
    show (if i < D.iA a.1 then (D.aux_sym_8806 a.1).aux_sym_8131 i else 0) ≤ s.n
    split_ifs
    · rw [hsn]
      unfold AuxStruct14.aux_sym_8131
      exact (Nat.sub_le _ _).trans (((D.aux_sym_8806 a.1).anti (Nat.zero_le i)).trans (D.fld_350 a.1))
    · exact Nat.zero_le _
  have aux_sym_706 : ∀ (a : κ × Fin D.N) i, D.iA a.1 ≤ i → ((D.aux_sym_8806 a.1).auxDef_13255 (D.iA a.1)).f i = 0 := by
    intro a i h
    show (if i < D.iA a.1 then (D.aux_sym_8806 a.1).aux_sym_8131 i else 0) = 0
    rw [if_neg (not_lt.mpr h)]
  have hM1 : ∀ α : κ, 1 ≤ (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α := fun α =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (D.M α))
  have hq : ∀ a : κ × Fin D.N, s.Y ^ s.n * (D.g.β * s.T) ^ (cc * (s.n + 1)) ≤ (D.M a.1 : ℝ) := by
    intro a
    rw [hsY, hsn, h_step_16443]
    have h_step_45884 : 1 ≤ D.g.β * D.sc.T := by nlinarith
    have h1 : D.g.β * D.sc.T ^ k ≤ (D.g.β * D.sc.T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 aux_sym_6142) (pow_nonneg aux_sym_4786 _)
    have aux_sym_4200 : k * (cc * (D.sc.n + 1)) ≤ c * (D.sc.n + 2) := by
      have h : k * cc ≤ k * c₁ := Nat.mul_le_mul_left _ h_step_43568
      calc k * (cc * (D.sc.n + 1)) = (k * cc) * (D.sc.n + 1) := by ring
        _ ≤ (k * c₁ + 1) * (D.sc.n + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c * (D.sc.n + 2) := Nat.mul_le_mul hc (by omega)
    have h2 : (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      calc (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ ((D.g.β * D.sc.T) ^ k) ^ (cc * (D.sc.n + 1)) :=
            pow_le_pow_left₀ (mul_nonneg h_step_45916.le (pow_nonneg aux_sym_4786 _)) h1 _
        _ = (D.g.β * D.sc.T) ^ (k * (cc * (D.sc.n + 1))) := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ h_step_45884 aux_sym_4200
    calc D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1))
        ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg h_step_33655 _)
      _ ≤ ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := D.fld_2682
      _ ≤ (((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
            have := hM1 a.1; rw [h0, mul_zero] at this; omega))
  have hΘ : ∀ a : κ × Fin D.N, Real.log (Fintype.card (D.aux_sym_1782 a.1)) ≤ s.T := by
    intro a
    have h_step_31557 : Fintype.card (D.aux_sym_1782 a.1) = (D.v₁ * D.v' a.1 * w.m0) ^ Fintype.card w.D := by
      simp only [aux_sym_7425.aux_sym_1782, aux_sym_8728, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    have hle : D.v₁ * D.v' a.1 * w.m0 ≤ aux_sym_9753 := by
      calc D.v₁ * D.v' a.1 * w.m0 = D.v₁ * D.v' a.1 * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' a.1 * w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1) := Nat.mul_le_mul_left _ (hM1 a.1)
        _ = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 * D.v₁ * D.v' a.1 := by ring
        _ = aux_sym_3147 a.1 * D.v' a.1 := congrArg (· * D.v' a.1) (D.fld_1219 a.1).symm
        _ = aux_sym_9753 := (D.fld_713 a.1).symm
    have hpos : (0 : ℝ) < ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero (NeZero.ne D.v₁) (NeZero.ne (D.v' a.1))) (NeZero.ne w.m0))
    rw [h_step_31557, Nat.cast_pow, Real.log_pow]
    calc (Fintype.card w.D : ℝ) * Real.log ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log aux_sym_9753 :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (Nat.cast_nonneg _)
      _ ≤ D.z := D.log_card_fld_2
      _ ≤ D.sc.T := D.aux_sym_7790
      _ ≤ s.T := hTs
  have hPs : ∀ p ∈ D.Ps, (∀ a : 𝓞 L, p.1.ι (D.σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧ w.aux_sym_9065 < ((p.1.P : ℕ) : ℝ) ∧
      (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ s.T ∧
      ∀ a : κ × Fin D.N, 16 * Real.exp (((D.aux_sym_6470 a.1 : ℝ) - D.iA a.1) * D.g.η) ≤ (p.1.P : ℕ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -⟩ := D.fld_2683 p hp
    refine ⟨h1, h2, h3.trans hTs, fun a => ?_⟩
    have hpos : 0 < D.g.β * Real.exp (D.iA a.1 * D.g.η) := mul_pos h_step_45916 (Real.exp_pos _)
    have he : Real.exp (D.aux_sym_6470 a.1 * D.g.η) = Real.exp (((D.aux_sym_6470 a.1 : ℝ) - D.iA a.1) * D.g.η) *
        Real.exp (D.iA a.1 * D.g.η) := by
      rw [← Real.exp_add]; ring_nf
    have key : 16 * Real.exp (((D.aux_sym_6470 a.1 : ℝ) - D.iA a.1) * D.g.η) * (D.g.β * Real.exp (D.iA a.1 * D.g.η)) =
        16 * (D.g.β * Real.exp (D.aux_sym_6470 a.1 * D.g.η)) := by
      rw [he]; ring
    exact le_of_mul_le_mul_right (by rw [key]; exact h4 a.1) hpos
  have hs : ∀ (a : κ × Fin D.N) (p : aux_sym_360 L), 0 ≤ D.s a.1 p ∧ D.s a.1 p ≤ D.g.β * s.T := by
    intro a p
    rcases D.aux_sym_2501 a.1 p with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, mul_nonneg h_step_45916.le (by linarith)⟩
    · exact ⟨(div_nonneg h_step_45916.le aux_sym_4786).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs h_step_45916.le)⟩
  let e : (κ × Fin D.N → aux_sym_8728 w.D aux_sym_9753) ≃ (∀ i : κ × Fin D.N, aux_sym_8728 w.D (D.M i.1) × D.aux_sym_1782 i.1) :=
    Equiv.piCongrRight fun i => Equiv.ofBijective _
      (MeasureGaloisNs147.aux_bijective_lem_6 w.D w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (q := aux_sym_9753)
        ((D.fld_713 i.1).trans ((congrArg (· * D.v' i.1) (D.fld_1219 i.1)).trans
          (by simp only [aux_sym_7425.M, aux_sym_7425.N₀]; ring))))
  have h_step_18257 : AuxNs2909 (fun o (i : κ × Fin D.N) => (auxDef_14257 D X i o, D.auxDef_2719 X i o)) :=
    aux_sym_1069.aux_lem_17925 hX e
  obtain ⟨aux_sym_2771, h_step_42604, h_step_10273, Z, aux_sym_4990, hU, h_step_25651, h_step_38548, h_step_14260, h_step_35960, hb⟩ :=
    hcap w s D.g h_step_4520 hη D.σ (κ × Fin D.N) hcard (fun i => D.iA i.1) (fun i => D.aux_sym_6470 i.1) h_step_52232
      (fun i => (D.aux_sym_8806 i.1).auxDef_13255 (D.iA i.1)) (fun _ _ => rfl) hf aux_sym_706 (fun i => D.M i.1) hq
      (fun i => J i.1) (fun i => D.aux_sym_1782 i.1) hΘ (auxDef_14257 D X) (D.auxDef_2719 X) h_step_18257 D.Ps hPs
      (fun i p => D.s i.1 p) hs
  have hUX : AuxNs2909 (fun o => ((fun i => X i o), Z o)) := by
    have h := aux_sym_1069.aux_lem_17925 hU ((e.symm).prodCongr (Equiv.refl aux_sym_2771))
    have hE : ∀ o, e.symm (fun i => (auxDef_14257 D X i o, D.auxDef_2719 X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  refine ⟨aux_sym_2771, h_step_42604, Z, aux_sym_4990, hUX, h_step_18257, (aux_sym_3104.mp hU).2.2, h_step_25651, AuxNs3846.aux_sym_181 h_step_25651, h_step_38548,
    by rw [← h_step_53037]; exact h_step_14260, ?_, ?_⟩
  · intro c' hc'
    rw [← h_step_53037]
    exact AuxNs1686.aux_sym_49.mono w h_step_35960 (pow_le_pow_right₀ h_step_44820 hc')
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_44820 hc') h_step_45916.le) le_rfl
  · intro p hp
    have hn : (D.ν X).n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W
        (fun (i : κ × Fin D.N) o => (p.1.ι (w.algHomDef_175 1 (auxDef_14257 D X i) o), D.auxDef_2719 X i o))
        (fun i => (D.s i.1 p).toNNReal)) := by
      rw [aux_sym_7425.ν, eq_of_finset_lem_337 _ (Finset.mem_union_left _ hp), aux_sym_7425.auxDef_9225, if_pos hp]
      rfl
    rw [hn]
    refine (hb p hp).trans (le_of_eq ?_)
    rw [hsn, h_step_53037]
    simp only [Nat.card_eq_fintype_card, mul_assoc]

end AuxNs4346
end aux_sym_9833.Field.AuxNs305
