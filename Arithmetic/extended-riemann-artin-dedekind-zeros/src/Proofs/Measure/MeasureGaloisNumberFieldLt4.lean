module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe136
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1747
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lt_lem_786 {P r K a b : ℕ} (hP : 0 < P) (hr : r ≤ K) (ha : a < P ^ r) (hb : b < P ^ (K - r)) :
    a + P ^ r * b < P ^ K := by
  have hpos : 0 < P ^ r := pow_pos hP r
  calc a + P ^ r * b < P ^ r + P ^ r * b := by omega
    _ = P ^ r * (b + 1) := by ring
    _ ≤ P ^ r * P ^ (K - r) := Nat.mul_le_mul_left _ hb
    _ = P ^ K := by rw [← pow_add, Nat.add_sub_cancel' hr]

theorem aux_le_lem_2345 (E : AuxNs3964 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_18467 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_5944 (by norm_num)
  exact_mod_cast (hr.trans h_step_18467).trans (Nat.le_ceil _)

theorem aux_eq_lem_14315 (E : AuxNs3964 L) (r : ℕ) (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (o : aux_sym_1797) : E.aux_sym_81 r X o = X o :=
  aux_eq_lem_2846 (E.w.aux_decl_33 1) (X o)

theorem zmod_eq_lem_130 (E : AuxNs3964 L) (r : ℕ) {q'' : ℕ} (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
    (H : aux_sym_1797 → aux_sym_8728 E.w.D q'') (N : ℕ) :
    E.zmodDef_105 r Ê H N = fun ω j => (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N) := by
  funext ω j
  simp only [AuxNs3964.zmodDef_105, aux_eq_lem_14315]

def zmodDef_35 (E : AuxNs3964 L) (r : ℕ) : aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.auxDef_6353 r) → aux_sym_8728 E.w.D E.top :=
  fun x j => (((x.1 j).val + E.P ^ r * (x.2 j).val : ℕ) : ZMod E.top)

theorem aux_lt_lem_620 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (a : ZMod (E.P ^ r)) (b : ZMod (E.auxDef_6353 r)) :
    a.val + E.P ^ r * b.val < E.top :=
  aux_lt_lem_786 E.p.1.P.prop.pos hr a.val_lt b.val_lt

theorem aux_bijective_lem_51 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) :
    Function.Bijective (zmodDef_35 E r) := by
  have hpos : 0 < E.P ^ r := pow_pos E.p.1.P.prop.pos r
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have key : ∀ j, (x j).val = (x' j).val ∧ (y j).val = (y' j).val := by
      intro j
      have h1 := congrArg ZMod.val (congrFun hxy j)
      simp only [zmodDef_35] at h1
      rw [ZMod.val_cast_of_lt (aux_lt_lem_620 E hr _ _), ZMod.val_cast_of_lt (aux_lt_lem_620 E hr _ _)] at h1
      have hm := congrArg (· % E.P ^ r) h1
      have hd := congrArg (· / E.P ^ r) h1
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (x j).val_lt, Nat.mod_eq_of_lt (x' j).val_lt,
        Nat.div_eq_of_lt (x j).val_lt, Nat.div_eq_of_lt (x' j).val_lt, zero_add] at hm hd
      exact ⟨hm, hd⟩
    refine Prod.ext (funext fun j => ZMod.val_injective _ (key j).1) (funext fun j => ZMod.val_injective _ (key j).2)
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    simp only [aux_sym_8728, Nat.card_prod, Nat.card_fun, Nat.card_zmod, AuxNs3964.auxDef_6353, AuxNs3964.top]
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hr]

theorem aux_lem_7850 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) {Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)}
    {H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)} (h : AuxNs2909 (fun ω => (Ê ω, H ω))) : AuxNs2909 (E.zmodDef_105 r Ê H E.top) := by
  have h1 := aux_sym_1069.aux_lem_17925 h (Equiv.ofBijective _ (aux_bijective_lem_51 E hr))
  rw [zmod_eq_lem_130]
  exact h1

theorem aux_eq_lem_10032 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (o : aux_sym_1797) :
    E.w.algHomDef_175 1 (E.zmodDef_105 r Ê H E.top) o = E.w.algHomDef_175 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H o := by
  rw [zmod_eq_lem_130]
  show aux_sym_9833.Field.aux_sym_1850 _ _ = aux_sym_9833.Field.aux_sym_1850 _ _ + _ * aux_sym_9833.Field.aux_sym_1850 _ _
  simp only [aux_sym_9833.Field.aux_sym_1850, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_cast_of_lt (aux_lt_lem_620 E hr _ _)]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem dist_le_lem_332 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r))
      (A : aux_sym_1797 → aux_sym_8728 E.w.D E.top), E.AuxNs2627 m a E.top → (r : ℝ) ≤ E.Z ^ 3 →
      AuxNs2909 (fun ω => (Ê ω, H ω)) → AuxNs2909 A →
      aux_sym_297 (fun ω => E.w.algHomDef_175 1 A ω ≠ E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H ω) ≤ E.sc.τ / 4 →
      dist (E.aux_sym_74 a E.top A) (E.aux_sym_74 a E.top (E.zmodDef_105 r Ê H E.top)) ≤ (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m r a Ê H A h_step_34073 hr h_step_40794 hA hpr
  have h_step_51941 := aux_le_lem_2345 E hr
  have hX' := aux_lem_7850 E h_step_51941 h_step_40794
  have ha : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have hq : aux_sym_7570 E.w E.sc m E.top := h_step_34073.2.2.2.2
  have hc : 1 ≤ E.aux_sym_2847 := le_trans (by norm_num) hE.1
  have h_step_43093 : aux_sym_297 (fun o => E.w.algHomDef_175 1 A o ≠ E.w.algHomDef_175 1 (E.zmodDef_105 r Ê H E.top) o) ≤ E.sc.τ / 2 := by
    rw [aux_sym_1069.aux_eq_lem_4678 (B := fun o => E.w.algHomDef_175 1 A o ≠ E.w.algHomDef_175 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) *
      E.w.algHomDef_175 1 H o) fun o => by rw [aux_eq_lem_10032 E h_step_51941]]
    linarith [E.sc.aux_sym_3445]
  have hd := aux_sym_10207.AuxNs205.dist_le_lem_229 E.ℛ hc ha hq hq hA hX' h_step_43093
  have hT : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have he : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ :=
    E.aux_sym_7415.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hE.1))
  calc dist (E.aux_sym_74 a E.top A) (E.aux_sym_74 a E.top (E.zmodDef_105 r Ê H E.top))
      ≤ dist (E.ℛ.aux_sym_3555 a E.top A) (E.ℛ.aux_sym_3555 a E.top (E.zmodDef_105 r Ê H E.top)) := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _
    _ ≤ E.sc.e * E.sc.T ^ 2 := hd
    _ ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E.sc.T ^ 2)⁻¹ := by field_simp

theorem aux_sym_459 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H₁ H₂ : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      E.AuxNs2627 m a E.top → (r : ℝ) ≤ E.Z ^ 3 → AuxNs2909 (fun ω => (Ê ω, H₁ ω, H₂ ω)) →
      aux_sym_34 (fun ω => (Ê ω, H₁ ω, H₂ ω))
        (E.aux_sym_74 a E.top (E.zmodDef_105 r Ê H₁ E.top) ⊞₂ E.aux_sym_74 a E.top (E.zmodDef_105 r Ê H₂ E.top)) := by
  refine ⟨1, ?_⟩
  intro E _ m r a Ê H₁ H₂ h_step_34073 hr hU g hg
  have h_step_51941 := aux_le_lem_2345 E hr
  have ha : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have hq : aux_sym_7570 E.w E.sc m E.top := h_step_34073.2.2.2.2
  obtain ⟨h_step_53101, hH, hI⟩ := (aux_sym_3104 (E := Ê) (E' := aux_sym_352 H₁ H₂)).mp hU
  have h_step_40794 : ∀ {H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)}, auxDef_10189 H (aux_sym_352 H₁ H₂) → AuxNs2909 H →
      AuxNs2909 (fun ω => (Ê ω, H ω)) := fun hf hu =>
    (aux_sym_3104 (E := Ê)).mpr ⟨h_step_53101, hu, hI.mono (aux_sym_1069.aux_lem_22342 Ê) hf⟩
  have hX₁ := aux_lem_7850 E h_step_51941 (h_step_40794 (aux_sym_1069.aux_sym_10186 H₁ H₂) (aux_sym_1069.aux_sym_9113 hH))
  have hX₂ := aux_lem_7850 E h_step_51941 (h_step_40794 (aux_sym_1069.aux_sym_2975 H₁ H₂) (aux_sym_1069.aux_sym_10511 hH))
  have hcomp : ∀ ω, Ê (g.1.symm ω) = Ê ω ∧ H₁ (g.1.symm ω) = H₁ ω ∧ H₂ (g.1.symm ω) = H₂ ω := by
    intro ω
    have h1 := congrFun hg ω
    simp only [aux_decl_574, Function.comp_apply, Prod.mk.injEq] at h1
    exact h1
  have aux_sym_6589 : ∀ {H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)}, (∀ ω, H (g.1.symm ω) = H ω) →
      aux_decl_574 g (E.zmodDef_105 r Ê H E.top) = E.zmodDef_105 r Ê H E.top := by
    intro H h_step_47210
    rw [zmod_eq_lem_130]
    funext ω
    simp only [aux_decl_574, Function.comp_apply]
    rw [(hcomp ω).1, h_step_47210 ω]
  have hf₁ := E.ℛ.fix (E.zmodDef_105 r Ê H₁ E.top) ha hq hX₁ g (aux_sym_6589 fun ω => (hcomp ω).2.1)
  have hf₂ := E.ℛ.fix (E.zmodDef_105 r Ê H₂ E.top) ha hq hX₂ g (aux_sym_6589 fun ω => (hcomp ω).2.2)
  show g • (E.S.aux_sym_27 _ ⊞₂ E.S.aux_sym_27 _) = E.S.aux_sym_27 _ ⊞₂ E.S.aux_sym_27 _
  rw [aux_sym_5795, ← aux_sym_10207.AuxNs2966.aux_lem_5077 E.S g, ← aux_sym_10207.AuxNs2966.aux_lem_5077 E.S g, hf₁, hf₂]

end aux_sym_10207.AuxNs3964.AuxNs1747

end
