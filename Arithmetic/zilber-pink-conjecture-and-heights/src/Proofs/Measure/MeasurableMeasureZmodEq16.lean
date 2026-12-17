module
public import Proofs.Measure.MeasurableMeasureMatrix22
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasurableMeasureZmod63
public import Proofs.Topology.PrimeTendstoEventuallyEq4
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasurableMeasureIntegrableEq40

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs2231
open aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone.AuxNs6610

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

omit [W.IsDense] in
theorem aux_eq_lem_9424 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · by_cases hμ' : μ ∈ aux_decl_165 p
    · simp [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_mem hμ', Set.indicator_of_notMem hμ]
    · simp [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ]

theorem of_measurable_nnreal_lem_30 {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    AuxNs5949 n (auxDef_5939 n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [auxDef_5939]
    split_ifs
    exacts [hm, measurable_const]
  · simp only [auxDef_5939]
    split_ifs
    exacts [hB μ, zero_le]
  · simp only [auxDef_5939]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp [auxDef_5939, show ¬i < n by omega]

omit [W.IsDense] in
theorem of_zmod_lem_123 {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') :
    auxDef_10189 L (aux_sym_352 E₁ E₂) ∧ auxDef_10189 L' (aux_sym_352 E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [aux_sym_352, Prod.mk.injEq] at h <;> simp [aux_sym_378, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem eq_of_nnreal_lem_475 {U : Set ℝ} (c : ℝ≥0) : integralPrimeNnrealDef_3 p (c • aux_sym_9676 U) = c * integralPrimeNnrealDef_3 p (aux_sym_9676 U) := by
  unfold integralPrimeNnrealDef_3
  rw [← integral_const_mul]
  congr 1

theorem le_of_zmod_nnreal_lem_4 {Δ' : Type} {Z' : aux_sym_1797 → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : AuxNs5949 n b) (he : AuxNs5949 n e) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ aux_sym_6129 (c • aux_sym_9505 W Z') (zmodNnrealDef_14 S n b e E₁ E₂ w) := by
  have hl := (aux_lem_14401 (p := p) hE w).1
  have hu : AuxNs3134 (aux_sym_9505 W Z') := (aux_sym_9660 hZ').aux_lem_32935 hZ'
  have h1 := aux_lem_27896 (c • aux_sym_9505 W Z') (zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ w)) (zmodPrimeNnrealDef_6 S n e (aux_sym_8286 E₁ E₂ w))
  have h2 := aux_lem_3482 S hb hl.aux_decl_90 hu
  have h3 := aux_lem_3482 S he hl.snd hu
  rw [aux_sym_876] at h2 h3
  rw [aux_sym_1725, aux_sym_1725] at h1
  have hc : (0 : ℝ) ≤ c := c.2
  have : 0 ≤ (c : ℝ) * aux_sym_6129 (aux_sym_9505 W Z') (zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ w)) +
      c * aux_sym_6129 (aux_sym_9505 W Z') (zmodPrimeNnrealDef_6 S n e (aux_sym_8286 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem aux_lem_12641 {M : aux_sym_3844 (aux_sym_7932 p)} (u : M.F) : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u).AuxNs1207 := by
  unfold AuxNs4528.AuxNs1207
  simp [AuxNs4528.aux_eq_zero_lem_167]

theorem eq_of_zmod_lem_12 (E : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_27 p n ∘ E = E := by
  funext ω
  simp [aux_sym_27]

theorem of_zmod_nnreal_lem_41 {a : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)} (ha : AuxNs5949 n a) (hE : AuxNs2909 E) :
    aux_sym_34 E (zmodPrimeNnrealDef_6 S n a E) := by
  have h := (aux_eq_lem_12799 S ha le_rfl hE).1
  rwa [eq_of_zmod_lem_12] at h

theorem of_zmod_nnreal_lem_79 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) : aux_sym_34 (aux_sym_352 E₁ E₂) (zmodNnrealDef_14 S n a c E₁ E₂ v) := by
  have hl := (aux_lem_14401 (p := p) hE v).1
  have h1 : auxDef_10189 (aux_sym_4010 E₁ E₂ v) (aux_sym_352 E₁ E₂) := by
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    cases v with
    | infty => simp [aux_sym_4010, h.2]
    | coe s => simp [aux_sym_4010, h.1, h.2]
  have h2 : auxDef_10189 (aux_sym_8286 (p := p) E₁ E₂ v) (aux_sym_352 E₁ E₂) := by
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    cases v with
    | infty => simp [aux_sym_8286, h.1]
    | coe s => simp [aux_sym_8286, h.2]
  exact (aux_lem_5172 _).1.box _ ((of_zmod_nnreal_lem_41 S ha hl.aux_decl_90).mono h1) _ ((of_zmod_nnreal_lem_41 S hc hl.snd).mono h2)

theorem of_measurable_zmod_lem_7 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ}
    (hm : m < n) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {I J : Finset aux_sym_247} (hI : DependsOn (aux_sym_352 E₁ E₂) (I : Set aux_sym_247))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    aux_sym_6440.AuxNs5301 (aux_sym_788.top W (aux_sym_788.aux_decl_51 J)) (aux_sym_788.aux_sym_191 W (aux_sym_788.aux_decl_51 J))
      (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) := by
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  apply aux_sym_788.aux_lem_1993
  rw [AuxNs2796.iff_of_finset_lem_50]
  exact ((of_zmod_nnreal_lem_79 S hb he hE w).aux_sym_7447 hI).aux_sym_90 hIJ.symm

def zmodNnrealFinsetDef_20 (S : aux_sym_10109 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : aux_sym_1797 → Fin M → ZMod (p ^ n)) : aux_sym_3096 p W.M :=
  (N.card : ℝ≥0)⁻¹ • aux_sym_8794 N fun w =>
    zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w ⊞₂ c • aux_sym_9505 W Z

theorem eq_of_measurable_zmod_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (c : ℝ≥0) {I J : Finset aux_sym_247} {M : ℕ}
    {Z : aux_sym_1797 → Fin M → ZMod (p ^ n)} (h_step_26992 : AuxNs2909 Z) (h_step_44086 : (aux_sym_788.aux_decl_51 J).Is Z) (hI : DependsOn (aux_sym_352 E₁ E₂) (I : Set aux_sym_247))
    (hIJ : Disjoint I J) :
    zmodNnrealFinsetDef_20 S n N U m E₁ E₂ c Z = zmodNnrealFinsetDef S n N U m E₁ E₂ ⊞₂ AuxNs4528.aux_sym_2745 _ (c • aux_sym_9505 W Z) := by
  classical
  have aux_sym_6142 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold zmodNnrealFinsetDef_20 zmodNnrealFinsetDef aux_sym_8794
  rw [← h_step_44086.top (W := W)]
  rw [sum_eq_of_nnreal_lem_7 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) _ (aux_sym_788.aux_sym_2786 (aux_sym_788.aux_decl_51 J))
    (fun v _ => of_measurable_zmod_lem_7 S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [aux_sym_7451, Finset.sum_const, Finset.card_map, ← AuxNs4528.eq_of_nnreal_lem_331, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ aux_sym_6142, one_mul]



theorem of_nnreal_lem_350 {f : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (hf : AuxNs5949 n f) : AuxNs5949 n (θ • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  refine ⟨fun i => (hm i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

theorem of_nnreal_lem_154 {f g : ℕ → ℝ → ℝ≥0} (hf : AuxNs5949 n f) (hg : AuxNs5949 n g) : AuxNs5949 n (f + g) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hg
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  simp [hz i hi, hz' i hi]

omit [W.IsDense] in
theorem of_nnreal_lem_282 (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_34 Z (c • aux_sym_9505 W Z) :=
  (aux_lem_5172 Z).1.smul c _ (aux_lem_13833.aux_sym_35 aux_sym_5944)

theorem of_measurable_zmod_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ}
    (hm : m < n) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (c : ℝ≥0) {M : ℕ} {Z : aux_sym_1797 → Fin M → ZMod (p ^ n)}
    (hT : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ E₂) Z)) (s' : OnePoint (aux_sym_7932 p)) :
    aux_sym_34 (aux_sym_352 (aux_sym_352 E₁ E₂) Z) ((zmodNnrealFinsetDef_20 S n N U m E₁ E₂ c Z).aux_sym_347 s') := by
  classical
  have h_step_18853 : AuxNs2909 Z := (aux_sym_3104.1 hT).2.1
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  have h_step_12536 : auxDef_10189 (aux_sym_352 E₁ E₂) (aux_sym_352 (aux_sym_352 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
  have h_step_37116 : auxDef_10189 Z (aux_sym_352 (aux_sym_352 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
  have hl : ∀ w, aux_sym_34 (aux_sym_352 (aux_sym_352 E₁ E₂) Z)
      (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w ⊞₂ c • aux_sym_9505 W Z) := by
    intro w
    have h_step_45958 := aux_lem_14401 (p := p) hE w
    have h1 : auxDef_10189 (aux_sym_4010 E₁ E₂ w) (aux_sym_352 (aux_sym_352 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.fst (h_step_45958.2.1 ω ω' (h_step_12536 ω ω' h))
    have h2 : auxDef_10189 (aux_sym_8286 (p := p) E₁ E₂ w) (aux_sym_352 (aux_sym_352 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.snd (h_step_45958.2.1 ω ω' (h_step_12536 ω ω' h))
    have f1 := ((aux_sym_460 S hb).eqv.aux_sym_35 h_step_45958.1.aux_decl_90).mono h1
    have f2 := ((aux_sym_460 S he).eqv.aux_sym_35 h_step_45958.1.snd).mono h2
    have aux_sym_2616 : aux_sym_34 (aux_sym_352 (aux_sym_352 E₁ E₂) Z) (c • aux_sym_9505 W Z) :=
      ((of_nnreal_lem_282 c h_step_18853)).mono h_step_37116
    unfold zmodNnrealDef_14 aux_sym_5829
    exact (aux_lem_5172 _).1.box _ ((aux_lem_5172 _).1.box _ f1 _ f2) _ aux_sym_2616
  unfold zmodNnrealFinsetDef_20 aux_sym_8794
  rw [AuxNs4528.aux_eq_lem_6979, aux_eq_lem_14502]
  exact (aux_lem_5172 _).1.smul _ _ (aux_sym_4249.AuxNs4096.AuxNs2241.of_prime_finset_lem_2 (fun v _ => hl _) s')

theorem nnreal_card_le_of_measurable_lem_3 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ}
    (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {t θ : ℝ≥0}
    (h_step_21041 : (θ : ℝ) * hi = t) {Δ : Type} {T : aux_sym_1797 → Δ} (hT : Loc T) (h_step_23698 : auxDef_10189 L T) (h_step_46501 : auxDef_10189 L' T)
    (η : aux_sym_3096 p W.M) (hη : ∀ s', aux_sym_34 T (η.aux_sym_347 s')) :
    AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v)
        (θ • zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L ⊞₂
        θ • zmodPrimeNnrealDef_6 S n (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with h_step_14735
  have aux_sym_6142 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have aux_sym_3785 : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub aux_sym_3785, h_step_14735, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_6142
    push_cast
    linarith
  have h_step_21788 := of_measurable_nnreal_lem_31 hW hU hUI hm ε
  have h_step_43532 := of_measurable_nnreal_lem_12 hW hU hUI hm aux_sym_3785
  have hint : ∀ i, ∀ μ ∈ aux_decl_165 p, nnrealDef_76 U m ε i μ ≤ nnrealDef_63 U m ε i μ ∧
      nnrealDef_63 U m ε (i + 1) μ ≤ nnrealDef_76 U m ε i μ := by
    intro i μ _
    simp only [nnrealDef_63, nnrealDef_76]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
  have h_step_14446 := AuxNs6901.aux_lem_10183 hE hF
  have hL : AuxNs2909 L := AuxNs2909.aux_decl_90 h_step_14446
  have hL' : AuxNs2909 L' := AuxNs2909.snd h_step_14446
  have h_step_22339 : Indep L L' := AuxNs2909.aux_lem_150 h_step_14446
  have h_step_22576 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have h_step_26231 := of_measurable_nnreal_lem_30 (n := n) h_step_22576 h1b
  have h_step_46334 := of_nnreal_lem_350 θ h_step_21788
  have h_step_7307 := of_nnreal_lem_350 θ h_step_43532
  have h_step_20935 := of_nnreal_lem_350 t h_step_26231
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← h_step_21041]
    have h_step_23156 := (h_step_52389 hμ).2
    rcases le_total μ 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [h_step_21041]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left h_step_23156 θ.2
  have hle : ∀ i, ∀ μ ∈ aux_decl_165 p, (θ • nnrealDef_63 U m ε) i μ ≤ (t • auxDef_5939 n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_63, auxDef_5939]
    by_cases hμ : μ ∈ U
    · have hg : aux_sym_9676 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : aux_sym_9676 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : AuxStruct273 fun E => zmodPrimeNnrealDef_6 S n (θ • nnrealDef_63 U m ε) E ⊞₂ zmodPrimeNnrealDef_6 S n (t • auxDef_5939 n (U.indicator 1)) E := by
    refine AuxStruct273.mk (Eqv.box (aux_sym_460 S h_step_46334).eqv (aux_sym_460 S h_step_20935).eqv) fun E hE => ?_
    rw [← aux_eq_lem_14879 S h_step_46334 h_step_20935 hE]
    exact (aux_sym_460 S (of_nnreal_lem_154 h_step_46334 h_step_20935)).aux_sym_3123 E hE
  rw [eq_of_zmod_lem_261 S h_step_21788 h_step_43532 hint hE hF, aux_sym_7451, ← aux_lem_17964 S h_step_21788 θ hL, ← aux_lem_17964 S h_step_43532 θ hL',
    ← aux_lem_17964 S h_step_26231 t hL]
  exact aux_le_lem_9519 η _ hT hη hL h_step_22339 h_step_23698 h_step_46501 (aux_sym_460 S h_step_46334) (aux_sym_460 S h_step_20935) hxR (aux_sym_3613 S h_step_46334 h_step_20935 hle)
    (aux_sym_3613 S h_step_20935 h_step_20935 fun _ _ _ => le_rfl) ((aux_sym_460 S h_step_7307).aux_sym_3123 L' hL') ((aux_sym_460 S h_step_7307).eqv.aux_sym_35 hL')

theorem indicator_le_of_measurable_zmod_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N)
    {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset aux_sym_247} {M : ℕ}
    {Z : aux_sym_1797 → Fin M → ZMod (p ^ n)} (h_step_18853 : AuxNs2909 Z) (h_step_44086 : (aux_sym_788.aux_decl_51 J).Is Z)
    (hI : DependsOn (aux_sym_352 E₁ E₂) (I : Set aux_sym_247)) (hIJ : Disjoint I J) :
    AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L) (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ c Z) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  classical
  have aux_sym_6142 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := aux_sym_788.aux_decl_51 J with h_step_18648
  set x := t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L with h_step_5469
  set ξ := zmodNnrealFinsetDef S n N U m E₁ E₂ with h_step_39748
  have hF' : zmodNnrealFinsetDef_20 S n N U m E₁ E₂ c Z = ξ ⊞₂ AuxNs4528.aux_sym_2745 _ (c • aux_sym_788.top W B) := by
    rw [eq_of_measurable_zmod_lem_2 S hW hU hUI hm hk hE c h_step_18853 h_step_44086 hI hIJ, h_step_44086.top (W := W)]
  have h_step_31253 : ξ = zmodNnrealFinsetDef_20 S n N U m E₁ E₂ c Z ⊞₂ AuxNs4528.aux_sym_2745 _ (c • aux_sym_788.aux_sym_191 W B) := by
    have aux_sym_9255 := aux_sym_788.aux_sym_2786 (W := W) B
    have h_step_1592 := fun w => of_measurable_zmod_lem_7 S hW hU hUI hm hE hI hIJ (J := J) w
    have aux_sym_9320 : ∀ w, zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w =
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w ⊞₂ c • aux_sym_788.top W B) ⊞₂
          c • aux_sym_788.aux_sym_191 W B := fun w =>
      ((aux_sym_9255.smul c).aux_eq_lem_8972 (aux_sym_9255.of_nnreal_lem_149 (h_step_1592 w) c)).symm
    have h_step_38126 : ∀ w, aux_sym_6440.AuxNs5301 (aux_sym_788.aux_sym_191 W B) (aux_sym_788.top W B)
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w ⊞₂ c • aux_sym_788.top W B) := fun w =>
      (aux_sym_9255.aux_lem_29127 (h_step_1592 w) (aux_sym_9255.aux_sym_5039 aux_sym_9255.aux_sym_5519 c)).symm
    rw [h_step_39748]
    unfold zmodNnrealFinsetDef_20 zmodNnrealFinsetDef aux_sym_8794
    rw [← h_step_44086.top (W := W)]
    conv_lhs => rw [show (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂
        (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) = fun v =>
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂
          c • aux_sym_788.top W B) ⊞₂ (fun _ => c) v • aux_sym_788.aux_sym_191 W B from funext fun v => aux_sym_9320 _]
    rw [sum_eq_of_nnreal_lem_7 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) _ aux_sym_9255.symm (fun v _ => h_step_38126 _) (fun _ => c)]
    rw [aux_sym_7451, Finset.sum_const, Finset.card_map, ← AuxNs4528.eq_of_nnreal_lem_331, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ aux_sym_6142, one_mul]
  have hfin : ξ.AuxNs1207 := of_measurable_card_lem S hW hU hUI hm hk hE
  have h_step_13638 : (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ c Z).AuxNs1207 := by
    rw [hF']
    exact hfin.box (aux_lem_12641 _)
  have hD := aux_sym_10033.AuxNs4528.aux_le_lem_7187 {aux_sym_138 (K := aux_sym_7932 p) p v} (fun _ => x) h_step_13638 (aux_lem_12641 (c • aux_sym_788.aux_sym_191 W B))
  rw [← h_step_31253] at hD
  have hD0 := aux_sym_10033.AuxNs4528.aux_le_lem_7187 (∅ : Finset (OnePoint (aux_sym_7932 p))) (fun _ => x) hfin (aux_lem_12641 (c • aux_sym_788.top W B))
  rw [← hF'] at hD0
  rw [AuxNs4528.sum_eq_lem_863] at hD hD0
  unfold AuxNs4528.AuxNs6552 at hD hD0
  simp at hD hD0
  have h_step_14086 : DependsOn L (I : Set aux_sym_247) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [aux_sym_352, Prod.mk.injEq] at h2
    simp [aux_sym_378, Fin.sum_univ_two, h2.1, h2.2]
  have hL : AuxNs2909 L := AuxNs2909.aux_decl_90 (AuxNs6901.aux_lem_10183 hE hF)
  have h_step_22576 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := of_measurable_nnreal_lem_30 (n := n) h_step_22576 h1b
  have hoff : AuxNs1285 W J (zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L) :=
    ((of_zmod_nnreal_lem_41 S hx hL).aux_sym_7447 h_step_14086).aux_sym_90 hIJ.symm
  have hon : AuxNs6681 J (aux_sym_788.aux_sym_191 W B) := AuxNs2796.iff_of_finset_lem_6.1 (aux_sym_788.aux_lem_7423 (W := W) B).2
  have h0 : aux_sym_6129 (aux_sym_788.aux_sym_191 W B) (zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L) = 0 :=
    eq_zero_of_finset_lem_32 (aux_sym_788.aux_sym_3123 (W := W) B).2 hon hoff
  have hip : aux_sym_6129 x (c • aux_sym_788.aux_sym_191 W B) = 0 := by
    rw [h_step_5469, eq_of_nnreal_lem_359, aux_sym_1725, aux_sym_876, h0]
    simp
  linarith

end aux_sym_9833.AuxNs2231
