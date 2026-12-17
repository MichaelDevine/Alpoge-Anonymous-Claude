import Proofs.Topology.ZmodFilterDist
import Proofs.Measure.MeasurableMeasureFinsetLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.AuxNs423 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268)

namespace AuxNs6589

theorem aux_le_lem_4032 {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)}
    {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V) :
    AuxNs2909 (aux_sym_27 p j ∘ E) ∧ aux_sym_297 (fun ω => (aux_sym_27 p j ∘ E) ω ≠ aux_sym_4713 (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (zmod_lem_146 hj), (AuxNs325.aux_le_lem_3747 fun ω aux_sym_8036 heq => aux_sym_8036 ?_).trans h.2⟩
  simp only [Function.comp_apply, aux_sym_27, aux_sym_4713] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end AuxNs6589

theorem aux_lem_22964 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124)
    (h_step_22599 : auxDef_7960) (h_step_29540 : AuxNs1405) : AuxNs6589 := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs aux_sym_6640 _ hj hQ aux_sym_6589 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : aux_sym_5167.aux_sym_2357.AuxNs6177 s := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_20 s ok
  obtain ⟨C₁, rfl, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem (C₀ := 10) hA le_rfl 2 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_step_23906⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) (C₀ := 10) hA le_rfl 3
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  have hcop := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1
    (aux_sym_5167.aux_sym_2357.aux_sym_1175 (n := n) (C₀ := 10) hA le_rfl 3 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s ok
  rw [aux_sym_5167.aux_sym_2357.eventually_iff_lem_15] at aux_sym_903 h_step_23906
  have h_step_4236 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (zmod_lem_146 hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.aux_sym_95.trans hL.J) two_ne_zero
  have h_step_17263 : s.lam ^ 138 ≤ s.J := (hL.aux_sym_32 (by have := K.fld_299; omega)).trans ok.2.2.1
  have h3 : R + s.lam * aux_decl_268 s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.aux_le_lem_10110, hL.aux_lem_5955 (show 2 < 3 by omega), hL.aux_le_lem_73 2]
  have hti : s.aux_sym_1530 3 ≤ s.aux_sym_1530 1 := hL.aux_le_lem_7423 (by omega)
  have h_step_30316 := hL.aux_le_lem_8966 3
  have key : ∀ V, AuxNs2627 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * aux_decl_268 s ^ 2 + 2) (B + s.lam ^ 138) ∧
        aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (ς + 2 * s.aux_sym_1530 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_step_34073 hV
    rcases isEmpty_or_nonempty (aux_sym_4191 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, aux_sym_6589.mono (by nlinarith [mul_nonneg hL.aux_sym_9855.le (sq_nonneg (aux_decl_268 s))]) (by linarith [hL.aux_le_lem_73 138]),
        AuxNs6603.mono hper (by linarith [hL.aux_lt_lem_822 1]) fun p => isEmptyElim p⟩
    have aux_sym_5944 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_step_22599 (T := fun _ : aux_sym_1797 => ()) (AuxNs325.aux_lem_29309 aux_sym_5944).symm h_step_34073.1
    set V' := aux_decl_574 g V
    have h_step_3235 : Indep V' Z := AuxNs325.aux_lem_28188 hind fun _ _ e => congrArg Prod.fst e
    have h_step_48484 : Loc V' := h_step_34073.1.aux_decl_574 g
    have hW : AuxNs2909 (aux_sym_76 (x ∘ Z) V') := of_zmod_lem_130 (hsrc p₀).aux_sym_4795 (AuxNs325.aux_lem_28188 h_step_3235.symm fun _ _ e => congrArg x e)
    have h_step_41736 : aux_sym_5167.aux_sym_2357.aux_sym_270 s Q := by
      have h_step_19554 := (h_step_31005 hs).2.2.2.2.2.2.2
      have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have aux_sym_5417 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_step_17208 (by exact_mod_cast hQ)
      have h_step_17229 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold aux_sym_5167.aux_sym_2357.aux_sym_270
      nlinarith
    obtain ⟨v₁, hv₁, -, aux_sym_3282⟩ := aux_sym_903 s ok _ v R B hW h_step_41736 aux_sym_6589 (by linarith [hL.aux_le_lem_73 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, aux_sym_1497⟩ := h_step_23906 s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 (x ∘ Z) V')) h_step_48484 hv₁
      (by linarith) (by linarith [hL.aux_sym_32 (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (ς + 2 * s.aux_sym_1530 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine AuxNs6603.mono ((hper.aux_decl_400 aux_sym_3282).aux_decl_400 aux_sym_1497) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨h_step_50981, h_step_36968⟩ := AuxNs6589.aux_le_lem_4032 hj hE
      have aux_sym_3679 := h_step_29540 ((h_step_19843 hs) p).1 hj (hsrc p) (hY p) hpd V' h_step_3235
        (fun ω => by have := hV (g.1.symm ω); simp only [V', aux_decl_574, Function.comp_apply]; linarith) _ h_step_50981 h_step_36968
      have h_step_3314 : (𝒮 p).aux_decl_62 (b p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 (x ∘ Z) V')) =
          (𝒮 p).aux_decl_62 (b p) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V') := by
        rw [AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_12468 _ hW.1]
      rw [h_step_3314] at hp₂
      have hb := dist_lem_19 (A.auxDef_6224 p.1 v) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V')) ((𝒮 p).aux_decl_62 (b p))
        (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).dist_eq_lem_118] at aux_sym_3679
      have := dist_triangle (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (nnrealDef_212 Z x (b p) s.aux_sym_9989 V')) ((𝒮 p).aux_decl_62 ((Y p).up n E))
      have := dist_triangle (A.auxDef_6224 p.1 v₁) (A.auxDef_6224 p.1 v ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V'))
        ((𝒮 p).aux_decl_62 (b p) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V'))
      change dist _ ((𝒮 p).aux_decl_62 (nnrealDef_212 Z x (b p) s.aux_sym_9989 V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).aux_decl_62 ((Y p) (aux_sym_27 p.1 j ∘ E))) ≤ _ at aux_sym_3679
      change dist _ ((𝒮 p).aux_decl_62 ((Y p) (aux_sym_27 p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.aux_le_lem_7807 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : aux_decl_574 g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_step_4236 h_step_48484 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.aux_decl_53 n 10 k) := ⟨by have := s.aux_le_lem_3922 n 10 k; omega⟩
  have h_step_34073 := (aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.eventually_le_lem_2 (C₀ := 10) n le_rfl)) s ok k 0 aux_sym_6640
  obtain ⟨u, hu, lift⟩ := key _ h_step_34073 fun ω => by
    have := ZMod.val_lt (aux_sym_271 (s.aux_decl_53 n 10 k) 0 ω)
    rw [aux_sym_1850, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_step_35869 using aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.zmod_eventually_exists_lem s ok h_step_34073
  have aux_sym_1175 := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.aux_decl_400 aux_sym_1175).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨h_step_50981, -⟩ := AuxNs6589.aux_le_lem_4032 hj (h_step_35869 p)
  obtain ⟨g, rfl⟩ := conj' h_step_50981.1 hE.1 fun c => (h_step_50981.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ h_step_50981, (aux_eq_lem_6955 g _).1]
  have := hp.1 _ (h_step_35869 p)
  have := hp.2
  linarith

end aux_sym_5167.E.AuxNs6906
