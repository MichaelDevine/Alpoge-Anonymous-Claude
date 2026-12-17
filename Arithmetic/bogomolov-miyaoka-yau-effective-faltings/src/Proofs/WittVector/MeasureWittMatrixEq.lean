import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)

namespace AuxNs5326

theorem lin_indep_lem_42 {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : AuxNs163 top bot) (t : B → K) {v : σ → V}
    (aux_sym_6589 : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := aux_sym_6589 g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have aux_sym_8036 : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', aux_sym_8036] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem aux_eq_lem_7038 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : AuxNs163 top bot) (c : B → R) (w : σ → 𝒜 → R) :
    auxDef_653 top bot (-c) (auxDef_653 top bot c w) = w := by
  funext α l
  have hb : ∀ β, auxDef_653 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [auxDef_653, hsep.2 _ β]
  simp only [auxDef_653] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem aux_lem_29548 {A : AuxStruct6} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.aux_sym_7730)
    {top bot : B → σ} (hsep : AuxNs163 top bot) (c : B → A.AuxStruct4) {w : σ → 𝒜 → A.AuxStruct4} (h : AuxNs6901 P w) :
    AuxNs6901 P (auxDef_653 top bot c w) := by
  unfold AuxNs6901 AuxNs564 at h ⊢
  convert lin_indep_lem_42 hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, auxDef_653, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem aux_iff_lem_2015 {A : AuxStruct6} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.aux_sym_7730) {top bot : B → σ} (hsep : AuxNs163 top bot) (c : B → A.AuxStruct4) (w : σ → 𝒜 → A.AuxStruct4) :
    AuxNs6901 P (auxDef_653 top bot c w) ↔ AuxNs6901 P w := by
  refine ⟨fun h => ?_, aux_lem_29548 P hsep c⟩
  simpa [aux_eq_lem_7038 hsep c w] using aux_lem_29548 P hsep (-c) h

theorem aux_lem_31859 {𝒜 : Type} {Z : 𝒜 → auxDef_263} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : aux_sym_4202} {π : ℝ}
    (hoff : aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : aux_sym_10349 (auxDef_1178 g⁻¹ Z) (aux_sym_387 ψ Z) π := by
  let e : aux_sym_1797 ≃ᵐ aux_sym_1797 :=
    { toEquiv := g.1, measurable_toFun := measurable_lem_42 g, measurable_invFun := measurable_lem_42 g⁻¹ }
  have hP : aux_sym_7730.map e = aux_sym_7730 := aux_eq_lem_6480 g
  unfold aux_sym_10349 aux_sym_1256.aux_sym_297 at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, auxDef_1178 g Z α ω ≠ aux_sym_387 φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have aux_sym_6589 : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [auxDef_1178, aux_sym_387, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [aux_sym_6589, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem of_nnreal_lem_112 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.aux_sym_7730} {Z : 𝒜 → auxDef_263} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.AuxNs4076 P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.AuxNs4076 P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem aux_lem_31952 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.aux_sym_7730} (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) {w : σ → 𝒜 → A.AuxStruct4} (hw : AuxNs6901 P w)
    (p : ℝ) : S.AuxNs4076 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).aux_sym_5969.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := AuxStruct6.eq_of_nnreal_lem_449 P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [aux_sym_10020.zero_smul'] at hr hξ
  have aux_sym_2202 : S.aux_sym_283 w 0 P E = 0 := hξ
  rw [hr, aux_sym_2202, dist_self]

end AuxNs5326

open AuxNs5326 in
theorem aux_lem_3377 : auxDef_9299 := by
  intro aux_sym_1167 transfer point move aux_sym_1785 aux_sym_798 A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := aux_sym_798 K hN
  have hM := aux_sym_1167 K.S
  have hπ : 0 < K.π := hN.aux_sym_10912.1
  have h_step_15434 : K.S.aux_sym_5341 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.fld_374] : 1 ≤ K.Q))
    nlinarith [hN.aux_sym_5341.1, hN.aux_sym_5341.2.1]
  have hμ : 0 ≤ K.μ := hN.aux_sym_5341.1.trans h_step_15434
  have aux_sym_6778 : K.S.aux_sym_79 ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.fld_374] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, aux_sym_5339 := ?_, zero := ?_,
      aux_sym_4519 := ?_, aux_sym_1785 := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => of_nnreal_lem_112 K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff aux_sym_3375 h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff aux_sym_3375
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ aux_sym_3375 h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (aux_lem_31859 hoff hψ) aux_sym_3375
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have h_step_14821 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.fld_374]) (by norm_num)
    have hlo : K.S.AuxNs1402 y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans h_step_14821))
    have h_step_50089 : K.S.AuxNs1402 y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans h_step_14821))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo h_step_50089).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact of_nnreal_lem_112 K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.aux_sym_5339 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.AuxNs4076 P Z w 0 0 0 (i * K.π))
      fun P hP => aux_lem_31952 K.S hP Z (hw P) _
    simpa [AuxNs218.AuxNs5071] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : AuxNs6901 P w := (aux_iff_lem_2015 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).aux_sym_4519 top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨aux_lem_29548 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).aux_sym_4519 top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (aux_sym_1785 K.S Z).rep w a y e _ _ h.2

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
